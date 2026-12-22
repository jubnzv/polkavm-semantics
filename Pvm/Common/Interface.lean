/-
The model interface and the Ψ₁ / Ψ / Ψ_H skeleton (gas charging, charged-flag bookkeeping).
Models supply the ISA, `gasCost` and `exec`.
-/
import Pvm.Common.Isa

namespace Pvm

/-- Does this exit keep the machine going (continue) or merely suspend it (host call)?
    Used for the charged-flag reset rule (GP pvm.tex:193-199). -/
def Exit.keepsGoing : Exit → Bool
  | .cont | .host _ => true
  | _ => false

/-- A host call's exit (GP pvm.tex:784; GP pvm_invocations.tex:282). -/
inductive HostExit | cont | panic | oog
  deriving DecidableEq, Repr, Inhabited

/-- Ω⟨X⟩ (GP pvm.tex:784): `f(h, ϱ, φ, μ, x) = (ε, ϱ', φ', μ', x')`. -/
abbrev HostFn (X : Type) :=
  Val → Int → (Reg → Val) → Mem → X → HostExit × Int × (Reg → Val) × Mem × X

/-- Ψ_M's result (GP pvm.tex:861-864). -/
inductive Output | ok (o : Array UInt8) | panic | oog
  deriving DecidableEq, Repr, Inhabited

/-- The per-model interface. -/
class PvmModel where
  isa     : Isa
  /-- Gas cost of the basic block starting at `pc` (`ϱ^Δ`, GP pvm.tex:1002-1010). -/
  gasCost : Program → Addr → Nat
  /-- Execute one decoded instruction: produce the exit reason and posterior state.
      Responsible for control-flow validity, memory faults, and the pc update. -/
  exec    : Program → Instr → State → Exit × State

namespace PvmModel

variable [M : PvmModel]

/-- Basic-block gas charging on entry (Ψ₁, the `ε^ϱ` equation, GP pvm.tex:160-168).
    Returns `(cont, s')` having charged (or already charged); `(oog, s)` if insufficient,
    leaving gas unchanged and the block uncharged so a later retry with more gas recharges. -/
def chargeBlock (p : Program) (s : State) : Exit × State :=
  if s.charged then
    (.cont, s)
  else
    let cost : Int := Int.ofNat (M.gasCost p (M.isa.basicBlockStart p s.pc))
    if s.gas ≥ cost then
      (.cont, { s with gas := s.gas - cost, charged := true })
    else
      (.oog, s)

/-- Single-step state transition Ψ₁ (GP pvm.tex:152-158, GP pvm.tex:184-191). -/
def step (p : Program) (s : State) : Exit × State :=
  match M.isa.decode p s.pc with
  | none       => (.panic, s)        -- Ψ (GP pvm.tex:44-47): v_inst(c, k, ı) fails before Ψ₁, ϱ unchanged
  | some instr =>
    match chargeBlock p s with
    | (.oog, s') => (.oog, s')
    | (_,   s₁) =>
      let (e, s₂) := M.exec p instr s₁
      -- charged-flag reset: drop it iff a block terminator continued / made a host call,
      -- so the next basic block is charged afresh (GP pvm.tex:193-199).
      let reset := instr.isTerminator && e.keepsGoing
      (e, { s₂ with charged := !reset })

/-- Ψ (GP pvm.tex:37-48) with fuel: `halt` and `panic` give ı = 0 and clear the charged flag, other exits
    keep the prior ı, φ and μ (GP pvm.tex:79). -/
def loop (p : Program) : Nat → State → Exit × State
  | 0,      s => (.cont, s)
  | fuel+1, s =>
    match step p s with
    | (.cont,  s') => loop p fuel s'
    | (.halt,  s') => (.halt, { s' with pc := 0, charged := false })
    | (.panic, s') => (.panic, { s' with pc := 0, charged := false })
    | (e,      s') => (e, { s' with pc := s.pc, regs := s.regs, mem := s.mem })

/-- Ψ (GP pvm.tex:35; GP pvm.tex:37-48); `cont` means the fuel ran out. v_blob (GP pvm.tex:59-67) does not depend on ı, so it is tested once. -/
def run (p : Program) (fuel : Nat) (s : State) : Exit × State :=
  if fuel == 0 || M.isa.valid p then loop p fuel s
  else (.panic, { s with pc := 0, charged := false })

/-- Ψ on a program blob (GP pvm.tex:44-47): a blob `deblob` rejects panics on the first step. -/
def runBlob (deblob : Array UInt8 → Option Program) (b : Array UInt8) (fuel : Nat)
    (s : State) : Exit × State :=
  match deblob b with
  | some p => run p fuel s
  | none   => if fuel == 0 then (.cont, s) else (.panic, { s with pc := 0, charged := false })

/-- What `run_ne_cont` needs of a model and a program. -/
structure Progress (p : Program) (K : Nat) : Prop where
  cost  : ∀ pc, 1 ≤ M.gasCost p pc
  gas   : ∀ i s, (M.exec p i s).2.gas = s.gas
  below : ∀ pc i, M.isa.decode p pc = some i → pc.toNat < K
  up    : ∀ i s s', M.isa.decode p s.pc = some i → i.isTerminator = false →
            M.exec p i s = (.cont, s') → s.pc.toNat < s'.pc.toNat

/-- An upper bound on the `cont` steps left from `s`. -/
def fuelBound (K : Nat) (s : State) : Nat :=
  s.gas.toNat * (K + 2) + if s.charged then K + 1 - s.pc.toNat else 0

theorem step_fuelBound {p : Program} {K : Nat} (h : Progress p K) {s s' : State}
    (hs : step p s = (.cont, s')) : fuelBound K s' < fuelBound K s := by
  unfold step at hs
  cases hi : M.isa.decode p s.pc with
  | none => simp [hi] at hs
  | some i =>
    simp only [hi] at hs
    have hk := h.below _ _ hi
    cases hc : s.charged
    · have h1 := h.cost (M.isa.basicBlockStart p s.pc)
      generalize hcost : M.gasCost p (M.isa.basicBlockStart p s.pc) = c at h1
      by_cases hge : (c : Int) ≤ s.gas
      · have hcb : chargeBlock p s = (.cont, { s with gas := s.gas - c, charged := true }) := by
          simp [chargeBlock, hc, hcost, hge]
        rw [hcb] at hs
        dsimp only at hs
        rcases hx : M.exec p i { s with gas := s.gas - c, charged := true } with ⟨e, s₂⟩
        have hg := h.gas i { s with gas := s.gas - c, charged := true }
        rw [hx] at hs hg
        simp only [Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        have hlt : s₂.gas.toNat + 1 ≤ s.gas.toNat := by simp at hg; omega
        have hle := Nat.mul_le_mul_right (K + 2) hlt
        rw [Nat.succ_mul] at hle
        simp only [fuelBound, hc]
        split <;> omega
      · have hcb : chargeBlock p s = (.oog, s) := by
          simp [chargeBlock, hc, hcost, Int.not_le.mp hge]
        rw [hcb] at hs
        simp at hs
    · have hcb : chargeBlock p s = (.cont, s) := by simp [chargeBlock, hc]
      rw [hcb] at hs
      dsimp only at hs
      rcases hx : M.exec p i s with ⟨e, s₂⟩
      have hg := h.gas i s
      rw [hx] at hs hg
      dsimp only at hg
      simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      cases ht : i.isTerminator
      · have hu := h.up i s s₂ hi ht hx
        simp only [fuelBound, hc, hg, Bool.false_and, Bool.not_false, if_true]
        omega
      · simp only [fuelBound, hc, hg, Exit.keepsGoing, Bool.and_self, Bool.not_true, if_true,
          Bool.false_eq_true, if_false]
        omega

theorem loop_le_fuelBound {p : Program} {K : Nat} (h : Progress p K) :
    ∀ fuel s, (loop p fuel s).1 = .cont → fuel ≤ fuelBound K s
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, s, hc => by
    unfold loop at hc
    rcases hst : step p s with ⟨e, s'⟩
    rw [hst] at hc
    cases e with
    | cont =>
      have := loop_le_fuelBound h fuel s' hc
      have := step_fuelBound h hst
      omega
    | _ => simp at hc

/-- Ψ exits once its fuel exceeds `ϱ·(K + 2) + K + 1`. -/
theorem run_ne_cont {p : Program} {K fuel : Nat} {s : State} (h : Progress p K)
    (hf : s.gas.toNat * (K + 2) + K + 1 < fuel) : (run p fuel s).1 ≠ .cont := by
  have hb : fuelBound K s ≤ s.gas.toNat * (K + 2) + K + 1 := by
    unfold fuelBound; split <;> omega
  unfold run
  split
  · intro hc
    have := loop_le_fuelBound h fuel s hc
    omega
  · simp

/-- Ψ (GP pvm.tex:41): `halt` and `panic` give ı = 0 and `⊥` for the charged flag. -/
theorem run_halt_panic {p : Program} {fuel : Nat} {s : State}
    (h : (run p fuel s).1 = .halt ∨ (run p fuel s).1 = .panic) :
    (run p fuel s).2.pc = 0 ∧ (run p fuel s).2.charged = false := by
  have : ∀ f s, (loop p f s).1 = .halt ∨ (loop p f s).1 = .panic →
      (loop p f s).2.pc = 0 ∧ (loop p f s).2.charged = false := by
    intro f
    induction f with
    | zero => simp [loop]
    | succ f ih =>
      intro s h
      unfold loop at h ⊢
      rcases hst : step p s with ⟨e, s'⟩
      cases e <;> simp_all
  unfold run at h ⊢
  split <;> simp_all

/-- Ψ with no fuel takes no step. -/
theorem run_zero (p : Program) (s : State) : run p 0 s = (.cont, s) := by
  simp [run, loop]

/-- Ψ (GP pvm.tex:46): a program failing v_blob panics on its first step with ϱ unchanged. -/
theorem run_invalid {p : Program} {fuel : Nat} (s : State) (hv : M.isa.valid p = false)
    (hf : 0 < fuel) : run p fuel s = (.panic, { s with pc := 0, charged := false }) := by
  simp [run, hv, show fuel ≠ 0 by omega]

theorem run_valid {p : Program} (fuel : Nat) (s : State) (hv : M.isa.valid p = true) :
    run p fuel s = loop p fuel s := by
  simp [run, hv]

theorem runBlob_some {deblob : Array UInt8 → Option Program} {b : Array UInt8} {p : Program}
    (fuel : Nat) (s : State) (h : deblob b = some p) : runBlob deblob b fuel s = run p fuel s := by
  simp [runBlob, h]

/-- Ψ (GP pvm.tex:46): a blob deblob rejects panics on its first step with ϱ unchanged. -/
theorem runBlob_none {deblob : Array UInt8 → Option Program} {b : Array UInt8} {fuel : Nat}
    (s : State) (h : deblob b = none) (hf : 0 < fuel) :
    runBlob deblob b fuel s = (.panic, { s with pc := 0, charged := false }) := by
  simp [runBlob, h, show fuel ≠ 0 by omega]

theorem runBlob_zero (deblob : Array UInt8 → Option Program) (b : Array UInt8) (s : State) :
    runBlob deblob b 0 s = (.cont, s) := by
  cases h : deblob b <;> simp [runBlob, h, run_zero]

/-- Ψ_H (GP pvm.tex:756) as Ψ_H^* (GP pvm.tex:758-782); a host call ending in `panic` or `oog` keeps ı at its
    `ecalli` (GP pvm.tex:787). `cont` means `calls` or `fuel` ran out. -/
def runHost {X : Type} (p : Program) (fuel : Nat) (f : HostFn X) :
    Nat → State → X → Exit × State × X
  | 0,         s, x => (.cont, s, x)
  | calls + 1, s, x =>
    match run p fuel s with
    | (.host h, s') =>
      match f h s'.gas s'.regs s'.mem x with
      | (.cont, g, r, m, x') =>
        runHost p fuel f calls
          { s' with pc := M.isa.nextPc p s'.pc, gas := g, regs := r, mem := m } x'
      | (.panic, g, r, m, x') => (.panic, { s' with gas := g, regs := r, mem := m }, x')
      | (.oog, g, r, m, x')   => (.oog, { s' with gas := g, regs := r, mem := m }, x')
    | (e, s') => (e, s', x)

/-- Ψ_H handles every host call itself (GP pvm.tex:789). -/
theorem runHost_ne_host {X : Type} {p : Program} {fuel : Nat} {f : HostFn X} (h : Val) :
    ∀ n s x, (runHost p fuel f n s x).1 ≠ .host h
  | 0, _, _ => by simp [runHost]
  | n + 1, s, x => by
    unfold runHost
    rcases hr : run p fuel s with ⟨e, s'⟩
    cases e with
    | host h' =>
      simp only
      rcases f h' s'.gas s'.regs s'.mem x with ⟨_ | _ | _, g, r, m, x'⟩
      · exact runHost_ne_host h n _ _
      all_goals simp
    | _ => simp

/-- The host calls Ψ_H makes from `s` and `x`: the last one returned `ε` and left the machine in `t` with
    context `y`; before the first these are `cont`, `s` and `x`. What `f` returns replaces ϱ, φ, μ and the
    context. The charged flag stays as Ψ left it, and ı passes the `ecalli` on `cont` only (GP pvm.tex:768-780). -/
inductive Called {X : Type} (p : Program) (fuel : Nat) (f : HostFn X) (s : State) (x : X) :
    HostExit → State → X → Prop
  | none : Called p fuel f s x .cont s x
  | call {t u : State} {y z : X} {h : Val} {ε : HostExit} {g : Int} {r : Reg → Val} {m : Mem} :
      Called p fuel f s x .cont t y → run p fuel t = (.host h, u) →
      f h u.gas u.regs u.mem y = (ε, g, r, m, z) →
      Called p fuel f s x ε
        { pc := if ε = .cont then M.isa.nextPc p u.pc else u.pc, gas := g, charged := u.charged,
          regs := r, mem := m } z

theorem runHost_called {X : Type} {p : Program} {fuel : Nat} {f : HostFn X} {s t : State} {x y : X}
    {ε : HostExit} (hc : Called p fuel f s x ε t y) (hε : ε = .cont) (n : Nat) :
    ∃ k, runHost p fuel f k s x = runHost p fuel f n t y := by
  induction hc generalizing n with
  | none => exact ⟨n, rfl⟩
  | call _ hr hf ih =>
    subst hε
    obtain ⟨k, hk⟩ := ih rfl (n + 1)
    exact ⟨k, by rw [hk, runHost]; simp only [hr, hf, if_true]⟩

/-- Ψ_H (GP pvm.tex:767-780) ends as Ψ does from where the last host call left the machine, or, if that call
    returned `panic` or `oog`, right there. Either way the context is the one that call left. -/
theorem runHost_iff {X : Type} {p : Program} {fuel : Nat} {f : HostFn X} {s t : State} {x y : X}
    {e : Exit} (he : e ≠ .cont) :
    (∃ n, runHost p fuel f n s x = (e, t, y)) ↔
      (∃ u, Called p fuel f s x .cont u y ∧ run p fuel u = (e, t) ∧ ∀ h, e ≠ .host h) ∨
      (e = .panic ∧ Called p fuel f s x .panic t y) ∨ (e = .oog ∧ Called p fuel f s x .oog t y) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨s', x', hc, h⟩ : ∃ s' x', Called p fuel f s x .cont s' x' ∧
      runHost p fuel f n s' x' = (e, t, y) := ⟨s, x, .none, hn⟩
    clear hn
    induction n generalizing s' x' with
    | zero => cases h; exact absurd rfl he
    | succ n ih =>
      have hh := fun i => runHost_ne_host (p := p) (fuel := fuel) (f := f) i (n + 1) s' x'
      rw [h] at hh
      unfold runHost at h
      rcases hr : run p fuel s' with ⟨e', u⟩
      rw [hr] at h
      cases e' with
      | host i =>
        dsimp only at h
        rcases hf : f i u.gas u.regs u.mem x' with ⟨_ | _ | _, g, r, m, z⟩ <;> rw [hf] at h <;>
          have hk := hc.call hr hf
        · exact ih _ _ hk h
        · cases h; exact .inr (.inl ⟨rfl, hk⟩)
        · cases h; exact .inr (.inr ⟨rfl, hk⟩)
      | _ => cases h; exact .inl ⟨s', hc, hr, hh⟩
  · rintro (⟨u, hc, hr, hh⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · obtain ⟨k, hk⟩ := runHost_called hc rfl 1
      refine ⟨k, hk.trans ?_⟩
      unfold runHost
      rw [hr]
      cases e <;> simp_all
    all_goals
      cases hc with
      | call hc hr hf =>
        obtain ⟨k, hk⟩ := runHost_called hc rfl 1
        exact ⟨k, by rw [hk, runHost]; simp only [hr, hf]; rfl⟩

/-- Ψ_M (GP pvm.tex:859-883) with `y` for `Y`; `none` means `fuel` or `calls` ran out. -/
def runArgs {X : Type} (deblob : Array UInt8 → Option Program)
    (y : Array UInt8 → Array UInt8 → Option (Array UInt8 × (Reg → Val) × Mem))
    (b : Array UInt8) (pc : Addr) (gas : Nat) (a : Array UInt8) (f : HostFn X) (x : X)
    (fuel calls : Nat) : Option (Int × Output × X) :=
  match y b a with
  | none => some (0, .panic, x)
  | some (c, r, m) =>
    match deblob c with
    | none => some (0, .panic, x)
    | some p =>
      match runHost p fuel f calls { pc, gas, charged := false, regs := r, mem := m } x with
      | (.cont, _, _) => none
      | (.oog, s, x') => some (gas - s.gas, .oog, x')
      | (.halt, s, x') =>
        let o := (s.reg 7).toNat
        let n := (s.reg 8).toNat
        some (gas - s.gas, .ok (if s.mem.readable o n then s.mem.read o n else #[]), x')
      | (_, s, x') => some (gas - s.gas, .panic, x')

/-- `R` of Ψ_M (GP pvm.tex:869-878): whatever the exit, `u` is the gas Ψ_H used and the context is the one it
    ends with. -/
theorem runArgs_iff {X : Type} {deblob : Array UInt8 → Option Program}
    {y : Array UInt8 → Array UInt8 → Option (Array UInt8 × (Reg → Val) × Mem)}
    {b c a : Array UInt8} {pc : Addr} {gas : Nat} {f : HostFn X} {x x' : X} {fuel calls : Nat}
    {r : Reg → Val} {m : Mem} {p : Program} {u : Int} {o : Output}
    (hy : y b a = some (c, r, m)) (hd : deblob c = some p) :
    runArgs deblob y b pc gas a f x fuel calls = some (u, o, x') ↔
      ∃ e s, runHost p fuel f calls { pc, gas, charged := false, regs := r, mem := m } x = (e, s, x') ∧
        u = gas - s.gas ∧
        (e = .oog ∧ o = .oog ∨
         e = .halt ∧ o = .ok (if s.mem.readable (s.reg 7).toNat (s.reg 8).toNat
           then s.mem.read (s.reg 7).toNat (s.reg 8).toNat else #[]) ∨
         (e = .panic ∨ ∃ q, e = .fault q) ∧ o = .panic) := by
  unfold runArgs
  simp only [hy, hd]
  rcases hr : runHost p fuel f calls { pc, gas, charged := false, regs := r, mem := m } x with ⟨e, s, z⟩
  constructor
  · intro h
    cases e with
    | cont => cases h
    | host i => exact absurd (congrArg Prod.fst hr) (runHost_ne_host i _ _ _)
    | _ => cases h; exact ⟨_, _, rfl, rfl, by simp⟩
  · rintro ⟨_, _, h, rfl, h'⟩
    cases h
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | ⟨q, rfl⟩, rfl⟩ <;> rfl

section Gas
variable {p : Program} (hx : ∀ i s, (M.exec p i s).2.gas = s.gas)
include hx

omit hx in
theorem chargeBlock_gas {s : State} (h0 : 0 ≤ s.gas) :
    0 ≤ (chargeBlock p s).2.gas ∧ (chargeBlock p s).2.gas ≤ s.gas := by
  unfold chargeBlock
  split
  · simpa using h0
  · dsimp only
    split
    · rename_i h; simp only [Int.ofNat_eq_natCast] at h ⊢; omega
    · simpa using h0

theorem step_gas {s : State} (h0 : 0 ≤ s.gas) :
    0 ≤ (step p s).2.gas ∧ (step p s).2.gas ≤ s.gas := by
  have hc := chargeBlock_gas (p := p) h0
  unfold step
  cases hi : M.isa.decode p s.pc with
  | none => simpa using h0
  | some i =>
    rcases hcb : chargeBlock p s with ⟨e, s₁⟩
    rw [hcb] at hc
    cases e <;> simp only [hx] <;> exact hc

theorem loop_gas : ∀ fuel (s : State), 0 ≤ s.gas →
    0 ≤ (loop p fuel s).2.gas ∧ (loop p fuel s).2.gas ≤ s.gas
  | 0, s, h0 => by simpa [loop] using h0
  | fuel + 1, s, h0 => by
    have hs := step_gas hx h0
    unfold loop
    rcases hst : step p s with ⟨e, s'⟩
    rw [hst] at hs
    dsimp only at hs
    cases e with
    | cont =>
      have := loop_gas fuel s' hs.1
      dsimp only; omega
    | _ => dsimp only; omega

theorem run_gas {fuel : Nat} {s : State} (h0 : 0 ≤ s.gas) :
    0 ≤ (run p fuel s).2.gas ∧ (run p fuel s).2.gas ≤ s.gas := by
  unfold run
  split
  · exact loop_gas hx fuel s h0
  · simpa using h0

theorem runHost_gas {X : Type} {fuel : Nat} {f : HostFn X}
    (hf : ∀ h g r m x, 0 ≤ g → 0 ≤ (f h g r m x).2.1 ∧ (f h g r m x).2.1 ≤ g) :
    ∀ n (s : State) x, 0 ≤ s.gas →
      0 ≤ (runHost p fuel f n s x).2.1.gas ∧ (runHost p fuel f n s x).2.1.gas ≤ s.gas
  | 0, s, _, h0 => by simpa [runHost] using h0
  | n + 1, s, x, h0 => by
    have hr := run_gas hx (fuel := fuel) h0
    unfold runHost
    rcases hrun : run p fuel s with ⟨e, s'⟩
    rw [hrun] at hr
    dsimp only at hr
    cases e with
    | host h =>
      dsimp only
      have hg := hf h s'.gas s'.regs s'.mem x hr.1
      rcases hfx : f h s'.gas s'.regs s'.mem x with ⟨_ | _ | _, g, r, m, x'⟩ <;>
        rw [hfx] at hg <;> dsimp only at hg ⊢
      · have := runHost_gas (fuel := fuel) hf n
          { s' with pc := M.isa.nextPc p s'.pc, gas := g, regs := r, mem := m } x' hg.1
        dsimp only at this; omega
      all_goals omega
    | _ => dsimp only; omega

end Gas

/-- `0 ≤ u ≤ ϱ` (GP pvm.tex:885) when no instruction or host call raises ϱ or takes it below 0. -/
theorem runArgs_gas {X : Type} {deblob : Array UInt8 → Option Program}
    {y : Array UInt8 → Array UInt8 → Option (Array UInt8 × (Reg → Val) × Mem)}
    {b : Array UInt8} {pc : Addr} {gas : Nat} {a : Array UInt8} {f : HostFn X} {x x' : X}
    {fuel calls : Nat} {u : Int} {o : Output}
    (hx : ∀ p i s, (M.exec p i s).2.gas = s.gas)
    (hf : ∀ h g r m x, 0 ≤ g → 0 ≤ (f h g r m x).2.1 ∧ (f h g r m x).2.1 ≤ g)
    (h : runArgs deblob y b pc gas a f x fuel calls = some (u, o, x')) : 0 ≤ u ∧ u ≤ gas := by
  unfold runArgs at h
  rcases hy : y b a with _ | ⟨c, r, m⟩
  · simp only [hy, Option.some.injEq, Prod.mk.injEq] at h; omega
  rcases hd : deblob c with _ | p
  · simp only [hy, hd, Option.some.injEq, Prod.mk.injEq] at h; omega
  have hg := runHost_gas (hx p) hf (fuel := fuel) calls
    { pc, gas, charged := false, regs := r, mem := m } x (by simp)
  rcases hrh : runHost p fuel f calls { pc, gas, charged := false, regs := r, mem := m } x
    with ⟨e, s, x''⟩
  rw [hrh] at hg
  dsimp only at hg
  simp only [hy, hd, hrh] at h
  cases e <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> omega

end PvmModel
end Pvm
