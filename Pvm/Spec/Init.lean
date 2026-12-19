/-
Spec model — standard program initialization `Y` (GP pvm.tex:791-792, `sec:standardprograminit`).

`Y(𝐩, 𝐚)` splits the JAM blob into metadata `m`, ro data `o`, rw data `w`, heap pages `z`, stack
bytes `s` and the PVM blob (eq:jamblobformat, GP pvm.tex:805-806; eq:ramlayoutfits, GP pvm.tex:809-810), then lays out RAM
(eq:memlayout, GP pvm.tex:813-845) and registers (eq:registers, GP pvm.tex:846-854).
-/
import Pvm.Spec.Serialization

namespace Pvm.Spec
open Pvm

/-- 2^32 — the address-space size (GP overview.tex:175-181). -/
def addrSpace : Nat := 4294967296

/-- `rnp` (GP pvm.tex:808): round up to the nearest `Z_P` (page) boundary. -/
def pageRound (x : Nat) : Nat := pageSize * ((x + pageSize - 1) / pageSize)
/-- `rnq` (GP pvm.tex:808): round up to the nearest `Z_Z` (zone) boundary. -/
def zoneRound (x : Nat) : Nat := zoneSize * ((x + zoneSize - 1) / zoneSize)

/-- The JAM blob's parts: ro data `o`, rw data `w`, heap pages `z`, stack bytes `s`, PVM blob. -/
structure Sections where
  ro    : Array UInt8 := #[]   -- 𝐨
  rw    : Array UInt8 := #[]   -- 𝐰
  heap  : Nat := 0             -- z  (extra heap pages)
  stack : Nat := 0             -- s  (stack size, bytes)
  code  : Array UInt8 := #[]   -- the PVM blob
  deriving Inhabited

/-- `E(↕m) ⌢ E₃(|o|) ⌢ E₃(|w|) ⌢ E₂(z) ⌢ E₃(s) ⌢ o ⌢ w ⌢ E₄(|p|) ⌢ p` (eq:jamblobformat, GP pvm.tex:805-806; `E(↕m)`, GP serialization.tex:56-59).
    `E(|m|)` is canonical and the other lengths fixed-width, so a split that exists is the only
    one. `Y` drops the opaque `m` (GP pvm.tex:855). -/
def sectionsAt (b : Array UInt8) : Option Sections := do
  let (lm, i) ← natAt b 0
  let (_, i) ← octetsAt b i lm
  let (lo, i) ← fixedAt b i 3
  let (lw, i) ← fixedAt b i 3
  let (z, i) ← fixedAt b i 2
  let (s, i) ← fixedAt b i 3
  let (o, i) ← octetsAt b i lo
  let (w, i) ← octetsAt b i lw
  let (lp, i) ← fixedAt b i 4
  let (p, i) ← octetsAt b i lp
  guard (i = b.size)
  pure { ro := o, rw := w, heap := z, stack := s, code := p }

/-- `5Z_Z + rnq(|o|) + rnq(|w| + zZ_P) + rnq(s) + Z_I ≤ 2^32` (eq:ramlayoutfits, GP pvm.tex:809-810). -/
def Sections.fits (sec : Sections) : Bool :=
  5 * zoneSize + zoneRound sec.ro.size + zoneRound (sec.rw.size + sec.heap * pageSize) +
    zoneRound sec.stack + inputSize ≤ addrSpace

/-! ## Region boundaries (eq:memlayout, GP pvm.tex:813-845) -/

def roBase    : Nat := zoneSize                                        -- Z_Z (GP pvm.tex:815-818)
def rwBase    (sec : Sections) : Nat := 2 * zoneSize + zoneRound sec.ro.size  -- (GP pvm.tex:823-826)
def rwEnd     (sec : Sections) : Nat := rwBase sec + pageRound sec.rw.size + sec.heap * pageSize  -- (GP pvm.tex:827-830)
def stackEnd  : Nat := addrSpace - 2 * zoneSize - inputSize            -- = SP (R1)  (GP pvm.tex:831-834)
def stackBase (sec : Sections) : Nat := stackEnd - pageRound sec.stack  -- (GP pvm.tex:831-834)
def argBase   : Nat := addrSpace - zoneSize - inputSize               -- = A0 (R7)  (GP pvm.tex:835-838)

/-! ## Initial registers (eq:registers, GP pvm.tex:846-854) -/

def raInit : Nat := addrSpace - zoneSize                  -- 2^32 - 2^16 = 0xFFFF0000 (GP pvm.tex:848)
def spInit : Nat := addrSpace - 2 * zoneSize - inputSize  -- 0xFEFE0000 (GP pvm.tex:849)
def a0Init : Nat := addrSpace - zoneSize - inputSize      -- 0xFEFF0000 (GP pvm.tex:850)

/-- `ω` at standard init (GP pvm.tex:846-854): R0=RA, R1=SP, R7=A0, R8=A1=|a|, all others 0. -/
def stdInitRegs (argLen : Nat) : Reg → Val := fun r =>
  if r.val == 0 then BitVec.ofNat 64 raInit
  else if r.val == 1 then BitVec.ofNat 64 spInit
  else if r.val == 7 then BitVec.ofNat 64 a0Init
  else if r.val == 8 then BitVec.ofNat 64 argLen
  else 0

/-! ## Initial memory (eq:memlayout, GP pvm.tex:813-845) — value per byte, access per page -/

/-- Per-byte initial RAM value: section bytes where present, else 0 (GP pvm.tex:813-845). -/
def stdInitValue (sec : Sections) (args : Array UInt8) (a : Addr) : UInt8 :=
  let i := a.toNat
  if roBase ≤ i ∧ i < roBase + sec.ro.size then (sec.ro[i - roBase]?).getD 0
  else if rwBase sec ≤ i ∧ i < rwBase sec + sec.rw.size then (sec.rw[i - rwBase sec]?).getD 0
  else if argBase ≤ i ∧ i < argBase + args.size then (args[i - argBase]?).getD 0
  else 0

/-- Per-page initial access (`pg` is the page key `addr >>> pageShift`; regions are page-aligned, so
    each page is uniformly one access).  ro/args ⇒ R (read-only); rw+heap/stack ⇒ W; else unmapped (GP pvm.tex:813-845). -/
def stdInitAccess (sec : Sections) (args : Array UInt8) (pg : Addr) : Access :=
  let base := pg.toNat * pageSize
  if roBase ≤ base ∧ base < roBase + pageRound sec.ro.size then .r
  else if rwBase sec ≤ base ∧ base < rwEnd sec then .w
  else if stackBase sec ≤ base ∧ base < stackEnd then .w
  else if argBase ≤ base ∧ base < argBase + pageRound args.size then .r
  else .inaccessible

/-- `μ` at standard init (GP pvm.tex:813-845). -/
def stdInitMem (sec : Sections) (args : Array UInt8) : Mem :=
  { value := stdInitValue sec args, access := stdInitAccess sec args }

/-- `Y` (GP pvm.tex:794-804): the PVM blob, `ω` and `μ`, or `∅` (GP pvm.tex:812) when no unique split satisfies eq:jamblobformat (GP pvm.tex:805-806) and
    eq:ramlayoutfits (GP pvm.tex:809-810). `𝐚` is `𝔹_{:Z_I}`; a longer one is outside `Y`'s domain and gives `∅`. -/
def Y (b args : Array UInt8) : Option (Array UInt8 × (Reg → Val) × Mem) := do
  guard (args.size ≤ inputSize)
  let sec ← sectionsAt b
  guard sec.fits
  pure (sec.code, stdInitRegs args.size, stdInitMem sec args)

/-- `Y`'s `ω` and `μ` as a machine state at `initPc` (gas/charged come from Ψ_M, GP pvm.tex:867). -/
def stdInit (sec : Sections) (args : Array UInt8) (initPc : Addr) (gas : Int) : State :=
  { pc := initPc, gas := gas, charged := false,
    regs := stdInitRegs args.size, mem := stdInitMem sec args }

theorem ofLE_lt (o : Array UInt8) : ofLE o < 256 ^ o.size := by
  unfold ofLE
  rw [← Array.foldr_toList, ← Array.length_toList]
  induction o.toList with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    have := v.toNat_lt
    omega

theorem fixedAt_lt {b : Array UInt8} {i l x n : Nat} (h : fixedAt b i l = some (x, n)) :
    x < 256 ^ l ∧ n = i + l := by
  simp only [fixedAt, octetsAt] at h
  split at h
  · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := ofLE_lt (b.extract i (i + l))
    rw [Array.size_extract] at this
    exact ⟨by rwa [show min (i + l) b.size - i = l by omega] at this, rfl⟩
  · simp at h

/-- eq:ramlayoutfits (GP pvm.tex:809-810) never fails: the length fields are too narrow to reach it. -/
theorem sectionsAt_fits {b : Array UInt8} {sec : Sections} (h : sectionsAt b = some sec) :
    sec.fits := by
  simp only [sectionsAt, bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨⟨lm, i₀⟩, -, ⟨m, i₀'⟩, -, ⟨lo, i₁⟩, h₁, ⟨lw, i₂⟩, h₂, ⟨z, i₃⟩, h₃, ⟨s, i₄⟩, h₄, ⟨o, i₅⟩, h₅, ⟨w, i₆⟩, h₆,
    ⟨lp, i₇⟩, h₇, ⟨p, i₈⟩, h₈, h⟩ := h
  split at h
  · obtain ⟨_, _, h⟩ := h
    simp only [Option.some.injEq] at h
    subst h
    dsimp only at h₅ h₆ ⊢
    have := (fixedAt_lt h₁).1; have := (fixedAt_lt h₂).1
    have := (fixedAt_lt h₃).1; have := (fixedAt_lt h₄).1
    have := octetsAt_size h₅; have := octetsAt_size h₆
    simp only [Sections.fits, zoneRound, zoneSize, pageSize, inputSize, addrSpace, decide_eq_true_eq]
    omega
  · simp at h

/-- eq:memlayout (GP pvm.tex:813-845) for every octet, in the GP's own constants. -/
def memLayout (o w a : Array UInt8) (z s i : Nat) : UInt8 × Access :=
  let rnp x := 2^12 * ((x + 2^12 - 1) / 2^12)
  let rnq x := 2^16 * ((x + 2^16 - 1) / 2^16)
  if 2^16 ≤ i ∧ i < 2^16 + o.size then (o[i - 2^16]!, .r)
  else if 2^16 + o.size ≤ i ∧ i < 2^16 + rnp o.size then (0, .r)
  else if 2 * 2^16 + rnq o.size ≤ i ∧ i < 2 * 2^16 + rnq o.size + w.size then
    (w[i - (2 * 2^16 + rnq o.size)]!, .w)
  else if 2 * 2^16 + rnq o.size + w.size ≤ i ∧ i < 2 * 2^16 + rnq o.size + rnp w.size + z * 2^12 then
    (0, .w)
  else if 2^32 - 2 * 2^16 - 2^24 - rnp s ≤ i ∧ i < 2^32 - 2 * 2^16 - 2^24 then (0, .w)
  else if 2^32 - 2^16 - 2^24 ≤ i ∧ i < 2^32 - 2^16 - 2^24 + a.size then
    (a[i - (2^32 - 2^16 - 2^24)]!, .r)
  else if 2^32 - 2^16 - 2^24 + a.size ≤ i ∧ i < 2^32 - 2^16 - 2^24 + rnp a.size then (0, .r)
  else (0, .inaccessible)

theorem page_le {x i : Nat} (h : x % 4096 = 0) : (x ≤ i / 4096 * 4096) = (x ≤ i) := by
  apply propext; omega

theorem page_lt {x i : Nat} (h : x % 4096 = 0) : (i / 4096 * 4096 < x) = (i < x) := by
  apply propext; omega

/-- Values by octet and access by page merge into one case per region, the regions being in order. -/
theorem regions {i a b c d e f g h j k l : Nat} {u v w : UInt8} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e)
    (h5 : e ≤ f) (h6 : f ≤ g) (h7 : g ≤ h) (h8 : h ≤ j) (h9 : j ≤ k) (h10 : k ≤ l) :
    ((if a ≤ i ∧ i < b then u else if d ≤ i ∧ i < e then v else if j ≤ i ∧ i < k then w else 0 : UInt8),
      (if a ≤ i ∧ i < c then .r else if d ≤ i ∧ i < f then .w else if g ≤ i ∧ i < h then .w
        else if j ≤ i ∧ i < l then .r else .inaccessible : Access)) =
    if a ≤ i ∧ i < b then (u, .r) else if b ≤ i ∧ i < c then (0, .r)
    else if d ≤ i ∧ i < e then (v, .w) else if e ≤ i ∧ i < f then (0, .w)
    else if g ≤ i ∧ i < h then (0, .w)
    else if j ≤ i ∧ i < k then (w, .r) else if k ≤ i ∧ i < l then (0, .r) else (0, .inaccessible) := by
  rcases Nat.lt_or_ge i d with hd | hd
  · have h1 : ¬d ≤ i := by omega
    have h2 : ¬e ≤ i := by omega
    have h3 : ¬g ≤ i := by omega
    have h4 : ¬j ≤ i := by omega
    have h5 : ¬k ≤ i := by omega
    simp only [h1, h2, h3, h4, h5, false_and, if_false]
    (repeat' split) <;> first | rfl | (exfalso; omega)
  · have h1 : ¬i < b := by omega
    have h2 : ¬i < c := by omega
    simp only [h1, h2, hd, and_false, true_and, if_false]
    rcases Nat.lt_or_ge i g with hg | hg
    · have h3 : ¬g ≤ i := by omega
      have h4 : ¬j ≤ i := by omega
      have h5 : ¬k ≤ i := by omega
      simp only [h3, h4, h5, false_and, if_false]
      (repeat' split) <;> first | rfl | (exfalso; omega)
    · have h3 : ¬i < e := by omega
      have h4 : ¬i < f := by omega
      simp only [h3, h4, hg, and_false, true_and, if_false]
      (repeat' split) <;> first | rfl | (exfalso; omega)

theorem stdInitMem_layout {sec : Sections} {args : Array UInt8} (hf : sec.fits = true)
    (ha : args.size ≤ inputSize) (a : Addr) :
    ((stdInitMem sec args).readByte a, (stdInitMem sec args).accessAt a) =
      memLayout sec.ro sec.rw args sec.heap sec.stack a.toNat := by
  have hp : (a >>> pageShift).toNat = a.toNat / 4096 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hg : ∀ (a : Array UInt8) (i : Nat), (a[i]?).getD 0 = a[i]! := fun a i => by
    rw [getElem!_def]; cases a[i]? <;> rfl
  have hr : ∀ x, x ≤ pageRound x ∧ pageRound x % 4096 = 0 ∧ pageRound x ≤ zoneRound x ∧
      zoneRound x % 4096 = 0 := fun x => by
    simp only [pageRound, zoneRound, pageSize, zoneSize]; omega
  have hz : pageRound sec.rw.size + sec.heap * 4096 ≤ zoneRound (sec.rw.size + sec.heap * 4096) := by
    simp only [pageRound, zoneRound, pageSize, zoneSize]; omega
  have hi : pageRound args.size ≤ 16777216 := by
    simp only [pageRound, pageSize, inputSize] at *; omega
  have h1 := hr sec.ro.size
  have h2 := hr sec.rw.size
  have h3 := hr sec.stack
  have h4 := hr args.size
  have hP : ∀ x, 4096 * ((x + 4096 - 1) / 4096) = pageRound x := fun _ => rfl
  have hZ : ∀ x, 65536 * ((x + 65536 - 1) / 65536) = zoneRound x := fun _ => rfl
  simp only [Sections.fits, decide_eq_true_eq, zoneSize, pageSize, inputSize, addrSpace] at hf
  simp only [memLayout, Mem.readByte, Mem.accessAt, stdInitMem, stdInitValue, stdInitAccess, hp, hg, hP, hZ, roBase,
    rwBase, rwEnd, stackEnd, stackBase, argBase, zoneSize, pageSize, inputSize, addrSpace, Nat.reducePow,
    Nat.reduceMul, Nat.reduceSub]
  generalize pageRound sec.ro.size = po at *
  generalize zoneRound sec.ro.size = qo at *
  generalize pageRound sec.rw.size = pw at *
  generalize pageRound sec.stack = ps at *
  generalize zoneRound sec.stack = qs at *
  generalize pageRound args.size = pa at *
  generalize zoneRound (sec.rw.size + sec.heap * 4096) = qw at *
  simp only [page_le (x := 65536) (by omega), page_le (x := 131072 + qo) (by omega),
    page_le (x := 4278059008 - ps) (by omega), page_le (x := 4278124544) (by omega),
    page_lt (x := 65536 + po) (by omega), page_lt (x := 131072 + qo + pw + sec.heap * 4096) (by omega),
    page_lt (x := 4278059008) (by omega), page_lt (x := 4278124544 + pa) (by omega)]
  exact regions (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- `Y` lays RAM out as eq:memlayout (GP pvm.tex:813-845) says. -/
theorem Y_layout {b args c : Array UInt8} {r : Reg → Val} {m : Mem} (h : Y b args = some (c, r, m)) :
    ∃ sec, sectionsAt b = some sec ∧ c = sec.code ∧
      ∀ a, (m.readByte a, m.accessAt a) = memLayout sec.ro sec.rw args sec.heap sec.stack a.toNat := by
  simp only [Y, bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨_, h1, sec, h2, _, h3, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl⟩ := h
  split at h1 <;> rename_i ha
  · split at h3 <;> rename_i hf
    · exact ⟨sec, h2, rfl, stdInitMem_layout hf ha⟩
    · simp at h3
  · simp at h1

/-- eq:registers (GP pvm.tex:846-854), in the GP's own constants. -/
def regLayout (n : Nat) (i : Reg) : Nat :=
  if i.val = 0 then 2^32 - 2^16 else if i.val = 1 then 2^32 - 2 * 2^16 - 2^24
  else if i.val = 7 then 2^32 - 2^16 - 2^24 else if i.val = 8 then n else 0

/-- `Y` sets the registers as eq:registers (GP pvm.tex:846-854) says. -/
theorem Y_registers {b args c : Array UInt8} {r : Reg → Val} {m : Mem} (h : Y b args = some (c, r, m)) :
    ∀ i, (r i).toNat = regLayout args.size i := by
  simp only [Y, bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨_, h1, sec, -, _, -, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  split at h1 <;> rename_i ha
  · intro i
    simp only [inputSize] at ha
    simp only [stdInitRegs, regLayout, beq_iff_eq]
    repeat' split
    all_goals first | rfl | (simp only [BitVec.toNat_ofNat]; omega)
  · simp at h1

-- eq:registers (GP pvm.tex:846-854).
example : raInit = 0xFFFF0000 := by decide
example : spInit = 0xFEFE0000 := by decide
example : a0Init = 0xFEFF0000 := by decide

end Pvm.Spec
