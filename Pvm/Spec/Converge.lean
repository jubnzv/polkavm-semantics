/-
The 𝔛 simulation (GP pvm.tex:1012-1025) reaches x^final within the fuel of `simFinal`: no step leaks or mints an
execution unit, and every step lowers the potential `pot`. It starts at most five entries a cycle (`start_limit`).
-/
import Pvm.Spec.Gas

namespace Pvm.Spec.Converge
open Pvm Pvm.Spec

theorem row_bounds (d : Isa) (p : Program) (pc : Addr) (i : Instr) :
    (row d p pc i).c ≤ 100 ∧ (row d p pc i).d ≤ 4 ∧ (row d p pc i).x.le ⟨4, 4, 4, 1, 1⟩ = true := by
  have hb : ∀ t, bcost d p pc t ≤ 20 := fun t => by unfold bcost; split <;> omega
  cases i <;> simp only [row, uN, uA, uL, uS, uM, uD] <;>
    refine ⟨?_, ?_, by decide⟩ <;> (try split) <;> first | omega | exact Nat.le_trans (hb _) (by omega)

def wt (e : Entry) : Nat :=
  match e.s with
  | none => 0 | some .fin => 1 | some .exe => e.c + 2 | some .wait => e.c + 3 | some .dec => e.c + 4

def tot (f : Entry → Nat) (l : List Entry) : Nat := (l.map f).sum

theorem tot_mapIdx_le (f g : Entry → Nat) : ∀ (l : List Entry) (u : Nat → Entry → Entry),
    (∀ j e, l[j]? = some e → f (u j e) ≤ g e) →
    tot f (l.mapIdx u) ≤ tot g l ∧
    ((∃ j e, l[j]? = some e ∧ f (u j e) < g e) → tot f (l.mapIdx u) < tot g l)
  | [], u, _ => by simp [tot]
  | a :: l, u, h => by
    have h0 := h 0 a rfl
    have ih := tot_mapIdx_le f g l (fun j => u (j + 1)) (fun j e hj => h (j + 1) e (by simpa using hj))
    simp only [List.mapIdx_cons, tot, List.map_cons, List.sum_cons] at ih ⊢
    refine ⟨by omega, ?_⟩
    rintro ⟨j, e, hj, hlt⟩
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; omega
    | succ j => have := ih.2 ⟨j, e, by simpa using hj, hlt⟩; omega

theorem tot_mapIdx_eq (f g : Entry → Nat) : ∀ (l : List Entry) (u : Nat → Entry → Entry),
    (∀ j e, l[j]? = some e → f (u j e) = g e) → tot f (l.mapIdx u) = tot g l
  | [], u, _ => by simp [tot]
  | a :: l, u, h => by
    have h0 := h 0 a rfl
    have ih := tot_mapIdx_eq f g l (fun j => u (j + 1)) (fun j e hj => h (j + 1) e (by simpa using hj))
    simp only [List.mapIdx_cons, tot, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem tot_modify (f : Entry → Nat) (u : Entry → Entry) : ∀ (l : List Entry) (n : Nat) (e : Entry),
    l[n]? = some e → tot f (l.modify n u) + f e = tot f l + f (u e)
  | [], n, e, h => by simp at h
  | a :: l, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.modify_zero_cons, tot, List.map_cons, List.sum_cons]; omega
  | a :: l, n + 1, e, h => by
    have := tot_modify f u l n e (by simpa using h)
    simp only [List.modify_succ_cons, tot, List.map_cons, List.sum_cons] at this ⊢; omega

theorem tot_add (f g : Entry → Nat) (l : List Entry) : tot (fun e => f e + g e) l = tot f l + tot g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tot, List.map_cons, List.sum_cons] at ih ⊢; omega


def held (e : Entry) : Bool := e.s == some .exe && decide (0 < e.c)
def full : Units := ⟨4, 4, 4, 1, 1⟩

structure Proj (π : Units → Nat) : Prop where
  add : ∀ x y : Units, π (x + y) = π x + π y
  sub : ∀ x y : Units, π (x - y) = π x - π y
  le  : ∀ x y : Units, x.le y = true → π x ≤ π y

theorem projs : Proj Units.a ∧ Proj Units.l ∧ Proj Units.s ∧ Proj Units.m ∧ Proj Units.d := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> intro x y <;>
    first | rfl | (simp only [Units.le, Bool.and_eq_true, decide_eq_true_eq]; omega)

def hu (π : Units → Nat) (e : Entry) : Nat := if held e then π e.t else 0

structure PInv (x : Sim) : Prop where
  fin : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → e.s = none ∨ e.s = some .fin → e.c = 0
  pos : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → e.s = some .dec ∨ e.s = some .wait → 0 < e.c
  dep : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → ∀ k ∈ e.p, k < j
  cap : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → e.t.le full = true
  /-- 𝔛 neither leaks nor mints units. -/
  con : ∀ π, Proj π → π x.t + tot (hu π) x.r.toList = π full
  sta : x.e < 5 → ∃ (j : Nat) (e : Entry), x.r[j]? = some e ∧ held e = true

theorem tot_map (f : Entry → Nat) (u : Entry → Entry) (h : ∀ e, f (u e) = f e) (l : List Entry) :
    tot f (l.map u) = tot f l := by
  simp only [tot, List.map_map]; congr 1; exact List.map_congr_left fun e _ => h e

theorem inv_map {x : Sim} (h : PInv x) (u : Entry → Entry) (i : Option Addr) (d : Nat)
    (hu' : ∀ e, (u e).s = e.s ∧ (u e).c = e.c ∧ (u e).p = e.p ∧ (u e).t = e.t) :
    PInv { x with i := i, d := d, r := x.r.map u } := by
  have g : ∀ j e, (x.r.map u)[j]? = some e → ∃ a, x.r[j]? = some a ∧ u a = e := fun j e he => by
    rw [Array.getElem?_map] at he
    cases ha : x.r[j]? with
    | none => simp [ha] at he
    | some a => exact ⟨a, ha, by simpa [ha] using he⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j e he; obtain ⟨a, ha, rfl⟩ := g j e he; rw [(hu' a).1, (hu' a).2.1]; exact h.fin j a ha
  · intro j e he; obtain ⟨a, ha, rfl⟩ := g j e he; rw [(hu' a).1, (hu' a).2.1]; exact h.pos j a ha
  · intro j e he; obtain ⟨a, ha, rfl⟩ := g j e he; rw [(hu' a).2.2.1]; exact h.dep j a ha
  · intro j e he; obtain ⟨a, ha, rfl⟩ := g j e he; rw [(hu' a).2.2.2]; exact h.cap j a ha
  · intro π hπ
    have := tot_map (hu π) u (fun e => by simp [hu, held, hu' e]) x.r.toList
    simp only [Array.toList_map, this]; exact h.con π hπ
  · intro he
    obtain ⟨j, e, hj, hh⟩ := h.sta he
    exact ⟨j, u e, by simp [hj], by simp only [held, (hu' e).1, (hu' e).2.1]; exact hh⟩

theorem inv_push {x : Sim} (h : PInv x) {e : Entry} (hs : e.s = some .dec) (hc : 0 < e.c)
    (hp : ∀ k ∈ e.p, k < x.r.size) (ht : e.t.le full = true) : PInv { x with r := x.r.push e } := by
  have g : ∀ j a, (x.r.push e)[j]? = some a → (j = x.r.size ∧ a = e) ∨ x.r[j]? = some a := fun j a ha => by
    rw [Array.getElem?_push] at ha
    split at ha
    · exact .inl ⟨by assumption, (Option.some.inj ha).symm⟩
    · exact .inr ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a ha; rcases g j a ha with ⟨rfl, rfl⟩ | ha
    · simp [hs]
    · exact h.fin j a ha
  · intro j a ha; rcases g j a ha with ⟨rfl, rfl⟩ | ha
    · exact fun _ => hc
    · exact h.pos j a ha
  · intro j a ha; rcases g j a ha with ⟨rfl, rfl⟩ | ha
    · exact hp
    · exact h.dep j a ha
  · intro j a ha; rcases g j a ha with ⟨rfl, rfl⟩ | ha
    · exact ht
    · exact h.cap j a ha
  · intro π hπ
    have := h.con π hπ
    simp only [tot, Array.toList_push, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hu, held, hs] at this ⊢
    simpa using this
  · intro he
    obtain ⟨j, a, hj, hh⟩ := h.sta he
    refine ⟨j, a, ?_, hh⟩
    have : j < x.r.size := (Array.getElem?_eq_some_iff.mp hj).1
    show (x.r.push e)[j]? = some a
    rw [Array.getElem?_push, if_neg (by omega)]; exact hj

theorem inv_ingest {d : Isa} {p : Program} {pc : Addr} {x : Sim} (h : PInv x) : PInv (ingest d p pc x) := by
  have key : ∀ (s r : List Reg) (c k : Nat) (t : Units) (i : Option Addr), 0 < c → t.le full = true →
      PInv { x with
        i := i, d := k
        r := (x.r.map fun e => { e with r := e.r.filter (· ∉ r) }).push (Entry.mk (some .dec) c
          ((List.range x.r.size).filter fun j => x.r[j]?.any (·.r.any s.contains)) r t) } := by
    intro s r c k t i hc ht
    refine inv_push (e := Entry.mk (some .dec) c
        ((List.range x.r.size).filter fun j => x.r[j]?.any (·.r.any s.contains)) r t)
      (inv_map h (fun e => { e with r := e.r.filter (· ∉ r) }) i k fun e => ⟨rfl, rfl, rfl, rfl⟩) rfl hc ?_ ht
    intro k hk
    simpa using List.mem_range.mp (List.mem_filter.mp hk).1
  unfold ingest
  dsimp only
  split
  · exact inv_map h _ _ _ fun e => ⟨rfl, rfl, rfl, rfl⟩
  · rename_i hn
    exact key _ _ _ _ _ _ (row_c_pos d p pc _ (fun r a => hn r a)) (row_bounds d p pc _).2.2

theorem ready_some {x : Sim} {n : Nat} (h : ready x = some n) :
    ∃ e, x.r[n]? = some e ∧ e.s = some .wait ∧ e.t.le x.t = true := by
  obtain ⟨hn, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨x.r[n], Array.getElem?_eq_getElem hn, hp.1.1, hp.1.2⟩

theorem inv_start {x : Sim} {n : Nat} (h : PInv x) (hr : ready x = some n) : PInv (start x n) := by
  obtain ⟨a, ha, hs, ht⟩ := ready_some hr
  have hc := h.pos n a ha (.inr hs)
  have g : ∀ j e, (x.r.modify n fun e => { e with s := some .exe })[j]? = some e →
      (j = n ∧ e = { a with s := some .exe }) ∨ x.r[j]? = some e := fun j e he => by
    rw [Array.getElem?_modify] at he
    split at he
    · rename_i hj; subst hj; rw [ha] at he; exact .inl ⟨rfl, (Option.some.inj he).symm⟩
    · exact .inr he
  unfold start
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j e he; rcases g j e he with ⟨rfl, rfl⟩ | he
    · simp
    · exact h.fin j e he
  · intro j e he; rcases g j e he with ⟨rfl, rfl⟩ | he
    · simp
    · exact h.pos j e he
  · intro j e he; rcases g j e he with ⟨rfl, rfl⟩ | he
    · exact h.dep j a ha
    · exact h.dep j e he
  · intro j e he; rcases g j e he with ⟨rfl, rfl⟩ | he
    · exact h.cap j a ha
    · exact h.cap j e he
  · intro π hπ
    have h1 := h.con π hπ
    have h2 := hπ.le _ _ ht
    have h3 := tot_modify (hu π) (fun e => { e with s := some .exe }) x.r.toList n a (by simpa using ha)
    simp only [hu, held, hs, hc] at h3
    simp only [ha, Option.map_some, Option.getD_some, hπ.sub, Array.toList_modify]
    simp at h3
    omega
  · intro _
    refine ⟨n, { a with s := some .exe }, ?_, by simp [held, hc]⟩
    show (x.r.modify n _)[n]? = _
    rw [Array.getElem?_modify, if_pos rfl, ha]; rfl

def brk (x : Sim) : Nat := (x.r.findIdx? fun e => !(e.s == some .fin || e.s == none)).getD x.r.size

theorem brk_lt {x : Sim} {j : Nat} {e : Entry} (hj : j < brk x) (he : x.r[j]? = some e) :
    e.s = some .fin ∨ e.s = none := by
  obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.mp he
  unfold brk at hj
  cases hq : x.r.findIdx? fun e => !(e.s == some .fin || e.s == none) with
  | none =>
    have := Array.findIdx?_eq_none_iff.mp hq _ (Array.getElem_mem hl)
    simp at this; exact Decidable.or_iff_not_imp_left.mpr this
  | some q =>
    rw [hq] at hj
    have := (Array.findIdx?_eq_some_iff_getElem.mp hq).2.2 j hj
    simp at this; exact Decidable.or_iff_not_imp_left.mpr this

theorem brk_at {x : Sim} {e : Entry} (he : x.r[brk x]? = some e) : e.s ≠ some .fin ∧ e.s ≠ none := by
  unfold brk at he
  cases hq : x.r.findIdx? fun e => !(e.s == some .fin || e.s == none) with
  | none => rw [hq] at he; simp at he
  | some q =>
    rw [hq] at he
    obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hq
    rw [Option.getD_some, Array.getElem?_eq_getElem h1] at he
    cases he
    simp at h2
    exact ⟨h2.1, fun h => by simp [h] at h2⟩

def nxt (q j : Nat) (e : Entry) : Entry :=
  { e with
    s := if j < q then none else match e.s with
      | some .dec => some .wait
      | some .exe => if e.c == 0 then some .fin else e.s
      | s => s
    c := if e.s == some .exe && e.c > 0 then e.c - 1 else e.c }

theorem tick_r (x : Sim) : (tick x).r = x.r.mapIdx (nxt (brk x)) := rfl

theorem tick_get {x : Sim} {j : Nat} {e : Entry} (h : (tick x).r[j]? = some e) :
    ∃ a, x.r[j]? = some a ∧ e = nxt (brk x) j a := by
  rw [tick_r, Array.getElem?_mapIdx] at h
  cases ha : x.r[j]? with
  | none => simp [ha] at h
  | some a => exact ⟨a, rfl, by simpa [ha] using h.symm⟩

def rel (π : Units → Nat) (e : Entry) : Nat := if e.s == some .exe && e.c == 1 then π e.t else 0

theorem fold_rel {π : Units → Nat} (hπ : Proj π) : ∀ (l : List Entry) (t : Units),
    π (l.foldl (fun t e => if e.s == some .exe && e.c == 1 then t + e.t else t) t) = π t + tot (rel π) l
  | [], t => by simp [tot]
  | a :: l, t => by
    rw [List.foldl_cons, fold_rel hπ l]
    simp only [tot, List.map_cons, List.sum_cons, rel]
    split <;> (try simp only [hπ.add]) <;> omega

theorem inv_tick {x : Sim} (h : PInv x) : PInv (tick x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j e he
    obtain ⟨a, ha, rfl⟩ := tick_get he
    have h1 := h.fin j a ha
    intro hs
    by_cases hj : j < brk x
    · rcases brk_lt hj ha with h2 | h2 <;> simp [nxt, h2] at h1 ⊢ <;> exact h1
    · cases h2 : a.s with
      | none => simp [nxt, h2] at h1 ⊢; exact h1
      | some s =>
        cases s with
        | exe => by_cases hc : a.c = 0 <;> simp [nxt, h2, hj, hc] at hs ⊢
        | fin => simp [nxt, h2] at h1 ⊢; exact h1
        | dec => simp [nxt, h2, hj] at hs
        | wait => simp [nxt, h2, hj] at hs
  · intro j e he
    obtain ⟨a, ha, rfl⟩ := tick_get he
    have h1 := h.pos j a ha
    intro hs
    by_cases hj : j < brk x
    · simp [nxt, hj] at hs
    · cases h2 : a.s with
      | none => simp [nxt, h2, hj] at hs
      | some s =>
        cases s <;> simp [nxt, h2, hj] at h1 hs ⊢ <;> first | exact h1 | (split at hs <;> simp at hs)
  · intro j e he; obtain ⟨a, ha, rfl⟩ := tick_get he; exact h.dep j a ha
  · intro j e he; obtain ⟨a, ha, rfl⟩ := tick_get he; exact h.cap j a ha
  · intro π hπ
    have h1 := h.con π hπ
    have h2 := fold_rel hπ x.r.toList x.t
    have h3 := tot_mapIdx_eq (hu π) (fun e => if e.s == some .exe && decide (1 < e.c) then π e.t else 0)
      x.r.toList (nxt (brk x)) (fun j a ha => by
        have ha : x.r[j]? = some a := by simpa using ha
        by_cases hj : j < brk x
        · rcases brk_lt hj ha with h2 | h2 <;> simp [hu, held, nxt, h2, hj]
        · cases h2 : a.s with
          | none => simp [hu, held, nxt, h2, hj]
          | some s =>
            cases s <;> simp [hu, held, nxt, h2, hj]
            by_cases hc : a.c = 0
            · simp [hc]
            · by_cases h1 : 1 < a.c
              · simp [hc, h1, show 0 < a.c by omega, show 0 < a.c - 1 by omega]
              · simp [show a.c = 1 by omega])
    have h4 := tot_add (fun e => if e.s == some .exe && decide (1 < e.c) then π e.t else 0) (rel π) x.r.toList
    have h5 : (fun e : Entry => (if e.s == some .exe && decide (1 < e.c) then π e.t else 0) + rel π e) = hu π := by
      funext e
      by_cases hs : e.s = some .exe
      · rcases Nat.lt_trichotomy e.c 1 with hc | hc | hc
        · simp [rel, hu, held, hs, show e.c = 0 by omega]
        · simp [rel, hu, held, hs, hc]
        · simp [rel, hu, held, hs, hc, show 0 < e.c by omega, show e.c ≠ 1 by omega]
      · simp [rel, hu, held, hs]
    rw [h5] at h4
    rw [tick_r, Array.toList_mapIdx]
    have h6 : (tick x).t = x.r.toList.foldl (fun t e => if e.s == some .exe && e.c == 1 then t + e.t else t) x.t := by
      rw [Array.foldl_toList]; rfl
    rw [h6]
    change _ + tot (hu π) (x.r.toList.mapIdx (nxt (brk x))) = _
    omega
  · intro he
    exact absurd he (Nat.lt_irrefl 5)

/-- Potential: 106 per instruction still to decode, the cycles left in the buffer, 1 for a spent decoder. -/
def pot (p : Program) (x : Sim) : Nat :=
  tot wt x.r.toList + (if x.d < 4 then 1 else 0) +
    (match x.i with | none => 0 | some pc => (p.code.size - pc.toNat + 1) * 106)

/-- The encoding moves forward and decodes nothing past the code. -/
def Fwd (d : Isa) (p : Program) : Prop :=
  ∀ pc i, d.decode p pc = some i → pc.toNat < p.code.size ∧ pc.toNat < (d.nextPc p pc).toNat

theorem pot_ingest {d : Isa} {p : Program} (hd : Fwd d p) {pc : Addr} {x : Sim} (hi : x.i = some pc) :
    pot p (ingest d p pc x) < pot p x := by
  have hf : (instrAt d p pc).isTerminator = false →
      p.code.size - (d.nextPc p pc).toNat + 1 + 1 ≤ p.code.size - pc.toNat + 1 := fun ht => by
    unfold instrAt at ht
    cases hc : d.decode p pc with
    | none => rw [hc] at ht; simp [Instr.isTerminator] at ht
    | some i => have := hd pc i hc; omega
  have hb := row_bounds d p pc (instrAt d p pc)
  have hm : ∀ r : List Reg, tot wt ((x.r.map fun e => { e with r := e.r.filter (· ∉ r) }).toList) = tot wt x.r.toList :=
    fun r => by rw [Array.toList_map]; refine tot_map wt _ ?_ _; intro e; rfl
  unfold ingest
  dsimp only
  split
  · rename_i r a he
    have hf := hf (by rw [he]; rfl)
    have : tot wt ((x.r.map fun e => { e with
               r := if e.r.any (srcRegs (instrAt d p pc)).contains then
                      e.r ++ (dstRegs (instrAt d p pc)).filter (· ∉ e.r)
                    else e.r.filter (· ∉ dstRegs (instrAt d p pc)) }).toList) = tot wt x.r.toList := by
      rw [Array.toList_map]; refine tot_map wt _ ?_ _; intro e; rfl
    simp only [pot, hi]
    rw [this]
    split <;> split <;> omega
  · simp only [pot, hi, Array.toList_push]
    have := hm (dstRegs (instrAt d p pc))
    simp only [tot, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, wt] at this ⊢
    rw [this]
    cases ht : (instrAt d p pc).isTerminator with
    | true => simp only [↓reduceIte]; split <;> split <;> omega
    | false => have hf := hf ht; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega

theorem pot_start {p : Program} {x : Sim} {n : Nat} (hr : ready x = some n) : pot p (start x n) < pot p x := by
  obtain ⟨a, ha, hs, -⟩ := ready_some hr
  have h := tot_modify wt (fun e => { e with s := some .exe }) x.r.toList n a (by simpa using ha)
  simp only [wt, hs] at h
  have h1 : tot wt (start x n).r.toList < tot wt x.r.toList := by
    simp only [start, Array.toList_modify]
    unfold wt at h ⊢
    omega
  exact Nat.add_lt_add_right (Nat.add_lt_add_right h1 _) _

theorem wt_nxt {x : Sim} {j : Nat} {a : Entry} (ha : x.r[j]? = some a) :
    wt (nxt (brk x) j a) ≤ wt a ∧
      (a.s = some .dec ∨ a.s = some .exe ∨ (j < brk x ∧ a.s ≠ none) → wt (nxt (brk x) j a) < wt a) := by
  by_cases hj : j < brk x
  · rcases brk_lt hj ha with h2 | h2 <;> simp [wt, nxt, h2, hj]
  · cases h2 : a.s with
    | none => simp [wt, nxt, h2, hj]
    | some s =>
      cases s <;> simp [wt, nxt, h2, hj]
      by_cases hc : a.c = 0
      · simp [hc]
      · simp [hc, show 0 < a.c by omega]; omega

theorem le_full {x : Sim} (h : PInv x) (hn : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → held e = false) {u : Units}
    (hu' : u.le full = true) : u.le x.t = true := by
  have hz : ∀ π, Proj π → π u ≤ π x.t := fun π hπ => by
    have h1 := h.con π hπ
    have h2 : tot (hu π) x.r.toList = 0 := by
      have : ∀ l : List Entry, (∀ e ∈ l, held e = false) → tot (hu π) l = 0 := fun l => by
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro hl
          have := ih fun e he => hl e (List.mem_cons_of_mem _ he)
          simp only [tot, List.map_cons, List.sum_cons] at this ⊢
          rw [this]; simp [hu, hl a List.mem_cons_self]
      refine this _ fun e he => ?_
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
      exact hn j e (by simpa using hj)
    have := hπ.le _ _ hu'
    omega
  obtain ⟨pa, pl, ps, pm, pd⟩ := projs
  simp only [Units.le, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hz _ pa, hz _ pl⟩, hz _ ps⟩, hz _ pm⟩, hz _ pd⟩

theorem pot_tick {p : Program} {x : Sim} (h : PInv x)
    (h2 : ∀ n, ready x = some n → x.e = 0)
    (h3 : (∀ (j : Nat) (e : Entry), x.r[j]? = some e → e.s = none) → x.d < 4) : pot p (tick x) < pot p x := by
  have hw := tot_mapIdx_le wt wt x.r.toList (nxt (brk x)) fun j a ha => (wt_nxt (x := x) (by simpa using ha)).1
  have hd : pot p (tick x) = tot wt (x.r.toList.mapIdx (nxt (brk x))) + 0 +
      (match x.i with | none => 0 | some pc => (p.code.size - pc.toNat + 1) * 106) := by
    unfold pot; rw [tick_r, Array.toList_mapIdx]; rfl
  rw [hd]
  unfold pot
  by_cases hs : ∃ (j : Nat) (a : Entry), x.r[j]? = some a ∧
      (a.s = some .dec ∨ a.s = some .exe ∨ (j < brk x ∧ a.s ≠ none))
  · obtain ⟨j, a, ha, hc⟩ := hs
    have := hw.2 ⟨j, a, by simpa using ha, (wt_nxt ha).2 hc⟩
    omega
  · have hs : ∀ (j : Nat) (a : Entry), x.r[j]? = some a →
        a.s ≠ some .dec ∧ a.s ≠ some .exe ∧ (j < brk x → a.s = none) := fun j a ha =>
      ⟨fun h => hs ⟨j, a, ha, .inl h⟩, fun h => hs ⟨j, a, ha, .inr (.inl h)⟩,
       fun hj => Classical.byContradiction fun h => hs ⟨j, a, ha, .inr (.inr ⟨hj, h⟩)⟩⟩
    have hn : ∀ (j : Nat) (e : Entry), x.r[j]? = some e → held e = false := fun j e he => by
      simp [held, (hs j e he).2.1]
    cases hq : x.r[brk x]? with
    | none =>
      have hq := Array.getElem?_eq_none_iff.mp hq
      have := h3 fun j e he => (hs j e he).2.2 (by
        have := (Array.getElem?_eq_some_iff.mp he).1; omega)
      rw [if_pos this]
      omega
    | some a =>
      exfalso
      have ha := brk_at hq
      have hwt : a.s = some .wait := by
        have := hs _ a hq
        cases h : a.s with
        | none => exact absurd h ha.2
        | some s => cases s <;> simp_all
      obtain ⟨hl, hga⟩ := Array.getElem?_eq_some_iff.mp hq
      have : ready x ≠ none := fun hr => by
        have := Array.findIdx?_eq_none_iff.mp hr a (hga ▸ Array.getElem_mem hl)
        rw [hwt, le_full h hn (h.cap _ a hq)] at this
        simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, List.all_eq_false] at this
        obtain ⟨k, hk, hk'⟩ := this
        have hkl := h.dep _ a hq k hk
        have he : x.r[k]? = some x.r[k] := Array.getElem?_eq_getElem (by omega)
        have := h.fin k _ he (.inl ((hs k _ he).2.2 hkl))
        simp [he, this] at hk'
      cases hr : ready x with
      | none => exact this hr
      | some n =>
        obtain ⟨j, e, he, hh⟩ := h.sta (by have := h2 n hr; omega)
        rw [hn j e he] at hh
        exact absurd hh (by simp)

theorem step {d : Isa} {p : Program} (hd : Fwd d p) {x y : Sim} (h : PInv x) (hs : simStep d p x = some y) :
    PInv y ∧ pot p y < pot p x := by
  unfold simStep at hs
  dsimp only at hs
  split at hs
  · rename_i pc hp
    cases hs
    exact ⟨inv_ingest h, pot_ingest hd (Option.filter_eq_some_iff.mp hp).1⟩
  · rename_i hp
    split at hs
    · rename_i n hn
      cases hs
      have := (Option.filter_eq_some_iff.mp hn).1
      exact ⟨inv_start h this, pot_start this⟩
    · rename_i hn
      split at hs
      · cases hs
      · rename_i hl
        cases hs
        refine ⟨inv_tick h, pot_tick h ?_ ?_⟩
        · intro n hr
          have := hn n
          rw [hr] at this
          simpa using this
        · intro hz
          have hc : x.r.countP (·.s.isSome) = 0 := by
            refine Array.countP_eq_zero.mpr fun e he => ?_
            obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem he
            simp [hz j _ (Array.getElem?_eq_getElem hj)]
          rw [hc] at hl hp
          cases hi : x.i with
          | none => simp [hi] at hl
          | some pc =>
            have := hp pc
            rw [hi] at this
            simp at this
            have := (row_bounds d p pc (instrAt d p pc)).2.1
            omega

theorem sim_done {d : Isa} {p : Program} (hd : Fwd d p) : ∀ (f : Nat) (x : Sim), PInv x → pot p x ≤ f →
    simStep d p (sim d p f x) = none
  | 0, x, h, hf => by
    unfold sim
    cases hs : simStep d p x with
    | none => rfl
    | some y => have := (step hd h hs).2; omega
  | f + 1, x, h, hf => by
    unfold sim
    cases hs : simStep d p x with
    | none => exact hs
    | some y => have := step hd h hs; exact sim_done hd f y this.1 (by omega)

theorem init_inv (pc : Addr) : PInv ⟨some pc, 0, 4, 5, ⟨4, 4, 4, 1, 1⟩, #[]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tot, full]

/-- 𝔛 has converged: the fuel never truncates x^final. -/
theorem simFinal_converged {d : Isa} {p : Program} (hd : Fwd d p) (pc : Addr) :
    simStep d p (simFinal d p pc) = none := by
  refine sim_done hd _ _ (init_inv pc) ?_
  simp only [pot, tot]
  simp
  have : (p.code.size - pc.toNat + 1) * 106 ≤ (p.code.size + 1) * 106 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Entries in EXE. Only 𝔛'' adds one and only 𝔛''' takes any away. -/
def exes (x : Sim) : Nat := x.r.countP (·.s == some .exe)

theorem exes_tot (x : Sim) : exes x = tot (fun e => if e.s == some .exe then 1 else 0) x.r.toList := by
  unfold exes tot
  rw [← Array.countP_toList]
  induction x.r.toList with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, ih, List.map_cons, List.sum_cons]; omega

theorem exes_ingest (d : Isa) (p : Program) (pc : Addr) (x : Sim) : exes (ingest d p pc x) = exes x := by
  unfold ingest
  dsimp only
  split <;> simp [exes, Array.countP_map, Function.comp_def]

theorem exes_start {x : Sim} {n : Nat} (hr : ready x = some n) : exes (start x n) = exes x + 1 := by
  obtain ⟨a, ha, hs, -⟩ := ready_some hr
  have := tot_modify (fun e => if e.s == some .exe then 1 else 0) (fun e => { e with s := some .exe })
    x.r.toList n a (by simpa using ha)
  rw [exes_tot, exes_tot]
  simpa [start, hs] using this

/-- Within a cycle each start takes one from `e`; the cycle ends with an entry still ready only at `e = 0`. -/
theorem step_exes {d : Isa} {p : Program} {x y : Sim} (hs : simStep d p x = some y) :
    y.c = x.c ∧ y.e + exes y = x.e + exes x ∨ y = tick x ∧ ∀ n, ready x = some n → x.e = 0 := by
  unfold simStep at hs
  dsimp only at hs
  split at hs
  · cases hs
    refine .inl ⟨?_, ?_⟩
    · unfold ingest; dsimp only; split <;> rfl
    · rw [exes_ingest]; unfold ingest; dsimp only; split <;> rfl
  · split at hs
    · rename_i n hn
      cases hs
      obtain ⟨hr, he⟩ := Option.filter_eq_some_iff.mp hn
      have he : 0 < x.e := by simpa using he
      rw [exes_start hr]
      exact .inl ⟨rfl, by simp only [start]; omega⟩
    · rename_i hn
      split at hs
      · cases hs
      · cases hs
        refine .inr ⟨rfl, fun n hr => ?_⟩
        have := hn n
        rw [hr] at this
        simpa using this

theorem sim_exes (d : Isa) (p : Program) : ∀ (f : Nat) (x : Sim), x.c ≤ (sim d p f x).c ∧
    ((sim d p f x).c = x.c → (sim d p f x).e + exes (sim d p f x) = x.e + exes x)
  | 0, x => ⟨Nat.le_refl _, fun _ => rfl⟩
  | f + 1, x => by
    unfold sim
    cases hs : simStep d p x with
    | none => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | some y =>
      have ih := sim_exes d p f y
      dsimp only
      rcases step_exes hs with ⟨hc, he⟩ | ⟨rfl, -⟩
      · exact ⟨by omega, fun h => by have := ih.2 (by omega); omega⟩
      · have : (tick x).c = x.c + 1 := rfl
        exact ⟨by omega, fun h => by omega⟩

/-- At most five entries go from WAIT to EXE between two 𝔛''' (GP pvm.tex:929, GP pvm.tex:1019, GP pvm.tex:1120), and
    the next 𝔛''' leaves a ready entry waiting only if exactly five did. -/
theorem start_limit {d : Isa} {p : Program} {f : Nat} {x y : Sim} (hs : sim d p f (tick x) = y)
    (hc : y.c = (tick x).c) :
    exes y ≤ exes (tick x) + 5 ∧
      (simStep d p y = some (tick y) → ready y ≠ none → exes y = exes (tick x) + 5) := by
  subst hs
  have h := (sim_exes d p f (tick x)).2 hc
  have h5 : (tick x).e = 5 := rfl
  refine ⟨by omega, fun ht hr => ?_⟩
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hr
  rcases step_exes ht with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (Nat.succ_ne_self _)
  · have := h n hn; omega

end Pvm.Spec.Converge
