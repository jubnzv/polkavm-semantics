/-
Block starts ϖ (GP pvm.tex:137-139) and 𝔏 (GP pvm.tex:143-148): the searches of both ISAs compute the sets they
stand for.
-/
import Pvm.Isa.Revive
import Pvm.Isa.L64

namespace Pvm
open Pvm.Spec

/-- m = max(j ∈ ϖ : j ≤ ı) (GP pvm.tex:143-148), and 0 when there is no such j. -/
def IsLast (w : Nat → Bool) (i m : Nat) : Prop :=
  (w m = true ∧ m ≤ i ∧ ∀ j, w j = true → j ≤ i → j ≤ m) ∨ (m = 0 ∧ ∀ j, w j = true → ¬j ≤ i)

theorem find_last {w : Nat → Bool} : ∀ {l : List Nat}, l.Pairwise (· < ·) →
    match l.reverse.find? w with
    | some m => m ∈ l ∧ w m = true ∧ ∀ j ∈ l, w j = true → j ≤ m
    | none => ∀ j ∈ l, w j = false
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have ih := find_last (w := w) h2
    rw [List.reverse_cons, List.find?_append]
    cases hl : l.reverse.find? w with
    | some m =>
      rw [hl] at ih
      refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, fun j hj hw => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_of_lt (h1 m ih.1)
      · exact ih.2.2 j hj hw
    | none =>
      rw [hl] at ih
      cases ha : w a with
      | true =>
        simp only [List.find?_cons, ha, Option.none_or]
        refine ⟨List.mem_cons_self, trivial, fun j hj hw => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.le_refl _
        · rw [ih j hj] at hw; cases hw
      | false =>
        simp only [List.find?_cons, ha, List.find?_nil, Option.none_or]
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ha
        · exact ih j hj

namespace Revive

theorem inT_lt {p : Program} {n : Nat} (h : inT p n = true) : n < p.code.size := by
  rcases Nat.lt_or_ge n p.code.size with h1 | h1
  · exact h1
  · simp [inT, isT, ins, Array.getElem?_eq_none h1] at h

theorem inU_lt {p : Program} {n : Nat} (h : inU p n = true) : n < p.code.size := by
  rcases Nat.lt_or_ge n p.code.size with h1 | h1
  · exact h1
  · simp [inU, ins, Array.getElem?_eq_none h1] at h

/-- ϖ (GP pvm.tex:137-139). -/
theorem isBlockStart_iff {p : Program} {j : Nat} :
    isBlockStart p j = true ↔
      (j = 0 ∨ ∃ n, n < p.code.size ∧ inT p n = true ∧ j = n + 1 + skip p n) ∧ inU p j = true := by
  unfold isBlockStart
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hu, h | ⟨d, -, ht, he⟩⟩
    · exact ⟨.inl h, hu⟩
    · exact ⟨.inr ⟨_, inT_lt ht, ht, he.symm⟩, hu⟩
  · rintro ⟨h | ⟨n, -, ht, rfl⟩, hu⟩
    · exact ⟨hu, .inl h⟩
    · have := skip_le p n
      refine ⟨hu, .inr ⟨skip p n, by omega, ?_⟩⟩
      rw [show n + 1 + skip p n - 1 - skip p n = n by omega]
      exact ⟨ht, rfl⟩

/-- 𝔏 (GP pvm.tex:143-148). -/
theorem basicBlockStart_last (p : Program) (pc : Addr) :
    IsLast (isBlockStart p) pc.toNat (basicBlockStart p pc).toNat := by
  have hp := pc.isLt
  have h := find_last (w := isBlockStart p) (List.pairwise_lt_range (n := min (pc.toNat + 1) p.code.size))
  have hm : ∀ j, isBlockStart p j = true → j ≤ pc.toNat → j ∈ List.range (min (pc.toNat + 1) p.code.size) :=
    fun j hj hl => by have := inU_lt (isBlockStart_iff.mp hj).2; exact List.mem_range.mpr (by omega)
  unfold basicBlockStart
  rw [BitVec.toNat_ofNat]
  split at h
  · rename_i m hf
    have := List.mem_range.mp h.1
    rw [hf, Option.getD_some, Nat.mod_eq_of_lt (by omega)]
    exact .inl ⟨h.2.1, by omega, fun j hj hl => h.2.2 j (hm j hj hl) hj⟩
  · rename_i hf
    rw [hf]
    exact .inr ⟨rfl, fun j hj hl => by rw [h j (hm j hj hl)] at hj; cases hj⟩

end Revive

namespace L64

/-- S: s₀ = b and s_{m+1} = s_m + λ(s_m) while s_m < e, in every macro block [b, e). -/
inductive S (p : Program) : Nat → Prop
  | base {b : Nat} : b % B = 0 → b < p.code.size → S p b
  | step {s : Nat} : S p s → s + lam p s < blockEnd p s → S p (s + lam p s)

theorem lam_pos {p : Program} {s : Nat} (h : s < blockEnd p s) : 1 ≤ lam p s := by
  have := len_pos p s
  unfold lam
  omega

theorem walk_ge {p : Program} {e : Nat} : ∀ {f s x : Nat}, x ∈ walk p e f s → s ≤ x
  | 0, _, _, h => by simp [walk] at h
  | f + 1, s, x, h => by
    unfold walk at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · have := walk_ge h; omega
    · simp at h

theorem mem_chain {p : Program} {b s : Nat} (hb : b % B = 0) (h : s ∈ chain p b) :
    b ≤ s ∧ s - s % B = b ∧ s < blockEnd p s := by
  have h1 := walk_ge h
  have h2 := mem_walk h
  simp only [blockEnd, B] at *
  omega

theorem walk_S {p : Program} {b : Nat} (hb : b % B = 0) : ∀ {f s x : Nat}, b ≤ s → (s < blockEnd p b → S p s) →
    x ∈ walk p (blockEnd p b) f s → S p x
  | 0, _, _, _, _, h => by simp [walk] at h
  | f + 1, s, x, hs, hS, h => by
    unfold walk at h
    split at h
    · rename_i hl
      rcases List.mem_cons.mp h with rfl | h
      · exact hS hl
      · refine walk_S hb (by omega) (fun hn => ?_) h
        refine .step (hS hl) ?_
        simp only [blockEnd, B] at *
        omega
    · simp at h

theorem walk_step {p : Program} {b : Nat} : ∀ {f s x : Nat}, b ≤ s → blockEnd p b ≤ s + f →
    x ∈ walk p (blockEnd p b) f s → x + lam p x < blockEnd p b → x + lam p x ∈ walk p (blockEnd p b) f s
  | 0, _, _, _, _, h, _ => by simp [walk] at h
  | f + 1, s, x, hs, hf, h, hx => by
    unfold walk at h ⊢
    split at h
    · rename_i hl
      have h1 : 1 ≤ lam p s := lam_pos (by simp only [blockEnd, B] at *; omega)
      rw [if_pos hl]
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_cons.mp h with rfl | h
      · cases f with
        | zero => omega
        | succ f => unfold walk; rw [if_pos hx]; exact List.mem_cons_self
      · exact walk_step (by omega) (by omega) h hx
    · simp at h

/-- The fuel `B` of `chain` never cuts S short. -/
theorem inS_iff {p : Program} {i : Nat} : inS p i = true ↔ S p i := by
  unfold inS
  rw [List.contains_iff_mem]
  constructor
  · intro h
    have hb : (i - i % B) % B = 0 := by simp only [B]; omega
    exact walk_S hb (Nat.le_refl _) (fun h => .base hb (by unfold blockEnd at h; omega)) h
  · intro h
    induction h with
    | @base b hb hn =>
      rw [hb, Nat.sub_zero]
      unfold chain
      rw [show B = 1023 + 1 from rfl]
      unfold walk
      rw [if_pos (by simp only [blockEnd, B] at *; omega)]
      exact List.mem_cons_self
    | @step s _ hl ih =>
      have hb : (s - s % B) % B = 0 := by simp only [B]; omega
      have he : blockEnd p (s - s % B) = blockEnd p s := by simp only [blockEnd, B] at *; omega
      have h := walk_step (Nat.le_refl _) (by simp only [blockEnd]; omega) ih (he ▸ hl)
      rwa [show s + lam p s - (s + lam p s) % B = s - s % B by simp only [blockEnd, B] at *; omega]

theorem chain_sorted {p : Program} {b : Nat} : (chain p b).Pairwise (· < ·) := by
  have : ∀ {f s : Nat}, b ≤ s → (walk p (blockEnd p b) f s).Pairwise (· < ·) := fun {f} => by
    induction f with
    | zero => intro s _; simp [walk]
    | succ f ih =>
      intro s hs
      unfold walk
      split
      · rename_i hl
        have h1 : 1 ≤ lam p s := lam_pos (by simp only [blockEnd, B] at *; omega)
        exact List.pairwise_cons.mpr ⟨fun x hx => by have := walk_ge hx; omega, ih (by omega)⟩
      · exact .nil
  exact this (Nat.le_refl b)

/-- ϖ = { b < n : b ≡ 0 (mod B) } ∪ { s + λ(s) < n : s ∈ S ∧ I(s) ∈ T }. -/
theorem isBlockStart_iff {p : Program} {j : Nat} :
    isBlockStart p j = true ↔
      j < p.code.size ∧
        (j % B = 0 ∨ ∃ s, S p s ∧ (instr p s).any Instr.isTerminator = true ∧ j = s + lam p s) := by
  unfold isBlockStart
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨hj, h⟩
    refine ⟨by have := inS_lt hj; unfold blockEnd at this; omega, h.imp_right ?_⟩
    rintro ⟨s, hs, ht, he⟩
    refine ⟨s, inS_iff.mp ?_, ht, he.symm⟩
    unfold inS
    rw [(mem_chain (by simp only [B]; omega) hs).2.1]
    exact List.contains_iff_mem.mpr hs
  · rintro ⟨hn, h⟩
    by_cases h0 : j % B = 0
    · exact ⟨inS_iff.mpr (.base h0 hn), .inl h0⟩
    · obtain ⟨s, hs, ht, he⟩ := h.resolve_left h0
      have h1 := inS_lt (inS_iff.mpr hs)
      have h2 := lam_pos h1
      have h3 : s + lam p s < blockEnd p s := by simp only [lam, blockEnd, B] at *; omega
      refine ⟨inS_iff.mpr (he ▸ .step hs h3), .inr ⟨s, ?_, ht, he.symm⟩⟩
      rw [show j - j % B = s - s % B by simp only [blockEnd, B] at *; omega]
      exact List.contains_iff_mem.mp (inS_iff.mpr hs)

/-- 𝔏 (GP pvm.tex:143-148). -/
theorem basicBlockStart_last (p : Program) (pc : Addr) :
    IsLast (isBlockStart p) pc.toNat (basicBlockStart p pc).toNat := by
  have hp := pc.isLt
  unfold basicBlockStart
  dsimp only
  generalize hi : min pc.toNat (p.code.size - 1) = i
  have hb : (i - i % B) % B = 0 := by simp only [B]; omega
  have hm : ∀ j, isBlockStart p j = true → j ≤ pc.toNat → i - i % B ≤ j →
      j ∈ (chain p (i - i % B)).filter (· ≤ i) := fun j hj hl hg => by
    have hn := (isBlockStart_iff.mp hj).1
    have hs := (Bool.and_eq_true _ _ ▸ hj).1
    unfold inS at hs
    rw [show j - j % B = i - i % B by simp only [B] at *; omega] at hs
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hs, decide_eq_true (by omega)⟩
  have h := find_last (w := isBlockStart p) ((chain_sorted (p := p) (b := i - i % B)).filter (· ≤ i))
  rw [BitVec.toNat_ofNat]
  split at h
  · rename_i m hf
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := List.mem_filter.mp h1
    have h5 := of_decide_eq_true h5
    have h6 := (mem_chain hb h4).1
    rw [hf, Option.getD_some, Nat.mod_eq_of_lt (by omega)]
    refine .inl ⟨h2, by omega, fun j hj hl => ?_⟩
    by_cases hg : i - i % B ≤ j
    · exact h3 j (hm j hj hl hg) hj
    · omega
  · rename_i hf
    rw [hf]
    refine .inr ⟨rfl, fun j hj hl => ?_⟩
    have hn := (isBlockStart_iff.mp hj).1
    have hw : isBlockStart p (i - i % B) = true := isBlockStart_iff.mpr ⟨by omega, .inl hb⟩
    rw [h _ (hm _ hw (by omega) (Nat.le_refl _))] at hw
    cases hw

end L64
end Pvm
