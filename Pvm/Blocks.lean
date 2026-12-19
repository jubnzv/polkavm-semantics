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

theorem findSome_last {g : Nat → Option Nat} : ∀ {n : Nat},
    match (List.range n).reverse.findSome? g with
    | some m => ∃ k, k < n ∧ g k = some m ∧ ∀ q, k < q → q < n → g q = none
    | none => ∀ q, q < n → g q = none
  | 0 => by simp
  | n + 1 => by
    have ih := findSome_last (g := g) (n := n)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
    cases hn : g n with
    | some m => exact ⟨n, Nat.lt_succ_self n, hn, fun q h1 h2 => by omega⟩
    | none =>
      dsimp only
      cases hl : (List.range n).reverse.findSome? g with
      | some m =>
        rw [hl] at ih
        obtain ⟨k, hk, hg, h⟩ := ih
        refine ⟨k, by omega, hg, fun q h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact h q h1 h2
        · exact hn
      | none =>
        rw [hl] at ih
        intro q h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact ih q h2
        · exact hn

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

theorem fits_end {p : Program} {s : Nat} (h : fits p s = true) : s + len p s ≤ blockEnd p s := by
  unfold fits at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

/-- ϖ = ({ b < n : b ≡ 0 (mod B) } ∪ { s + L(s) : s ∈ V ∧ r(s) ∈ T }) ∩ V. -/
theorem isBlockStart_iff {p : Program} {j : Nat} :
    isBlockStart p j = true ↔
      ((j < p.code.size ∧ j % B = 0) ∨ ∃ s, inV p s = true ∧ inT p s = true ∧ j = s + len p s) ∧
        inV p j = true := by
  unfold isBlockStart
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨hj, h | ⟨s, hs, ⟨hf, ht⟩, he⟩⟩
    · have := inS_lt (Bool.and_eq_true _ _ ▸ hj).1
      exact ⟨.inl ⟨by unfold blockEnd at this; omega, h⟩, hj⟩
    · refine ⟨.inr ⟨s, ?_, ht, he.symm⟩, hj⟩
      unfold inV inS
      rw [(mem_chain (by simp only [B]; omega) hs).2.1, List.contains_iff_mem.mpr hs, hf]; rfl
  · rintro ⟨⟨-, h⟩ | ⟨s, hs, ht, he⟩, hj⟩
    · exact ⟨hj, .inl h⟩
    · refine ⟨hj, ?_⟩
      by_cases h0 : j % B = 0
      · exact .inl h0
      · unfold inV at hs
        simp only [Bool.and_eq_true] at hs
        have h1 := fits_end hs.2
        have h2 := len_pos p s
        refine .inr ⟨s, ?_, ⟨hs.2, ht⟩, he.symm⟩
        rw [show j - j % B = s - s % B by simp only [blockEnd, B] at *; omega]
        exact List.contains_iff_mem.mp hs.1

/-- 𝔏 (GP pvm.tex:143-148). -/
theorem basicBlockStart_last (p : Program) (pc : Addr) :
    IsLast (isBlockStart p) pc.toNat (basicBlockStart p pc).toNat := by
  have hp := pc.isLt
  have hB : ∀ k, k * B % B = 0 := fun k => Nat.mul_mod_left k B
  have hf : ∀ k, match ((chain p (k * B)).filter (· ≤ pc.toNat)).reverse.find? (isBlockStart p) with
      | some m => (m ∈ chain p (k * B) ∧ m ≤ pc.toNat) ∧ isBlockStart p m = true ∧
          ∀ j ∈ chain p (k * B), j ≤ pc.toNat → isBlockStart p j = true → j ≤ m
      | none => ∀ j ∈ chain p (k * B), j ≤ pc.toNat → isBlockStart p j = false := fun k => by
    have h := find_last (w := isBlockStart p) ((chain_sorted (p := p) (b := k * B)).filter (· ≤ pc.toNat))
    split at h <;> simpa [List.mem_filter] using h
  have hm : ∀ j, isBlockStart p j = true → j ≤ pc.toNat →
      j / B < (min (pc.toNat + 1) p.code.size + B - 1) / B ∧ j ∈ chain p (j / B * B) := fun j hj hl => by
    have hs := (Bool.and_eq_true _ _ ▸ (isBlockStart_iff.mp hj).2).1
    have h1 := inS_lt hs
    unfold inS at hs
    rw [show j - j % B = j / B * B by simp only [B]; omega] at hs
    exact ⟨by simp only [blockEnd, B] at *; omega, List.contains_iff_mem.mp hs⟩
  have h := findSome_last (n := (min (pc.toNat + 1) p.code.size + B - 1) / B)
    (g := fun k => ((chain p (k * B)).filter (· ≤ pc.toNat)).reverse.find? (isBlockStart p))
  unfold basicBlockStart
  dsimp only
  rw [BitVec.toNat_ofNat]
  split at h
  · rename_i m hs
    obtain ⟨k, hk, hg, hn⟩ := h
    have h1 := hf k
    rw [hg] at h1
    rw [hs, Option.getD_some, Nat.mod_eq_of_lt (by omega)]
    refine .inl ⟨h1.2.1, h1.1.2, fun j hj hl => ?_⟩
    obtain ⟨h2, h3⟩ := hm j hj hl
    rcases Nat.lt_trichotomy (j / B) k with h4 | h4 | h4
    · have := (mem_chain (hB k) h1.1.1).1
      simp only [B] at *
      omega
    · exact h1.2.2 j (h4 ▸ h3) hl hj
    · have h5 := hf (j / B)
      rw [hn _ h4 h2] at h5
      rw [h5 j h3 hl] at hj; cases hj
  · rename_i hs
    rw [hs]
    refine .inr ⟨rfl, fun j hj hl => ?_⟩
    obtain ⟨h2, h3⟩ := hm j hj hl
    have h5 := hf (j / B)
    rw [h _ h2] at h5
    rw [h5 j h3 hl] at hj; cases hj

end L64
end Pvm
