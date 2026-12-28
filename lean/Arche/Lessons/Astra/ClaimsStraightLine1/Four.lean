import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Four

open Matrix Finset

def Signs {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ j k, j ≠ k → ∑ i, H i j * H i k = 0

/-- After normalizing the first sign, the three pairwise products
isolate the rows where the other two signs are both positive. -/
lemma count {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hh : Signs H) (hn : 3 ≤ n) :
    4 ∣ n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let same (i : Fin n) := H i a = H i b ∧ H i a = H i c
  have point (x y z : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
      (hz : z = 1 ∨ z = -1) :
      1 + x*y + x*z + y*z = if x = y ∧ x = z then 4 else 0 := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num
  have t : ∑ i, (1 + H i a * H i b + H i a * H i c + H i b * H i c) =
      ∑ i, (if same i then (4:ℝ) else 0) := by
    exact sum_congr rfl fun i _ => point _ _ _ (hh.1 i a) (hh.1 i b) (hh.1 i c)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hh.2 a b (by simp [a,b]),
    hh.2 a c (by simp [a,c]), hh.2 b c (by simp [b,c]), ← sum_filter] at t
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,add_zero] at t
  refine ⟨(univ.filter same).card, ?_⟩
  rw [mul_comm]
  exact_mod_cast t

lemma twice {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (hh : Signs H) :
    Signs (fromBlocks H H H (-H)) := by
  constructor
  · intro i j
    cases i with
    | inl i => cases j <;> apply hh.1
    | inr i =>
      cases j with
      | inl j => exact hh.1 i j
      | inr j =>
        simp only [fromBlocks_apply₂₂]
        rcases hh.1 i j with h|h <;> simp [h]
  · intro j k ne
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        have e := hh.2 j k (fun h => ne (congrArg Sum.inl h))
        simp [Fintype.sum_sum_type, e]
      | inr k => simp [Fintype.sum_sum_type, sum_neg_distrib]
    | inr j =>
      cases k with
      | inl k => simp [Fintype.sum_sum_type, sum_neg_distrib]
      | inr k =>
        have e := hh.2 j k (fun h => ne (congrArg Sum.inr h))
        simp [Fintype.sum_sum_type, e]

theorem certificate (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (hh : Signs H) :
    (3 ≤ n → 4 ∣ n) ∧
    (1 ≤ n → Fintype.card (Fin n ⊕ Fin n) = 2*n ∧ Signs (fromBlocks H H H (-H))) := by
  exact ⟨count H hh, fun _ => ⟨by simp [two_mul], twice H hh⟩⟩

end Arche.Lessons.Astra.ClaimsStraightLine1.Four
