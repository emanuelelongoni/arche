import Mathlib

open Finset
namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Rivals

variable {X : Type*}

private lemma best (p q : X → ℝ) (A B : Finset X) (k : ℝ) (hk : 0 ≤ k)
    (test : ∀ x, x ∈ A ↔ k * p x ≤ q x)
    (cost : ∑ x ∈ B, p x ≤ ∑ x ∈ A, p x) :
    ∑ x ∈ B, q x ≤ ∑ x ∈ A, q x := by
  classical
  have cmp : ∑ x ∈ B, (q x - k * p x) ≤ ∑ x ∈ A, (q x - k * p x) := by
    apply le_trans (b := ∑ x ∈ B ∩ A, (q x - k * p x))
    · apply sum_le_sum_of_subset_of_nonpos inter_subset_left
      intro x hx hn
      exact sub_nonpos.mpr (le_of_not_ge (fun h => hn (mem_inter.mpr ⟨hx,(test x).mpr h⟩)))
    · apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro x hx _
      exact sub_nonneg.mpr ((test x).mp hx)
  simp only [sum_sub_distrib, ← mul_sum] at cmp
  linarith [mul_le_mul_of_nonneg_left cost hk]

/-- The order on the likelihood ratios suffices. No tie condition is needed. -/
theorem rivals [Fintype X] (p₀ p₁ p₂ : X → ℝ)
    (hp : ∀ x, 0 < p₀ x) (hq : ∀ x, 0 < p₂ x)
    (mass : ∑ x, p₁ x = 1) (k : ℝ) (hk : 0 < k)
    (A : Finset X) (test : ∀ x, x ∈ A ↔ k * p₀ x ≤ p₁ x)
    (order : ∀ x y, p₁ x / p₀ x < p₁ y / p₀ y → p₂ x / p₀ x < p₂ y / p₀ y)
    (pos : ∀ x, 0 < p₁ x) :
    (∀ B : Finset X, ∑ x ∈ B, p₀ x ≤ ∑ x ∈ A, p₀ x →
      (∑ x ∈ B, p₁ x ≤ ∑ x ∈ A, p₁ x) ∧ (∑ x ∈ B, p₂ x ≤ ∑ x ∈ A, p₂ x)) ∧
    ∑ x ∈ A, p₀ x ≤ 1/k := by
  constructor
  · intro B cost
    refine ⟨best p₀ p₁ A B k hk.le test cost, ?_⟩
    by_cases h : A.Nonempty
    · obtain ⟨y,hy,least⟩ := exists_min_image A (fun x => p₂ x / p₀ x) h
      apply best p₀ p₂ A B (p₂ y / p₀ y) (div_pos (hq y) (hp y)).le _ cost
      intro x
      rw [← le_div_iff₀ (hp x)]
      refine ⟨least x, ?_⟩
      intro hxy
      by_contra hn
      have u := lt_of_not_ge (mt (test x).mpr hn)
      exact hxy.not_gt (order x y (((div_lt_iff₀ (hp x)).mpr u).trans_le
        ((le_div_iff₀ (hp y)).mpr ((test y).mp hy))))
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at cost ⊢
      have b : ¬B.Nonempty := fun hb => (sum_pos (fun x _ => hp x) hb).not_ge cost
      rw [not_nonempty_iff_eq_empty.mp b, sum_empty]
  · rw [le_div_iff₀ hk, mul_comm, mul_sum]
    calc
      _ ≤ ∑ x ∈ A, p₁ x := sum_le_sum (fun x hx => (test x).mp hx)
      _ ≤ ∑ x, p₁ x := sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun x _ _ => (pos x).le)
      _ = 1 := mass


/-- Without positivity of k the size assertion fails even when all laws coincide.
The identity is strictly increasing on ratios. -/
theorem negative_cutoff :
    ∃ (p : Unit → ℝ) (k : ℝ) (A : Finset Unit),
      (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧
      (∀ x, x ∈ A ↔ k * p x ≤ p x) ∧
      (∑ x ∈ A, p x) > 1/k := by
  refine ⟨fun _ => 1, -1, univ, ?_⟩
  norm_num

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Rivals
