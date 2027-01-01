import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Powers

variable {G : Type} [CommGroup G] {T : Set G} {x y : G} {i j k l : ℤ}

private lemma positive {d : ℤ} (hd : d ≠ 0) (hm : x^d ∈ Subgroup.closure T) :
    ∃ n : ℕ, 1 ≤ n ∧ x^n ∈ Subgroup.closure T := by
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  rw [← zpow_natCast, Int.natCast_natAbs]
  rcases le_total 0 d with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h, zpow_neg]
    exact (Subgroup.closure T).inv_mem hm

lemma independent (hi : x^i * y^j ∈ T) (hk : x^k * y^l ∈ T)
    (h : i*l - j*k ≠ 0) (a b : ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ (x^a * y^b)^n ∈ Subgroup.closure T := by
  apply positive h
  have e : (x^a * y^b)^(i*l - j*k) =
      (x^i * y^j)^(l*a - k*b) * (x^k * y^l)^(i*b - j*a) := by
    simp only [mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm (x ^ (i * _)), ← zpow_add, ← zpow_add]
    congr 2 <;> ring
  rw [e]
  exact (Subgroup.closure T).mul_mem
    ((Subgroup.closure T).zpow_mem (Subgroup.subset_closure hi) _)
    ((Subgroup.closure T).zpow_mem (Subgroup.subset_closure hk) _)

lemma parallel (hi : x^i * y^j ∈ T) (h : i ≠ 0 ∨ j ≠ 0)
    (a b : ℤ) (hab : i*b - j*a = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (x^a * y^b)^n ∈ Subgroup.closure T := by
  have he := sub_eq_zero.mp hab
  rcases h with h | h
  · apply positive h
    convert (Subgroup.closure T).zpow_mem (Subgroup.subset_closure hi) a using 1
    simp only [mul_zpow, ← zpow_mul, mul_comm a i, mul_comm b i, he]
  · apply positive h
    convert (Subgroup.closure T).zpow_mem (Subgroup.subset_closure hi) b using 1
    simp only [mul_zpow, ← zpow_mul, mul_comm a j, mul_comm b j, he]

end Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Powers
