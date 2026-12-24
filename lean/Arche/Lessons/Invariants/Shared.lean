import Mathlib
namespace Arche.Lessons.Invariants.Shared
noncomputable section
open MvPolynomial Finset

variable {σ : Type*}
local notation "P" => MvPolynomial σ ℂ

/-- The part of degree `n` of a product with a homogeneous factor. -/
lemma component_mul {q : P} {i : ℕ} (hq : q.IsHomogeneous i) (n : ℕ) (p : P) :
    homogeneousComponent n (p * q) =
      if i ≤ n then homogeneousComponent (n - i) p * q else 0 := by
  rw [← sum_homogeneousComponent p, sum_mul, map_sum, map_sum]
  have h (j : ℕ) := homogeneousComponent_isHomogeneous (R := ℂ) j p
  simp_rw [homogeneousComponent_of_mem ((h _).mul hq), homogeneousComponent_of_mem (h _)]
  split
  · rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : j = n - i
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  · exact sum_eq_zero fun j _ => ite_eq_right (by omega)

end
end Arche.Lessons.Invariants.Shared
