import Arche.Lessons.Astra.TreatisesNew.Limits

namespace Arche.Lessons.Astra.ClaimsExchange1.Roofs
open Arche.Lessons.Astra.TreatisesNew.Limits
noncomputable section

def s (x : ℝ) := |x - round x|
def T (x : ℝ) := ∑' k : ℕ, s (2^k * x) / 2^k

/-- The dyadic midpoint excess in takagiCurve is the difference of
the two half-chord slopes times half the width. -/
theorem certificate :
    (∀ x : ℝ, ∀ j : ℤ, s x ≤ |x - j|) ∧
    (∀ x : ℝ, HasSum (fun k : ℕ => s (2^k * x) / 2^k) (T x)) ∧
    Continuous T ∧ ∀ x : ℝ, ¬ DifferentiableAt ℝ T x := by
  refine ⟨round_le, ?_, takagiCurve⟩
  intro x
  have geo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  suffices h : Summable (fun k : ℕ => s (2^k * x) / 2^k) from h.hasSum
  apply Summable.of_norm_bounded geo
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ)^k),
    div_pow,one_pow,s,abs_abs]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) (by positivity)

end
end Arche.Lessons.Astra.ClaimsExchange1.Roofs
