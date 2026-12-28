import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Likelihood
noncomputable section

open Real

def normal (m x : ℝ) := (√(2*π))⁻¹ * exp (-(x-m)^2 / 2)

theorem bells (x a b : ℝ) :
    log (normal b x / normal a x) = (b-a)*x + (a^2-b^2)/2 := by
  unfold normal
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_exp]
  ring

theorem burning (k s : ℝ) (hk : 1 ≤ k) (hs : 0 < s) :
    0 < s/k ∧ ∀ m : ℝ, 0 < m → m ≠ s/k →
      m^(-k) * exp (-s/m) < (s/k)^(-k) * exp (-s/(s/k)) := by
  have hp : 0 < k := by linarith
  have ht := div_pos hs hp
  refine ⟨ht, ?_⟩
  intro m hm ne
  have lt := log_lt_sub_one_of_pos (div_pos ht hm) (by
    rw [Ne, div_eq_one_iff_eq hm.ne']
    exact Ne.symm ne)
  rw [log_div ht.ne' hm.ne'] at lt
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hm, log_rpow ht, log_exp, log_exp]
  have e : k * (s / k / m) = s/m := by field_simp
  have d : -s / (s/k) = -k := by field_simp
  rw [d, neg_div]
  linarith only [mul_lt_mul_of_pos_left lt hp, e]

end
end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Likelihood
