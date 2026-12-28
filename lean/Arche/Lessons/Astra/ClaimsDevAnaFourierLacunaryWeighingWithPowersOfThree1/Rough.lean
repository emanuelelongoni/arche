import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Rough
noncomputable section
open Real

def wave (x : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * x)
def term (k : ℕ) (x : ℝ) : ℂ := ((1/2 : ℝ)^k) • wave (2^k * x)
def f (x : ℝ) : ℂ := ∑' k, term k x

lemma bound (k : ℕ) (x : ℝ) : ‖term k x‖ ≤ (1/2 : ℝ)^k := by
  rw [term, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hw (t : ℝ) : ‖wave t‖ = 1 := by simp [wave, Complex.norm_exp]
  rw [hw,mul_one]

lemma geo : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma cont : Continuous f :=
  continuous_tsum (f := term) (by intro k; unfold term wave; fun_prop) geo bound

lemma split_series (x : ℝ) : f x = wave x + (1/2 : ℝ) • f (2*x) := by
  have h : Summable (fun k => term k x) :=
    Summable.of_norm_bounded geo (fun k => bound k x)
  unfold f
  rw [h.tsum_eq_zero_add, ← tsum_const_smul'']
  congr 1
  · simp [term]
  · apply tsum_congr
    intro k
    simp only [term, pow_succ, smul_smul]
    rw [mul_comm ((1/2 : ℝ)^k), mul_assoc]

lemma rough : ¬DifferentiableAt ℝ f 0 := by
  intro hd
  have dw : HasDerivAt wave (2 * (π : ℂ) * Complex.I) 0 := by
    unfold wave
    simpa using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul
      (2 * (π : ℂ) * Complex.I)).cexp)
  have df := hd.hasDerivAt
  have twice := df.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul 2) (by simp)
  have dh := dw.add (twice.const_smul (1/2 : ℝ))
  have he : (wave + (1/2 : ℝ) • (f ∘ fun x => 2*x)) = f :=
    funext (fun x => (split_series x).symm)
  rw [he] at dh
  simp only [smul_smul, mul_one, one_div,
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul] at dh
  have bad := dh.unique df
  exact (by simp [Real.pi_ne_zero,Complex.I_ne_zero] :
    (2 * (π : ℂ) * Complex.I) ≠ 0) (add_right_cancel (bad.trans (zero_add _).symm))

theorem certificate : Continuous f ∧ ¬ContDiff ℝ 1 f :=
  ⟨cont, fun h => rough (h.differentiable one_ne_zero 0)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Rough
