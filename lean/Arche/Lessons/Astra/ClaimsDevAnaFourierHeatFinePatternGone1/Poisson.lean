import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Poisson

open ComplexConjugate Real
noncomputable section

abbrev A := AddCircle (1 : ℝ)
def q (r : ℝ) (x : A) := (r : ℂ) * AddCircle.fourier 1 x
def P (r : ℝ) (x : A) := (1-r^2) / ‖1 - q r x‖^2

variable {r : ℝ}

private lemma size (hr : 0 ≤ r) (x : A) : ‖q r x‖ = r := by
  simp [q, AddCircle.fourier_apply, abs_of_nonneg hr]

private lemma geom (z : ℂ) (hz : ‖z‖ < 1) :
    (1-z)⁻¹ + (1-conj z)⁻¹ - 1 = (((1-‖z‖^2) / ‖1-z‖^2 : ℝ) : ℂ) := by
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (by intro he; rw [← he,norm_one] at hz; exact lt_irrefl _ hz)
  have h' : 1-conj z ≠ 0 := by simpa using (map_ne_zero (starRingEnd ℂ)).mpr h
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm,
    Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj, map_sub, map_one]
  field_simp
  ring

private lemma series (hr : 0 ≤ r) (hr' : r < 1) (x : A) :
    HasSum (fun n : ℤ => AddCircle.fourier n x • (r : ℂ)^n.natAbs) (P r x : ℂ) := by
  have hz : ‖q r x‖ < 1 := (size hr x).trans_lt hr'
  have power (n : ℕ) : AddCircle.fourier n x = AddCircle.fourier 1 x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]
  have eq := geom _ hz
  rw [size hr x] at eq
  change HasSum _ (((1-r^2) / ‖1-q r x‖^2 : ℝ) : ℂ)
  rw [← eq]
  have h := HasSum.of_nat_of_neg
    (f := fun n : ℤ => AddCircle.fourier n x • (r : ℂ)^n.natAbs)
    (g := (1-q r x)⁻¹) (g' := (1-conj (q r x))⁻¹)
  simp only [AddCircle.fourier_zero, Int.natAbs_zero, pow_zero, one_smul] at h
  apply h
  · simpa [q,mul_pow,power,mul_comm] using hasSum_geometric_of_norm_lt_one hz
  · have hc : ‖conj (q r x)‖ < 1 := by simpa
    simp only [AddCircle.fourier_neg,power,Int.natAbs_neg,Int.natAbs_natCast,smul_eq_mul]
    simpa [q,mul_pow,mul_comm] using
      hasSum_geometric_of_norm_lt_one hc

private lemma bounds (hr : 0 ≤ r) (hr' : r < 1) (x : A) :
    0 < P r x ∧ (1-r)/(1+r) ≤ P r x ∧ P r x ≤ (1+r)/(1-r) := by
  have lo : 1-r ≤ ‖1-q r x‖ := by
    simpa [size hr x] using norm_sub_norm_le (1 : ℂ) (q r x)
  have hi : ‖1-q r x‖ ≤ 1+r := by
    simpa [size hr x] using norm_sub_le (1 : ℂ) (q r x)
  have hm := sub_pos.mpr hr'
  have hp : 0 < 1+r := by positivity
  have hd := hm.trans_le lo
  unfold P
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ hp (by positivity),mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hi 2) hm.le
  · rw [div_le_div_iff₀ (by positivity) hm,mul_comm (1-r) (1+r),mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le lo 2) hp.le

theorem certificate (hr : 0 ≤ r) (hr' : r < 1) :
    let K : ℝ → ℝ := fun t : ℝ => (1-r^2) / ‖1 - (r:ℂ) * Complex.exp (2*π*Complex.I*t)‖^2
    (∀ t : ℝ, HasSum (fun n : ℤ => (r:ℂ)^n.natAbs * Complex.exp (2*π*Complex.I*n*t))
      (K t : ℂ) ∧ 0 < K t ∧ (1-r)/(1+r) ≤ K t ∧ K t ≤ (1+r)/(1-r)) ∧
    (∀ a : ℝ, (∫ t in a..a+1, K t) = 1) := by
  intro K
  have eq (t : ℝ) : K t = P r (t : A) := by
    simp only [K,P,q,AddCircle.fourier_coe_apply, Int.cast_one, mul_one, Complex.ofReal_one, div_one]
  constructor
  · intro t
    rw [eq t]
    refine ⟨?_,bounds hr hr' _⟩
    simpa only [smul_eq_mul,AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,mul_comm] using
      series hr hr' (t : A)
  · intro a
    have h := congrFun (AddCircle.fourierCoeff_eq_of_hasSum (series hr hr')) 0
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ a] at h
    simp only [one_div, inv_one, one_smul, neg_zero, AddCircle.fourier_zero,
      Int.natAbs_zero, pow_zero, intervalIntegral.integral_ofReal] at h
    simp_rw [eq]
    exact_mod_cast h

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Poisson
