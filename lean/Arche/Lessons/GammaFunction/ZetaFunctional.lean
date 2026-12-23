import Mathlib
namespace Arche.Lessons.GammaFunction.ZetaFunctional
open MeasureTheory Real Set Filter
noncomputable section

def term (t : ℝ) (n : ℕ) := exp (-(π*((n:ℝ)+1)^2)*t)
def omegaSum (t : ℝ) := ∑' n, term t n
def zeta (s : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)^(-s)
def factor (s : ℝ) := π ^ (-s/2) * Gamma (s/2)
def kernel (s t : ℝ) := t^(s/2-1) * omegaSum t
def folded (s : ℝ) := 1/(s*(s-1)) +
  ∫ t in Ioi (1:ℝ), (t^(s/2-1)+t^((1-s)/2-1))*omegaSum t

variable {s t : ℝ}

lemma scaled (hs : 1 < s) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^(s/2-1) * term t n) = factor s * ((n:ℝ)+1)^(-s) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s/2-1)
    (b := π*((n:ℝ)+1)^2) one_pos (by linarith) (by positivity)
  simp only [rpow_one, sub_add_cancel, div_one, mul_one] at h
  unfold term factor
  rw [h, Real.mul_rpow pi_pos.le (sq_nonneg _),
    ← rpow_natCast_mul (by positivity)]
  push_cast
  rw [show (2:ℝ)*-(s/2) = -s by ring, neg_div]
  ring

lemma series (hs : 1 < s) : Summable (fun n : ℕ => ((n:ℝ)+1)^(-s)) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s < -1))

lemma mellin (hs : 1 < s) :
    factor s * zeta s = ∫ t in Ioi (0:ℝ), kernel s t := by
  let f (n : ℕ) (t : ℝ) := t^(s/2-1) * term t n
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 0) := by
    simpa [f, term] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := s/2-1) (p := 1) (b := π*((n:ℝ)+1)^2) (by linarith) one_pos (by positivity)
  have summ : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖f n t‖) := by
    refine ((series hs).mul_left (factor s)).congr fun n => ?_
    rw [← scaled hs]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have : 0 < t := ht
    exact (Real.norm_of_nonneg (show 0 ≤ f n t by unfold f term; positivity)).symm
  have h := integral_tsum_of_summable_integral_norm hi summ
  simp only [f, scaled hs, tsum_mul_left] at h
  exact h

lemma allInt (hs : 1 < s) : IntegrableOn (kernel s) (Ioi 0) := by
  by_contra h
  have hz : 0 < zeta s := (series hs).tsum_pos (fun _ => by positivity) 0 (by positivity)
  have hp : 0 < factor s := mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))
  exact (mul_pos hp hz).ne' ((mellin hs).trans (integral_undef h))

lemma geometric (ht : 0 < t) (n : ℕ) : term t n ≤ exp (-π*t)^(n+1) := by
  rw [term, ← Real.exp_natCast_mul, exp_le_exp]
  push_cast
  have hn : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right hn (mul_pos pi_pos ht).le]

lemma sumTerm (ht : 0 < t) : Summable (term t) := by
  have h := summable_geometric_of_lt_one (exp_pos (-π*t)).le
    (exp_lt_one_iff.mpr (by exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) ht))
  exact Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (geometric ht)
    ((summable_nat_add_iff 1).mpr h)

lemma bound (ht : 1 ≤ t) : omegaSum t ≤ 2 * exp (-π*t) := by
  have hp : 0 < t := by linarith
  let r := exp (-π*t)
  have hr : r ≤ 1/2 := by
    rw [show r = (exp (π*t))⁻¹ by rw [← exp_neg, ← neg_mul]]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    nlinarith [Real.add_one_le_exp (π*t), pi_gt_d2]
  have h0 : 0 < r := exp_pos _
  have h1 : r < 1 := by linarith
  refine ((sumTerm hp).tsum_le_tsum (geometric hp)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0.le h1))).trans ?_
  change ∑' n : ℕ, r^(n+1) ≤ 2*r
  simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one h0.le h1]
  apply mul_le_mul_of_nonneg_right _ h0.le
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

lemma tail (s : ℝ) : IntegrableOn (kernel s) (Ioi 1) := by
  have h : IntegrableOn (fun t : ℝ => t^|s/2-1| * exp (-π*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := |s/2-1|) (p := 1) (b := π) (by linarith [abs_nonneg (s/2-1)]) one_pos pi_pos
  refine Integrable.mono' ((h.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2)
    (by unfold kernel omegaSum term; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 ≤ t := le_of_lt ht
  have hp : 0 < t := by linarith
  rw [kernel, Real.norm_of_nonneg (by unfold omegaSum term; positivity)]
  calc
    _ ≤ t^|s/2-1| * (2 * exp (-π*t)) :=
      mul_le_mul (rpow_le_rpow_of_exponent_le ht' (le_abs_self _)) (bound ht')
        (tsum_nonneg fun _ => (exp_pos _).le) (by positivity)
    _ = _ := by ring

def theta (t : ℝ) := ∑' n : ℤ, exp (-π*t*(n:ℝ)^2)

lemma splitTheta (ht : 0 < t) : theta t = 1 + 2 * omegaSum t := by
  let f := fun n : ℤ => exp (-π*t*(n:ℝ)^2)
  have tailEq (n : ℕ) : f (↑(n+1 : ℕ)) = term t n := by
    unfold f term
    push_cast
    ring_nf
  have hn : Summable (fun n : ℕ => f n) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [tailEq]
    exact sumTerm ht
  have neg (n : ℕ) : f (-↑n) = f n := by simp [f]
  have hi : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hn, by simp_rw [neg]; exact hn⟩
  have h := hi.hasSum.nat_add_neg.tsum_eq
  simp only [neg, Nat.cast_zero, hn.tsum_add hn, hn.tsum_eq_zero_add, tailEq,
    show f 0 = 1 by simp [f]] at h
  change ∑' n, f n = _
  unfold omegaSum
  linarith

lemma invert (ht : 0 < t) :
    omegaSum t⁻¹ = √t * omegaSum t + (√t-1)/2 := by
  have h : theta t = 1/√t * theta t⁻¹ := by
    simpa only [theta, sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
      using Real.tsum_exp_neg_mul_int_sq ht
  rw [splitTheta ht, splitTheta (inv_pos.mpr ht)] at h
  field_simp at h
  rw [one_div] at h
  linarith

def correction (s t : ℝ) := t^(-(s+1)/2) - t^(-s/2-1)

lemma changeVar (s : ℝ) :
    (∫ t in Ioo (0:ℝ) 1, kernel s t) =
    ∫ t in Ioi (1:ℝ), kernel (1-s) t + (1/2)*correction s t := by
  have im : (fun t : ℝ => t⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv, inv_Ioi₀ zero_lt_one, inv_one]
  rw [← im, integral_image_eq_integral_abs_deriv_smul (f' := fun t => -(t^2)⁻¹)
    measurableSet_Ioi (fun t ht => (hasDerivAt_inv (show t ≠ 0 from
      (zero_lt_one.trans ht).ne')).hasDerivWithinAt) inv_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := zero_lt_one.trans ht
  have p : (t^2)⁻¹ * (t⁻¹)^(s/2-1) = t^(-s/2-1) := by
    rw [Real.inv_rpow hp.le, ← mul_inv, ← Real.rpow_two, ← Real.rpow_add hp,
      ← Real.rpow_neg hp.le]
    congr 1; ring
  have q : t^(-s/2-1) * √t = t^(-(s+1)/2) := by
    rw [sqrt_eq_rpow, ← Real.rpow_add hp]; congr 1; ring
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), kernel, kernel, invert hp,
    ← mul_assoc, p, correction, show (1-s)/2-1 = -(s+1)/2 by ring, ← q]
  ring

lemma corrInt (hs : 1 < s) : IntegrableOn (correction s) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -(s+1)/2 < -1) one_pos).sub
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s/2-1 < -1) one_pos)

lemma corrValue (hs : 1 < s) :
    (1/2) * (∫ t in Ioi (1:ℝ), correction s t) = 1/(s*(s-1)) := by
  have h1 : -(s+1)/2 < -1 := by linarith
  have h2 : -s/2-1 < -1 := by linarith
  unfold correction
  rw [integral_sub (integrableOn_Ioi_rpow_of_lt h1 one_pos)
    (integrableOn_Ioi_rpow_of_lt h2 one_pos), integral_Ioi_rpow_of_lt h1 one_pos,
    integral_Ioi_rpow_of_lt h2 one_pos, one_rpow, one_rpow]
  have : 0 < s-1 := by linarith
  have a : -(s+1)/2+1 ≠ 0 := by linarith
  have b : -s/2-1+1 ≠ 0 := by linarith
  rw [show -(s+1)/2+1 = -(s-1)/2 by ring, show -s/2-1+1 = -s/2 by ring]
  field_simp
  ring

/-- ana.gamma.zeta-functional.proof. Mellin integral folded at one. -/
theorem identity (hs : 1 < s) : factor s * zeta s = folded s := by
  rw [mellin hs, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((allInt hs).mono_set Ioc_subset_Ioi_self) (tail s),
    integral_Ioc_eq_integral_Ioo, changeVar,
    integral_add (tail (1-s)) ((corrInt hs).const_mul _),
    integral_const_mul, corrValue hs]
  unfold folded
  simp_rw [add_mul]
  erw [integral_add (tail s) (tail (1-s))]
  unfold kernel
  ring

/-- ana.gamma.zeta-functional.proof. Convergence and reflection away from the poles. -/
theorem symmetry (s : ℝ) :
    IntegrableOn (fun t : ℝ => (t^(s/2-1)+t^((1-s)/2-1))*omegaSum t) (Ioi 1) ∧
    folded (1-s) = folded s := by
  constructor
  · simp_rw [add_mul]
    exact (tail s).add (tail (1-s))
  · unfold folded
    rw [show (1-s)*(1-s-1) = s*(s-1) by ring, sub_sub_cancel]
    simp_rw [add_comm (_ ^ ((1-s)/2-1))]

/-- ana.gamma.zeta-functional.proof. Both the identity and the domain and
symmetry of the expression on its right. -/
theorem functional :
    (∀ s : ℝ, 1 < s → factor s * zeta s = folded s) ∧
    ∀ s : ℝ, s ≠ 0 → s ≠ 1 → s*(s-1) ≠ 0 ∧
      IntegrableOn (fun t : ℝ => (t^(s/2-1)+t^((1-s)/2-1))*omegaSum t) (Ioi 1) ∧
      folded (1-s) = folded s :=
  ⟨fun _ => identity, fun s h0 h1 => ⟨mul_ne_zero h0 (sub_ne_zero.mpr h1), symmetry s⟩⟩
end
end Arche.Lessons.GammaFunction.ZetaFunctional
