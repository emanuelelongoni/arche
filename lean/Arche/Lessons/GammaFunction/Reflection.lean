import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Reflection

lemma betaChange {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Gamma x * Gamma (1-x) = ∫ s in Ioi (0:ℝ), s^(x-1)/(1+s) := by
  let g := fun t : ℝ => t^(x-1)*(1-t)^(-x)
  have beta : Gamma x * Gamma (1-x) = ∫ t in Ioo (0:ℝ) 1, g t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← integral_complex_ofReal]
    have b := Complex.betaIntegral_eq_Gamma_mul_div (x:ℂ) ↑(1-x)
      (by simpa using hx) (by simpa using sub_pos.mpr h1)
    rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, Complex.Gamma_one,
      div_one, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] at b
    rw [← b]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    unfold g
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    ring_nf
  let f := fun s : ℝ => s/(1+s)
  have im : f '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change 0 < s at hs
      exact ⟨by unfold f; positivity, (div_lt_one (by positivity : 0 < 1+s)).2 (by linarith)⟩
    · intro ht
      have h := sub_pos.mpr ht.2
      refine ⟨t/(1-t), div_pos ht.1 h, ?_⟩
      unfold f
      have k := ht.1
      field_simp
      ring
  have inj : InjOn f (Ioi 0) := by
    intro a ha b hb e
    change 0 < a at ha
    change 0 < b at hb
    unfold f at e
    field_simp at e
    linarith
  have der : ∀ s ∈ Ioi 0, HasDerivWithinAt f (1/(1+s)^2) (Ioi 0) s := by
    intro s hs
    change 0 < s at hs
    convert ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1)
      (by positivity)).hasDerivWithinAt using 1
    ring
  rw [beta, ← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  change 0 < s at hs
  have k : 0 < 1+s := by positivity
  unfold g f
  rw [smul_eq_mul, abs_of_pos (by positivity),
    show 1-s/(1+s) = 1/(1+s) by field_simp; ring,
    div_rpow hs.le k.le, div_rpow zero_le_one k.le, one_rpow,
    rpow_sub_one k.ne', rpow_neg k.le]
  field_simp

open Complex in
lemma productLimit (z : ℂ) (hs : Complex.sin (π*z) ≠ 0) :
    Complex.Gamma z * Complex.Gamma (1-z) = π / Complex.sin (π*z) := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  apply tendsto_nhds_unique ((GammaSeq_tendsto_Gamma z).mul (GammaSeq_tendsto_Gamma (1-z)))
  rw [← one_mul (↑π / _ : ℂ)]
  refine Tendsto.congr' ((eventually_ne_atTop 0).mp
    (Eventually.of_forall fun n hn => (GammaSeq_mul z hn).symm)) (Tendsto.mul ?_ ?_)
  · convert tendsto_natCast_div_add_atTop (1-z) using 1
    ext n
    rw [add_sub_assoc]
  · rw [show (π:ℂ) / Complex.sin (π*z) = 1 / (Complex.sin (π*z) / π) by simp]
    apply tendsto_const_nhds.div _ (div_ne_zero hs hp)
    rw [← tendsto_mul_iff_of_ne_zero tendsto_const_nhds hp, div_mul_cancel₀ _ hp]
    convert Complex.tendsto_euler_sin_prod z using 1
    ext n
    rw [mul_comm, ← mul_assoc]

/-- ana.gamma.reflection.proof-by-products -/
theorem products {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Gamma x * Gamma (1-x) = (∫ s in Ioi (0:ℝ), s^(x-1)/(1+s)) ∧
    (∫ s in Ioi (0:ℝ), s^(x-1)/(1+s)) = π / sin (π*x) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx)
    (mul_lt_of_lt_one_right pi_pos h1)
  have p : Gamma x * Gamma (1-x) = π / sin (π*x) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.ofReal_mul]
    apply productLimit
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hs.ne'
  exact ⟨betaChange hx h1, (betaChange hx h1).symm.trans p⟩

noncomputable def K (x s : ℝ) := s^(x-1)/(1+s)
noncomputable def A (x : ℝ) := ∫ s in Ioo (0:ℝ) 1, K x s

lemma intK {x : ℝ} (h : 0 < x) : IntegrableOn (K x) (Ioo 0 1) := by
  have b := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := x-1) zero_lt_one).2 (by linarith)
  apply Integrable.mono' b
  · unfold K
    exact (show Measurable (fun s : ℝ => s^(x-1)/(1+s)) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have p := hs.1
  unfold K
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_self (by positivity) (by linarith)

lemma splitAtOne {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    (∫ s in Ioi (0:ℝ), K x s) = A x + A (1-x) := by
  have hi : IntegrableOn (K x) (Ioi 0) := by
    by_contra he
    have e := betaChange hx h1
    change Gamma x * Gamma (1-x) = ∫ s in Ioi (0:ℝ), K x s at e
    rw [integral_undef he] at e
    exact (mul_pos (Gamma_pos_of_pos hx) (Gamma_pos_of_pos (sub_pos.mpr h1))).ne' e
  have u : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext; simp
  rw [u, setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo]
  congr 1
  have im : (fun s : ℝ => s⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (one_lt_inv₀ hs.1).2 hs.2
    · intro ht
      have h : 1 < t := ht
      exact ⟨t⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩, inv_inv t⟩
  have der : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun t => t⁻¹) (-(s^2)⁻¹) (Ioo 0 1) s := by
    intro s hs
    rw [← one_div, ← neg_div]
    exact ((hasDerivAt_id' s).inv hs.1.ne').hasDerivWithinAt
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der
    (inv_injective.injOn)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h := hs.1
  unfold K
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, inv_rpow h.le,
    rpow_sub_one h.ne', show 1-x-1 = -x by ring, rpow_neg h.le]
  field_simp
  ring

lemma recurrence {x : ℝ} (hx : 0 < x) : A x + A (x+1) = 1/x := by
  unfold A
  rw [← integral_add (intK hx) (intK (by positivity : 0 < x+1))]
  calc
    _ = ∫ s in Ioo (0:ℝ) 1, s^(x-1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have h := hs.1
      unfold K
      rw [add_sub_cancel_right, rpow_sub_one h.ne']
      field_simp
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hx.ne', sub_zero]

noncomputable def C (x : ℝ) (n : ℕ) := 1/x +
  ∑ j ∈ Finset.range n, (1/(x-(j+1)) + 1/(x+(j+1)))

lemma cotLimit {x : ℝ} (h : 0 < x) (k : x < 1) :
    Tendsto (C x) atTop (𝓝 (π*cot (π*x))) := by
  have hz : (x:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have e : (n:ℝ) = x := by exact_mod_cast hn
    have a : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have b : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
  have t := (Complex.continuous_re.tendsto _).comp (tendsto_logDeriv_euler_cot_sub hz)
  have e : Tendsto (fun n => C x n - 1/x) atTop (𝓝 (π*cot (π*x)-1/x)) := by
    convert t using 1
    · ext n
      simp only [C, add_sub_cancel_left, Function.comp_apply]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold cotTerm
      conv_lhs => rw [← Complex.ofReal_re (1/(x-(i+1)) + 1/(x+(i+1)))]
      push_cast
      rfl
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_cot, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  simpa using e.add_const (1/x)

lemma tail (y : ℝ) (hy : 0 < y) :
    Tendsto (fun n : ℕ => A (y+2*n)) atTop (𝓝 0) := by
  have pos : ∀ t : ℝ, 0 < t → 0 ≤ A t := by
    intro t _
    apply setIntegral_nonneg measurableSet_Ioo
    intro s hs
    have := hs.1
    unfold K
    positivity
  have top : Tendsto (fun n : ℕ => y+2*(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := Nat.cast) (fun n => by
      have : 0 ≤ (n:ℝ) := by positivity
      linarith) tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun n => pos _ (by positivity)) (fun n => by
    rw [← recurrence (by positivity : 0 < y+2*(n:ℝ))]
    exact le_add_of_nonneg_right (pos _ (by positivity))) (tendsto_const_nhds.div_atTop top)

lemma pair (y : ℝ) (hy : 0 < y) :
    A y = 1/y - 1/(y+1) + A (y+2) := by
  have e := recurrence (add_pos hy zero_lt_one)
  rw [show y+1+1 = y+2 by ring] at e
  linarith [recurrence hy]

-- Pair the geometric terms two at a time, keeping the last unpaired fraction
-- inside the remainder by one more application of the recurrence.
lemma evenSums {x : ℝ} (hx : 0 < x) (h1 : x < 1) (n : ℕ) :
    A x + A (1-x) = C (x/2) n - C x (2*n) + A (1-x+2*n) - A (x+1+2*n) := by
  induction n with
  | zero =>
    simp only [C, mul_zero, Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    rw [div_div_eq_mul_div, one_mul, show 2/x = 1/x + 1/x by ring]
    linarith [recurrence hx]
  | succ n ih =>
    rw [ih, pair (1-x+2*n) (by have := sub_pos.mpr h1; positivity),
      pair (x+1+2*n) (by positivity)]
    unfold C
    rw [Nat.mul_succ, Finset.sum_range_succ _ n, Finset.sum_range_succ _ (2*n+1),
      Finset.sum_range_succ _ (2*n)]
    push_cast
    rw [show x/2-(n+1) = (x-(2*n+2))/2 by ring,
      show x/2+(n+1) = (x+(2*n+2))/2 by ring,
      show 1-x+2*n = -(x-(2*n+1)) by ring,
      show -(x-(2*n+1))+1 = -(x-(2*n+2)) by ring]
    simp only [div_neg, div_div_eq_mul_div]
    ring_nf

lemma trig {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    π*cot (π*(x/2)) - π*cot (π*x) = π/sin (π*x) := by
  let t := π*(x/2)
  have ht : 0 < sin t := sin_pos_of_pos_of_lt_pi (by unfold t; positivity)
    (mul_lt_of_lt_one_right pi_pos (by linarith))
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx)
    (mul_lt_of_lt_one_right pi_pos h1)
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  change π*(cos t / sin t) - _ = _
  field_simp
  rw [show π*x = 2*t by unfold t; ring, sin_two_mul, cos_two_mul]
  ring

/-- ana.gamma.reflection.proof-by-an-integral -/
theorem byIntegral {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Gamma x * Gamma (1-x) = (∫ s in Ioi (0:ℝ), s^(x-1)/(1+s)) ∧
    (∫ s in Ioi (0:ℝ), s^(x-1)/(1+s)) = π / sin (π*x) := by
  refine ⟨betaChange hx h1, ?_⟩
  change (∫ s in Ioi (0:ℝ), K x s) = _
  rw [splitAtOne hx h1]
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  have t := (((cotLimit (x := x/2) (by positivity) (by linarith)).sub
    ((cotLimit hx h1).comp h2)).add (tail _ (sub_pos.mpr h1))).sub
      (tail (x+1) (by positivity))
  rw [add_zero, sub_zero, trig hx h1] at t
  exact tendsto_nhds_unique tendsto_const_nhds
    (t.congr (fun n => (evenSums hx h1 n).symm))

end Arche.Lessons.GammaFunction.Reflection
