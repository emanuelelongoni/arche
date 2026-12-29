import Arche.Lessons.IntegralGeometry.Perimeter
import Arche.Lessons.IntegralGeometry.LineMeasure
import Mathlib

/-!
Certificates for claims of the inquiry `riemann-integral`, batch Integral2.
-/

open MeasureTheory Set Real Filter Metric
open scoped ENNReal Topology Pointwise RealInnerProductSpace

noncomputable section

namespace Arche.Lessons.Claims.Integral2

/-! ### Logarithms -/

/-- `interest`: `(1 + 1/n)^n < e < (1 + 1/n)^(n+1)` for `n ≥ 1`. -/
theorem interest (n : ℕ) (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < exp 1 ∧ exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := 1 + 1 / (n : ℝ) with hx
  have hi : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : log x < 1 / (n : ℝ) := by
    have := log_lt_sub_one_of_pos hx0 hx1.ne'
    linarith
  have h2 : 1 / ((n : ℝ) + 1) < log x := by
    have := log_lt_sub_one_of_pos (inv_pos.2 hx0) (inv_lt_one_of_one_lt₀ hx1).ne
    rw [log_inv] at this
    have e : x⁻¹ - 1 = -(1 / ((n : ℝ) + 1)) := by
      rw [hx]; field_simp; ring
    linarith
  constructor
  · rw [← exp_log (pow_pos hx0 n), exp_lt_exp, log_pow]
    have := mul_lt_mul_of_pos_left h1 h0
    rwa [mul_one_div_cancel h0.ne'] at this
  · rw [← exp_log (pow_pos hx0 (n + 1)), exp_lt_exp, log_pow]
    have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    exact_mod_cast this

/-- `half-harmonic`: `0 < ln 2 - s_n < 1/(2n)` for `s_n = ∑_{k=1}^n 1/(n+k)`. -/
theorem half_harmonic (n : ℕ) (hn : 1 ≤ n) :
    0 < log 2 - ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + k) ∧
      log 2 - ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + k) < 1 / (2 * n) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + k)
      = ∑ k ∈ Finset.range n, 1 / ((n : ℝ) + (k + 1 : ℕ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hl : log 2 = ∑ k ∈ Finset.range n,
      (log ((n : ℝ) + (k + 1 : ℕ)) - log ((n : ℝ) + k)) := by
    rw [Finset.sum_range_sub (fun k => log ((n : ℝ) + k)), Nat.cast_zero, add_zero,
      ← two_mul, log_mul two_ne_zero h0.ne']
    ring
  have key : ∀ k : ℕ, 1 / ((n : ℝ) + (k + 1 : ℕ)) <
        log ((n : ℝ) + (k + 1 : ℕ)) - log ((n : ℝ) + k) ∧
      log ((n : ℝ) + (k + 1 : ℕ)) - log ((n : ℝ) + k) < 1 / ((n : ℝ) + k) := by
    intro k
    set a : ℝ := (n : ℝ) + k with ha
    have ha0 : 0 < a := by positivity
    have e : (n : ℝ) + (k + 1 : ℕ) = a + 1 := by push_cast; ring
    rw [e, ← log_div (by positivity) ha0.ne']
    have hq : (a + 1) / a ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq ha0.ne']; linarith
    have hq0 : 0 < (a + 1) / a := by positivity
    constructor
    · have := log_lt_sub_one_of_pos (inv_pos.2 hq0) (inv_ne_one.2 hq)
      rw [log_inv, inv_div] at this
      have e2 : a / (a + 1) - 1 = -(1 / (a + 1)) := by field_simp; ring
      linarith
    · have := log_lt_sub_one_of_pos hq0 hq
      have e2 : (a + 1) / a - 1 = 1 / a := by field_simp; ring
      linarith
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  rw [hs, hl, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_pos (fun k _ => sub_pos.2 (key k).1) hne
  · have ht : ∑ k ∈ Finset.range n, (1 / ((n : ℝ) + k) - 1 / ((n : ℝ) + (k + 1 : ℕ)))
        = 1 / (2 * n) := by
      rw [Finset.sum_range_sub' (fun k => 1 / ((n : ℝ) + k)), Nat.cast_zero, add_zero]
      field_simp; ring
    rw [← ht]
    exact Finset.sum_lt_sum_of_nonempty hne fun k _ => by linarith [(key k).2]

/-! ### Areas under curves given by a parameter -/

/-- The region under a curve `(x u, y u)`, `u ∈ s`, with `x` injective. -/
def under (x y : ℝ → ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ s, p.1 = x u ∧ p.2 ∈ Icc 0 (y u)}

lemma volume_under {x x' y : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ u ∈ s, HasDerivWithinAt x (x' u) s u) (hi : InjOn x s)
    (hS : MeasurableSet (under x y s)) :
    volume (under x y s) = ∫⁻ u in s, ENNReal.ofReal |x' u| * ENNReal.ofReal (y u) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have hsupp : Function.support (fun a => volume (Prod.mk a ⁻¹' under x y s)) ⊆ x '' s := by
    intro a ha
    by_contra h
    refine ha ?_
    have : Prod.mk a ⁻¹' under x y s = ∅ := by
      refine eq_empty_of_forall_notMem fun b ⟨u, hu, h1, _⟩ => h ⟨u, hu, h1.symm⟩
    simp [this]
  rw [← setLIntegral_eq_of_support_subset hsupp,
    lintegral_image_eq_lintegral_abs_deriv_mul hs hd hi]
  refine setLIntegral_congr_fun hs fun u hu => ?_
  have : Prod.mk (x u) ⁻¹' under x y s = Icc 0 (y u) := by
    ext b
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rwa [hi hu hv h1]
    · exact fun h => ⟨u, hu, rfl, h⟩
  simp only [this, Real.volume_Icc, sub_zero]

lemma under_eq_image {x y : ℝ → ℝ} {s : Set ℝ} (hy : ∀ u ∈ s, 0 ≤ y u) :
    under x y s = (fun q : ℝ × ℝ => (x q.1, q.2 * y q.1)) '' (s ×ˢ Icc 0 1) := by
  ext p
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    rcases (hy u hu).eq_or_lt with h | h
    · refine ⟨(u, 0), ⟨hu, le_rfl, zero_le_one⟩, Prod.ext h1.symm ?_⟩
      have : p.2 = 0 := le_antisymm (h ▸ h2.2) h2.1
      simp [this]
    · refine ⟨(u, p.2 / y u), ⟨hu, div_nonneg h2.1 h.le, (div_le_one h).2 h2.2⟩,
        Prod.ext h1.symm ?_⟩
      exact div_mul_cancel₀ _ h.ne'
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    exact ⟨u, hu, rfl, mul_nonneg ht.1 (hy u hu), mul_le_of_le_one_left (hy u hu) ht.2⟩

lemma isCompact_under {x y : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s) (hx : ContinuousOn x s)
    (hyc : ContinuousOn y s) (hy : ∀ u ∈ s, 0 ≤ y u) : IsCompact (under x y s) := by
  rw [under_eq_image hy]
  refine (hs.prod isCompact_Icc).image_of_continuousOn ?_
  have h1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (s ×ˢ Icc (0 : ℝ) 1) s := fun q hq => hq.1
  exact (hx.comp continuousOn_fst h1).prodMk
    (continuousOn_snd.mul (hyc.comp continuousOn_fst h1))

/-- `arch-area`: the area under one arch of the cycloid is `3 π r²`. The region is the set of the
points above the first axis and below a point of the arch. -/
theorem arch_area (r : ℝ) (hr : 0 < r) :
    volume {p : ℝ × ℝ | ∃ u ∈ Icc 0 (2 * π), p.1 = r * (u - sin u) ∧
      p.2 ∈ Icc 0 (r * (1 - cos u))} = ENNReal.ofReal (3 * π * r ^ 2) := by
  set x : ℝ → ℝ := fun u => r * (u - sin u)
  set y : ℝ → ℝ := fun u => r * (1 - cos u)
  change volume (under x y (Icc 0 (2 * π))) = _
  have hy : ∀ u, 0 ≤ y u := fun u => mul_nonneg hr.le (by linarith [cos_le_one u])
  have hd : ∀ u, HasDerivAt x (y u) u := fun u =>
    ((hasDerivAt_id u).sub (hasDerivAt_sin u)).const_mul r
  have hxc : Continuous x := by fun_prop
  have hyc : Continuous y := by fun_prop
  have hi : InjOn x (Icc 0 (2 * π)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) hxc.continuousOn fun u hu => ?_).injOn
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    refine mul_pos hr (sub_pos.2 (lt_of_le_of_ne (cos_le_one u) fun h => ?_))
    have := (cos_eq_one_iff_of_lt_of_lt (by linarith [hu.1, pi_pos]) hu.2).1 h
    linarith [hu.1]
  have hS := (isCompact_under (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) hxc.continuousOn
    hyc.continuousOn fun u _ => hy u).measurableSet
  rw [volume_under measurableSet_Icc (fun u _ => (hd u).hasDerivWithinAt) hi hS]
  have e : ∀ u, ENNReal.ofReal |y u| * ENNReal.ofReal (y u) = ENNReal.ofReal (y u ^ 2) := by
    intro u
    rw [abs_of_nonneg (hy u), ← ENNReal.ofReal_mul (hy u), sq]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
    (ae_of_all _ fun u => sq_nonneg _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)]
  congr 1
  have h1 : ∀ u, y u ^ 2 = r ^ 2 - (2 * r ^ 2) * cos u + r ^ 2 * cos u ^ 2 := by
    intro u; simp only [y]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_cos]
  · simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The way of the dog. -/
def dogx (α : ℝ) : ℝ := -log (tan (α / 2)) - cos α

lemma tan_half_pos {α : ℝ} (h : α ∈ Ioc 0 (π / 2)) :
    0 < sin (α / 2) ∧ 0 < cos (α / 2) ∧ 0 < tan (α / 2) := by
  have h1 : 0 < α / 2 := by linarith [h.1]
  have h2 : α / 2 < π / 2 := by linarith [h.2, pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
  exact ⟨hs, hc, by rw [tan_eq_sin_div_cos]; positivity⟩

lemma sin_pos_dog {α : ℝ} (h : α ∈ Ioc 0 (π / 2)) : 0 < sin α :=
  sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])

lemma hasDerivAt_dogx {α : ℝ} (h : α ∈ Ioc 0 (π / 2)) :
    HasDerivAt dogx (-(cos α ^ 2 / sin α)) α := by
  obtain ⟨hs, hc, ht⟩ := tan_half_pos h
  have h1 : HasDerivAt (fun a : ℝ => tan (a / 2)) (1 / cos (α / 2) ^ 2 * (1 / 2)) α :=
    by
      have h0 : HasDerivAt tan (1 / cos (α / 2) ^ 2) (α / 2) := hasDerivAt_tan hc.ne'
      exact h0.comp α ((hasDerivAt_id' α).div_const 2)
  have h2 := ((h1.log ht.ne').neg).sub (hasDerivAt_cos α)
  refine h2.congr_deriv ?_
  have hsin : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have e : 1 / cos (α / 2) ^ 2 * (1 / 2) / tan (α / 2) = 1 / sin α := by
    rw [tan_eq_sin_div_cos, hsin]
    field_simp
  rw [e]
  have := (sin_pos_dog h).ne'
  field_simp
  linear_combination sin_sq_add_cos_sq α

lemma continuousOn_dogx : ContinuousOn dogx (Ioc 0 (π / 2)) := fun _ h =>
  (hasDerivAt_dogx h).continuousAt.continuousWithinAt

lemma dogx_anti : StrictAntiOn dogx (Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) continuousOn_dogx fun α h => ?_
  rw [interior_Ioc] at h
  have h' : α ∈ Ioc 0 (π / 2) := ⟨h.1, h.2.le⟩
  rw [(hasDerivAt_dogx h').deriv, neg_lt_zero]
  have hc := cos_pos_of_mem_Ioo (x := α) ⟨by linarith [h.1, pi_pos], h.2⟩
  have := sin_pos_dog h'
  positivity

lemma dogx_half : dogx (π / 2) = 0 := by
  have : π / 2 / 2 = π / 4 := by ring
  simp [dogx, this, tan_pi_div_four]

lemma dogx_image : dogx '' Ioc 0 (π / 2) = Ici 0 := by
  have hmem : π / 2 ∈ Ioc (0 : ℝ) (π / 2) := ⟨by positivity, le_rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨α, h, rfl⟩
    rw [mem_Ici, ← dogx_half]
    exact dogx_anti.antitoneOn h hmem h.2
  · intro a ha
    rw [mem_Ici] at ha
    set t := exp (-(a + 1)) with ht
    have ht0 : 0 < t := exp_pos _
    have ht1 : t < 1 := by rw [ht, exp_lt_one_iff]; linarith
    set α₀ := 2 * arctan t with hα
    have h0 : 0 < α₀ := by
      have : 0 < arctan t := by simpa using arctan_strictMono ht0
      positivity
    have h1 : α₀ ≤ π / 2 := by
      have : arctan t < π / 4 := by
        rw [← arctan_one]; exact arctan_strictMono ht1
      linarith
    have hx0 : a ≤ dogx α₀ := by
      have : α₀ / 2 = arctan t := by rw [hα]; ring
      unfold dogx
      rw [this, tan_arctan, ht, log_exp]
      linarith [cos_le_one α₀]
    have hsub : Icc α₀ (π / 2) ⊆ Ioc 0 (π / 2) := fun z hz => ⟨h0.trans_le hz.1, hz.2⟩
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' h1 (continuousOn_dogx.mono hsub)
      (show a ∈ Icc (dogx (π / 2)) (dogx α₀) from ⟨by rw [dogx_half]; exact ha, hx0⟩)
    exact ⟨z, hsub hz, he⟩

/-- `dog-area`: the curve `p α = (-ln tan(α/2) - cos α, sin α)`, `0 < α ≤ π/2`, starts at `(0, 1)`;
for `α < π/2` its velocity is not zero, and the tangent line meets the first axis in a point, which
has the distance `1` from `p α`; the abscissas fill the ray `[0, ∞)` once; the area between the
curve and the ray is `π/4`. -/
theorem dog_area :
    (dogx (π / 2) = 0 ∧ sin (π / 2) = 1) ∧
    (∀ α ∈ Ioo 0 (π / 2), ∃ v w : ℝ, HasDerivAt dogx v α ∧ HasDerivAt sin w α ∧ w ≠ 0 ∧
      (∃ c : ℝ, sin α + c * w = 0) ∧
      ∀ c : ℝ, sin α + c * w = 0 → sqrt ((c * v) ^ 2 + (c * w) ^ 2) = 1) ∧
    (InjOn dogx (Ioc 0 (π / 2)) ∧ dogx '' Ioc 0 (π / 2) = Ici 0) ∧
    volume {p : ℝ × ℝ | ∃ α ∈ Ioc 0 (π / 2), p.1 = dogx α ∧ p.2 ∈ Icc 0 (sin α)}
      = ENNReal.ofReal (π / 4) := by
  refine ⟨⟨dogx_half, sin_pi_div_two⟩, ?_, ⟨dogx_anti.injOn, dogx_image⟩, ?_⟩
  · intro α h
    have h' : α ∈ Ioc 0 (π / 2) := ⟨h.1, h.2.le⟩
    have hc := cos_pos_of_mem_Ioo (x := α) ⟨by linarith [h.1, pi_pos], h.2⟩
    have hs := sin_pos_dog h'
    refine ⟨_, _, hasDerivAt_dogx h', hasDerivAt_sin α, hc.ne', ⟨-(sin α / cos α), ?_⟩,
      fun c hcc => ?_⟩
    · field_simp
      ring
    · have e : c = -(sin α / cos α) := by
        have hcne := hc.ne'
        field_simp
        linarith
      have : (c * -(cos α ^ 2 / sin α)) ^ 2 + (c * cos α) ^ 2 = 1 := by
        rw [e]
        have h1 := hs.ne'
        have h2 := hc.ne'
        field_simp
        linear_combination sin_sq_add_cos_sq α
      rw [this, sqrt_one]
  · change volume (under dogx sin (Ioc 0 (π / 2))) = _
    have hS : MeasurableSet (under dogx sin (Ioc 0 (π / 2))) := by
      have hU : under dogx sin (Ioc 0 (π / 2))
          = ⋃ n : ℕ, under dogx sin (Icc (1 / ((n : ℝ) + 1)) (π / 2)) := by
        ext p
        simp only [mem_iUnion]
        constructor
        · rintro ⟨α, h, h1, h2⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt h.1
          exact ⟨n, α, ⟨hn.le, h.2⟩, h1, h2⟩
        · rintro ⟨n, α, h, h1, h2⟩
          exact ⟨α, ⟨lt_of_lt_of_le (by positivity) h.1, h.2⟩, h1, h2⟩
      rw [hU]
      refine MeasurableSet.iUnion fun n => ?_
      have hsub : Icc (1 / ((n : ℝ) + 1)) (π / 2) ⊆ Ioc 0 (π / 2) := fun z hz =>
        ⟨lt_of_lt_of_le (by positivity) hz.1, hz.2⟩
      exact (isCompact_under isCompact_Icc (continuousOn_dogx.mono hsub)
        continuous_sin.continuousOn fun u hu => (sin_pos_dog (hsub hu)).le).measurableSet
    rw [volume_under measurableSet_Ioc (fun u hu => (hasDerivAt_dogx hu).hasDerivWithinAt)
      dogx_anti.injOn hS]
    have e : ∀ α ∈ Ioc 0 (π / 2), ENNReal.ofReal |(-(cos α ^ 2 / sin α))| *
        ENNReal.ofReal (sin α) = ENNReal.ofReal (cos α ^ 2) := by
      intro α h
      have hs := sin_pos_dog h
      rw [abs_neg, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
        div_mul_cancel₀ _ hs.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioc e,
      ← ofReal_integral_eq_lintegral_ofReal
        (Continuous.integrableOn_Ioc (by fun_prop)) (ae_of_all _ fun u => sq_nonneg _),
      ← intervalIntegral.integral_of_le (by positivity), integral_cos_sq]
    congr 1
    simp; ring

/-! ### What a tangent sweeps -/

lemma det_two (a b : ℝ × ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b).det = a.1 * b.2 - b.1 * a.2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- `tangent-sweep`: if the segment of length `ℓ t` from `r t` in the direction
`u t = (cos φ t, sin φ t)` sweeps no place twice, where `φ' ≥ 0` and the velocity of `r` is a
multiple of `u`, then it sweeps the area `½ ∫ ℓ² φ'`. -/
theorem tangent_sweep (a b : ℝ) (hab : a < b) (φ φ' ℓ ℓ' v : ℝ → ℝ) (r : ℝ → ℝ × ℝ)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφc : ContinuousOn φ' (Icc a b)) (hφ0 : ∀ t ∈ Icc a b, 0 ≤ φ' t)
    (hℓ : ∀ t ∈ Icc a b, HasDerivWithinAt ℓ (ℓ' t) (Icc a b) t)
    (hℓ0 : ∀ t ∈ Icc a b, 0 ≤ ℓ t)
    (hr : ∀ t ∈ Icc a b, HasDerivWithinAt r (v t • (cos (φ t), sin (φ t))) (Icc a b) t)
    (hinj : InjOn (fun q : ℝ × ℝ => r q.1 + q.2 • (cos (φ q.1), sin (φ q.1)))
      {q | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo 0 (ℓ q.1)}) :
    volume ((fun q : ℝ × ℝ => r q.1 + q.2 • (cos (φ q.1), sin (φ q.1))) ''
        {q | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo 0 (ℓ q.1)})
      = ENNReal.ofReal (1 / 2 * ∫ t in a..b, ℓ t ^ 2 * φ' t) := by
  set F := fun q : ℝ × ℝ => r q.1 + q.2 • (cos (φ q.1), sin (φ q.1)) with hF
  set D := {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo 0 (ℓ q.1)} with hD
  have hℓc : ContinuousOn ℓ (Icc a b) := fun t ht => (hℓ t ht).continuousWithinAt
  have hDo : IsOpen D := by
    have hU : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hc : ContinuousOn (fun q : ℝ × ℝ => (q.2, ℓ q.1 - q.2)) (Ioo a b ×ˢ (univ : Set ℝ)) := by
      refine continuousOn_snd.prodMk (ContinuousOn.sub ?_ continuousOn_snd)
      exact (hℓc.mono Ioo_subset_Icc_self).comp continuousOn_fst fun q hq => hq.1
    have := hc.isOpen_inter_preimage hU ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ))))
    convert this using 1
    ext q
    simp [hD]
  have hder : ∀ q ∈ D, HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (v q.1 • (cos (φ q.1), sin (φ q.1)) +
        q.2 • (-sin (φ q.1) * φ' q.1, cos (φ q.1) * φ' q.1)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos (φ q.1), sin (φ q.1))) q := by
    intro q hq
    have hn : Icc a b ∈ 𝓝 q.1 := Icc_mem_nhds hq.1.1 hq.1.2
    have ht : q.1 ∈ Icc a b := Ioo_subset_Icc_self hq.1
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => r q.1) _ q :=
      ((hr q.1 ht).hasDerivAt hn).hasFDerivAt.comp q hasFDerivAt_fst
    have h2 := (hφ q.1 ht).hasDerivAt hn
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => (cos (φ q.1), sin (φ q.1))) _ q :=
      (h2.cos.prodMk h2.sin).hasFDerivAt.comp q hasFDerivAt_fst
    have h4 := h1.add (hasFDerivAt_snd.smul h3)
    refine h4.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hch := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (ℝ × ℝ))
    hDo.measurableSet (fun q hq => (hder q hq).hasFDerivWithinAt) hinj
  rw [← hch]
  have hdet : ∀ q ∈ D, ENNReal.ofReal |((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (v q.1 • (cos (φ q.1), sin (φ q.1)) +
        q.2 • (-sin (φ q.1) * φ' q.1, cos (φ q.1) * φ' q.1)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cos (φ q.1), sin (φ q.1))).det|
      = ENNReal.ofReal (q.2 * φ' q.1) := by
    intro q hq
    rw [det_two]
    have : (v q.1 • (cos (φ q.1), sin (φ q.1)) +
          q.2 • (-sin (φ q.1) * φ' q.1, cos (φ q.1) * φ' q.1)).1 * sin (φ q.1) -
        cos (φ q.1) * (v q.1 • (cos (φ q.1), sin (φ q.1)) +
          q.2 • (-sin (φ q.1) * φ' q.1, cos (φ q.1) * φ' q.1)).2 = -(q.2 * φ' q.1) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      linear_combination -(q.2 * φ' q.1) * sin_sq_add_cos_sq (φ q.1)
    rw [this, abs_neg, abs_of_nonneg]
    exact mul_nonneg hq.2.1.le (hφ0 _ (Ioo_subset_Icc_self hq.1))
  rw [setLIntegral_congr_fun hDo.measurableSet hdet]
  -- Fubini
  set g : ℝ × ℝ → ℝ≥0∞ := D.indicator fun q => ENNReal.ofReal (q.2 * φ' q.1) with hg
  have hgm : AEMeasurable g ((volume : Measure ℝ).prod volume) := by
    rw [hg, aemeasurable_indicator_iff hDo.measurableSet]
    refine ContinuousOn.aemeasurable ?_ hDo.measurableSet
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_snd.mul ?_)
    exact (hφc.mono Ioo_subset_Icc_self).comp continuousOn_fst fun q hq => hq.1
  rw [← lintegral_indicator hDo.measurableSet, ← hg, Measure.volume_eq_prod,
    lintegral_prod g hgm]
  have hin : ∀ t, ∫⁻ s, g (t, s)
      = (Ioo a b).indicator (fun t => ENNReal.ofReal (ℓ t ^ 2 * φ' t / 2)) t := by
    intro t
    by_cases ht : t ∈ Ioo a b
    · have htc := Ioo_subset_Icc_self ht
      have e : (fun s => g (t, s))
          = (Ioo 0 (ℓ t)).indicator fun s => ENNReal.ofReal (s * φ' t) := by
        funext s
        by_cases hs : s ∈ Ioo 0 (ℓ t)
        · rw [hg, indicator_of_mem (show (t, s) ∈ D from ⟨ht, hs⟩), indicator_of_mem hs]
        · rw [hg, indicator_of_notMem (show (t, s) ∉ D from fun h => hs h.2),
            indicator_of_notMem hs]
      rw [e, lintegral_indicator measurableSet_Ioo, indicator_of_mem ht,
        ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hℓ0 t htc), intervalIntegral.integral_mul_const,
        integral_id]
      · congr 1; ring
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
        exact mul_nonneg hs.1.le (hφ0 t htc)
    · have e : (fun s => g (t, s)) = 0 := by
        funext s
        rw [hg, indicator_of_notMem (show (t, s) ∉ D from fun h => ht h.1)]; rfl
      rw [e, indicator_of_notMem ht]; exact lintegral_zero
  simp_rw [hin]
  have hcont : ContinuousOn (fun t => ℓ t ^ 2 * φ' t / 2) (Icc a b) :=
    ((hℓc.pow 2).mul hφc).div_const 2
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_div]
  · congr 1; ring
  · exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    have := hφ0 t (Ioo_subset_Icc_self ht)
    positivity

/-! ### The crust of a slice of a ball -/

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The points of the open unit ball on or above the cone `x₃ = c‖x‖`. -/
def capW (c : ℝ) : Set Space := {x | ‖x‖ < 1 ∧ c * ‖x‖ ≤ x 2}

/-- The points of the open unit ball strictly above the cone. -/
def capV (c : ℝ) : Set Space := {x | ‖x‖ < 1 ∧ c * ‖x‖ < x 2}

def capf (c : ℝ) : ℝ := 2 * π / 3 * (1 - c)

lemma measurable_capW (c : ℝ) : MeasurableSet (capW c) := by
  have h2 : Continuous fun x : Space => x 2 := by fun_prop
  exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (continuous_const.mul continuous_norm) h2).measurableSet

lemma measurable_capV (c : ℝ) : MeasurableSet (capV c) := by
  have h2 : Continuous fun x : Space => x 2 := by fun_prop
  exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    (isOpen_lt (continuous_const.mul continuous_norm) h2).measurableSet

lemma disc_volume {k : ℝ} (hk : 0 ≤ k) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ k} = ENNReal.ofReal (π * k) ∧
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < k} = ENNReal.ofReal (π * k) := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hsq : sqrt k ^ 2 = k := sq_sqrt hk
  have hn : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have h1 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' {w | w 0 ^ 2 + w 1 ^ 2 ≤ k}
      = closedBall 0 (sqrt k) := by
    ext y
    change y 0 ^ 2 + y 1 ^ 2 ≤ k ↔ _
    rw [mem_closedBall_zero_iff, ← hn, le_sqrt (norm_nonneg _) hk]
  have h2 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' {w | w 0 ^ 2 + w 1 ^ 2 < k}
      = ball 0 (sqrt k) := by
    ext y
    change y 0 ^ 2 + y 1 ^ 2 < k ↔ _
    rw [mem_ball_zero_iff, ← hn, lt_sqrt (norm_nonneg _)]
  have m1 : MeasurableSet {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ k} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have m2 : MeasurableSet {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < k} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hr : ENNReal.ofReal (sqrt k) ^ 2 * ENNReal.ofReal π = ENNReal.ofReal (π * k) := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg k), hsq, ← ENNReal.ofReal_mul hk, mul_comm]
  constructor
  · rw [← hm.measure_preimage m1.nullMeasurableSet, h1, EuclideanSpace.volume_closedBall_fin_two]
    exact hr
  · rw [← hm.measure_preimage m2.nullMeasurableSet, h2, EuclideanSpace.volume_ball_fin_two]
    exact hr

lemma capW_base {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume (capW c) = ENNReal.ofReal (capf c) := by
  set T : Set (ℝ × (Fin 2 → ℝ)) := {q | q.2 0 ^ 2 + q.2 1 ^ 2 + q.1 ^ 2 < 1 ∧
    c ^ 2 * (q.2 0 ^ 2 + q.2 1 ^ 2 + q.1 ^ 2) ≤ q.1 ^ 2 ∧ 0 ≤ q.1} with hT
  have hTm : MeasurableSet T := by
    have k1 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.2 0 ^ 2 + q.2 1 ^ 2 + q.1 ^ 2 := by fun_prop
    have k2 : Continuous fun q : ℝ × (Fin 2 → ℝ) => q.1 ^ 2 := by fun_prop
    exact (isOpen_lt k1 continuous_const).measurableSet.inter
      ((isClosed_le (continuous_const.mul k1) k2).measurableSet.inter
        (isClosed_le continuous_const continuous_fst).measurableSet)
  have hm1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hm2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hW : volume (capW c) = volume T := by
    rw [← (hm2.comp hm1).measure_preimage hTm.nullMeasurableSet]
    congr 1
    ext x
    have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    have e0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    have h0 := norm_nonneg x
    change ‖x‖ < 1 ∧ c * ‖x‖ ≤ x 2 ↔
      x ((2 : Fin 3).succAbove 0) ^ 2 + x ((2 : Fin 3).succAbove 1) ^ 2 + x 2 ^ 2 < 1 ∧
      c ^ 2 * (x ((2 : Fin 3).succAbove 0) ^ 2 + x ((2 : Fin 3).succAbove 1) ^ 2 + x 2 ^ 2)
        ≤ x 2 ^ 2 ∧ 0 ≤ x 2
    rw [e0, e1, ← hn, ← mul_pow, sq_lt_one_iff₀ h0]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ c * ‖x‖ := mul_nonneg hc0.le h0
      exact ⟨h1, pow_le_pow_left₀ h3 h2 2, h3.trans h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (sq_le_sq₀ (mul_nonneg hc0.le h0) h3).1 h2⟩
  set A : ℝ → ℝ := fun z => π * (z ^ 2 * (1 - c ^ 2) / c ^ 2) with hA
  set B : ℝ → ℝ := fun z => π * (1 - z ^ 2) with hB
  set G : ℝ → ℝ≥0∞ := fun z => (Ioc 0 c).indicator (fun z => ENNReal.ofReal (A z)) z +
    (Ioc c 1).indicator (fun z => ENNReal.ofReal (B z)) z with hG
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hslice : ∀ᵐ z : ℝ, volume (Prod.mk z ⁻¹' T) = G z := by
    filter_upwards [volume.ae_ne 0, volume.ae_ne c] with z hz0 hzc
    rcases lt_or_gt_of_ne hz0 with hz | hz
    · have : Prod.mk z ⁻¹' T = ∅ :=
        eq_empty_of_forall_notMem fun w hw => absurd hw.2.2 (not_le.2 hz)
      rw [this, measure_empty, hG]
      simp only
      rw [indicator_of_notMem (fun h => by linarith [h.1]),
        indicator_of_notMem (fun h => by linarith [h.1]), add_zero]
    have hkey : ∀ ρ : ℝ, c ^ 2 * (ρ + z ^ 2) ≤ z ^ 2 ↔ ρ ≤ z ^ 2 * (1 - c ^ 2) / c ^ 2 := by
      intro ρ
      rw [le_div_iff₀ (pow_pos hc0 2)]
      constructor <;> intro h <;> linear_combination h
    rcases lt_or_gt_of_ne hzc with hzc | hzc
    · have hk : 0 ≤ z ^ 2 * (1 - c ^ 2) / c ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
      have hlt : z ^ 2 * (1 - c ^ 2) / c ^ 2 < 1 - z ^ 2 := by
        rw [div_lt_iff₀ (pow_pos hc0 2)]
        have : z ^ 2 < c ^ 2 := pow_lt_pow_left₀ hzc hz.le two_ne_zero
        linear_combination this
      have : Prod.mk z ⁻¹' T = {w | w 0 ^ 2 + w 1 ^ 2 ≤ z ^ 2 * (1 - c ^ 2) / c ^ 2} := by
        ext w
        change (w 0 ^ 2 + w 1 ^ 2 + z ^ 2 < 1 ∧ c ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + z ^ 2) ≤ z ^ 2
          ∧ 0 ≤ z) ↔ w 0 ^ 2 + w 1 ^ 2 ≤ z ^ 2 * (1 - c ^ 2) / c ^ 2
        rw [hkey]
        exact ⟨fun h => h.2.1, fun h => ⟨by linarith, h, hz.le⟩⟩
      rw [this, (disc_volume hk).1, hG]
      simp only
      rw [indicator_of_mem (show z ∈ Ioc 0 c from ⟨hz, hzc.le⟩),
        indicator_of_notMem (fun h => by linarith [h.1]), add_zero]
    · have hlt : 1 - z ^ 2 < z ^ 2 * (1 - c ^ 2) / c ^ 2 := by
        rw [lt_div_iff₀ (pow_pos hc0 2)]
        have : c ^ 2 < z ^ 2 := pow_lt_pow_left₀ hzc hc0.le two_ne_zero
        linear_combination this
      have : Prod.mk z ⁻¹' T = {w | w 0 ^ 2 + w 1 ^ 2 < 1 - z ^ 2} := by
        ext w
        change (w 0 ^ 2 + w 1 ^ 2 + z ^ 2 < 1 ∧ c ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + z ^ 2) ≤ z ^ 2
          ∧ 0 ≤ z) ↔ w 0 ^ 2 + w 1 ^ 2 < 1 - z ^ 2
        rw [hkey]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith, hz.le⟩⟩
      rw [this, hG]
      simp only
      have hn0 : z ∉ Ioc (0 : ℝ) c := fun h => absurd h.2 (not_le.2 hzc)
      rw [indicator_of_notMem hn0, zero_add]
      by_cases hz1 : z ≤ 1
      · rw [indicator_of_mem (show z ∈ Ioc c 1 from ⟨hzc, hz1⟩),
          (disc_volume (show 0 ≤ 1 - z ^ 2 by nlinarith)).2]
      · rw [indicator_of_notMem (show z ∉ Ioc c 1 from fun h : z ∈ Ioc c 1 => hz1 h.2)]
        have : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < 1 - z ^ 2} = ∅ := by
          refine eq_empty_of_forall_notMem fun w hw => ?_
          have hw' : w 0 ^ 2 + w 1 ^ 2 < 1 - z ^ 2 := hw
          nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        rw [this, measure_empty]
  rw [hW, Measure.volume_eq_prod, Measure.prod_apply hTm, lintegral_congr_ae hslice, hG]
  have hAm : Measurable fun z => (Ioc 0 c).indicator (fun z => ENNReal.ofReal (A z)) z :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous A).measurable).indicator
      measurableSet_Ioc
  have hpiece : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → Continuous f → (∀ z ∈ Ioc a b, 0 ≤ f z) →
      ∫⁻ z, (Ioc a b).indicator (fun z => ENNReal.ofReal (f z)) z
        = ENNReal.ofReal (∫ z in a..b, f z) := by
    intro f a b hab hf h0
    rw [lintegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h0))]
  have hA0 : ∀ z, 0 ≤ A z := fun z => mul_nonneg pi_pos.le
    (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
  have hB0 : ∀ z ∈ Ioc c 1, 0 ≤ B z := fun z hz => mul_nonneg pi_pos.le (by
    nlinarith [hz.1, hz.2])
  have hIA : ∫ z in (0 : ℝ)..c, A z = π * (c * (1 - c ^ 2) / 3) := by
    have : ∀ z, A z = π * (1 - c ^ 2) / c ^ 2 * z ^ 2 := fun z => by simp only [hA]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have := hc0.ne'
    field_simp
    ring
  have hIB : ∫ z in c..1, B z = π * ((1 - c) - (1 - c ^ 3) / 3) := by
    simp only [hB]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
    simp; ring
  rw [lintegral_add_left hAm, hpiece A 0 c hc0.le (by fun_prop) (fun z _ => hA0 z),
    hpiece B c 1 hc1.le (by fun_prop) hB0, hIA, hIB, ← ENNReal.ofReal_add]
  · congr 1
    unfold capf; ring
  · rw [← hIA]; exact intervalIntegral.integral_nonneg hc0.le fun z _ => hA0 z
  · rw [← hIB, intervalIntegral.integral_of_le hc1.le]
    exact setIntegral_nonneg measurableSet_Ioc hB0

lemma capW_subset_capV {c d : ℝ} (h : c < d) : capW d \ {0} ⊆ capV c := by
  rintro x ⟨hx, h0⟩
  have : 0 < ‖x‖ := norm_pos_iff.2 h0
  exact ⟨hx.1, (mul_lt_mul_of_pos_right h this).trans_le hx.2⟩

lemma capV_subset_capW (c : ℝ) : capV c ⊆ capW c := fun _ h => ⟨h.1, h.2.le⟩

lemma capV_anti {c d : ℝ} (h : c ≤ d) : capV d ⊆ capV c := fun x hx =>
  ⟨hx.1, (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans_lt hx.2⟩

lemma capW_anti {c d : ℝ} (h : c ≤ d) : capW d ⊆ capW c := fun x hx =>
  ⟨hx.1, (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans hx.2⟩

lemma continuous_capf : Continuous fun c => ENNReal.ofReal (capf c) :=
  ENNReal.continuous_ofReal.comp (by unfold capf; fun_prop)

lemma capV_base {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume (capV c) = ENNReal.ofReal (capf c) := by
  refine le_antisymm ((measure_mono (capV_subset_capW c)).trans_eq (capW_base hc0 hc1)) ?_
  refine le_of_tendsto (x := 𝓝[>] c) (continuous_capf.continuousWithinAt (s := Ioi c)) ?_
  filter_upwards [Ioo_mem_nhdsGT hc1] with d hd
  rw [← capW_base (hc0.trans hd.1) hd.2, ← measure_sdiff_null (measure_singleton (0 : Space))]
  exact measure_mono (capW_subset_capV hd.1)

lemma ball_vol : volume (ball (0 : Space) 1) = ENNReal.ofReal (4 * π / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1; ring

/-- The formula where the cone is not flat and not degenerate. -/
lemma capW_open {c : ℝ} (hc0 : c ≠ 0) (hc1 : -1 < c) (hc2 : c < 1) :
    volume (capW c) = ENNReal.ofReal (capf c) := by
  rcases lt_or_gt_of_ne hc0 with h | h
  swap
  · exact capW_base h hc2
  have he : capW c = ball (0 : Space) 1 \ (Neg.neg ⁻¹' capV (-c)) := by
    ext x
    have e : -x ∈ capV (-c) ↔ ‖x‖ < 1 ∧ x 2 < c * ‖x‖ := by
      change ‖-x‖ < 1 ∧ -c * ‖-x‖ < -(x 2) ↔ _
      rw [norm_neg, neg_mul, neg_lt_neg_iff]
    rw [Set.mem_sdiff, mem_preimage, e, mem_ball_zero_iff]
    change ‖x‖ < 1 ∧ c * ‖x‖ ≤ x 2 ↔ _
    constructor
    · exact fun h => ⟨h.1, fun k => absurd k.2 (not_lt.2 h.2)⟩
    · exact fun h => ⟨h.1, le_of_not_gt fun k => h.2 ⟨h.1, k⟩⟩
  have hsub : Neg.neg ⁻¹' capV (-c) ⊆ ball (0 : Space) 1 := fun x hx => by
    have := hx.1
    rwa [norm_neg, ← mem_ball_zero_iff] at this
  have hv : volume (Neg.neg ⁻¹' capV (-c)) = ENNReal.ofReal (capf (-c)) := by
    rw [(Measure.measurePreserving_neg (volume : Measure Space)).measure_preimage
      (measurable_capV _).nullMeasurableSet, capV_base (by linarith) (by linarith)]
  rw [he, measure_sdiff hsub ((measurable_capV _).preimage measurable_neg).nullMeasurableSet
    (by rw [hv]; exact ENNReal.ofReal_ne_top), ball_vol, hv, ← ENNReal.ofReal_sub]
  · congr 1; unfold capf; ring
  · unfold capf; nlinarith [pi_pos]

lemma eventually_good_right {c : ℝ} (h1 : -1 ≤ c) (h2 : c < 1) :
    ∀ᶠ d in 𝓝[>] c, c < d ∧ d ≠ 0 ∧ -1 < d ∧ d < 1 := by
  have hne : ∀ᶠ d in 𝓝[>] c, d ≠ 0 := by
    rcases lt_or_ge c 0 with h | h
    · filter_upwards [Ioo_mem_nhdsGT h] with d hd using hd.2.ne
    · filter_upwards [self_mem_nhdsWithin] with d hd using (h.trans_lt hd).ne'
  filter_upwards [hne, Ioo_mem_nhdsGT h2] with d hd hd'
  exact ⟨hd'.1, hd, h1.trans_lt hd'.1, hd'.2⟩

lemma eventually_good_left {c : ℝ} (h1 : -1 < c) (h2 : c ≤ 1) :
    ∀ᶠ d in 𝓝[<] c, d < c ∧ d ≠ 0 ∧ -1 < d ∧ d < 1 := by
  have hne : ∀ᶠ d in 𝓝[<] c, d ≠ 0 := by
    rcases lt_or_ge 0 c with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with d hd using hd.1.ne'
    · filter_upwards [self_mem_nhdsWithin] with d hd using (lt_of_lt_of_le hd h).ne
  filter_upwards [hne, Ioo_mem_nhdsLT h1] with d hd hd'
  exact ⟨hd'.2, hd, hd'.1, hd'.2.trans_le h2⟩

lemma capW_vol {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    volume (capW c) = ENNReal.ofReal (capf c) := by
  apply le_antisymm
  · rcases h1.eq_or_lt with rfl | h1
    · have : capW (-1) ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2 hx.1
      refine (measure_mono this).trans_eq ?_
      rw [ball_vol]; congr 1; unfold capf; ring
    refine ge_of_tendsto (x := 𝓝[<] c) (continuous_capf.continuousWithinAt (s := Iio c)) ?_
    filter_upwards [eventually_good_left h1 h2] with d hd
    rw [← capW_open hd.2.1 hd.2.2.1 hd.2.2.2]
    exact measure_mono (capW_anti hd.1.le)
  · rcases h2.eq_or_lt with rfl | h2
    · simp [capf]
    refine le_of_tendsto (x := 𝓝[>] c) (continuous_capf.continuousWithinAt (s := Ioi c)) ?_
    filter_upwards [eventually_good_right h1 h2] with d hd
    rw [← capW_open hd.2.1 hd.2.2.1 hd.2.2.2]
    exact measure_mono (capW_anti hd.1.le)

lemma capV_vol {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    volume (capV c) = ENNReal.ofReal (capf c) := by
  refine le_antisymm ((measure_mono (capV_subset_capW c)).trans_eq (capW_vol h1 h2)) ?_
  rcases h2.eq_or_lt with rfl | h2
  · simp [capf]
  refine le_of_tendsto (x := 𝓝[>] c) (continuous_capf.continuousWithinAt (s := Ioi c)) ?_
  filter_upwards [eventually_good_right h1 h2] with d hd
  rw [← capW_open hd.2.1 hd.2.2.1 hd.2.2.2, ← measure_sdiff_null (measure_singleton (0 : Space))]
  exact measure_mono (capW_subset_capV hd.1)

/-- `equal-crust`: the zone `a ≤ z ≤ b` of the sphere of radius `R` has the area `2πR(b - a)`.
The area of a part of the sphere is `R²` times Mathlib's surface measure (`toSphere`, the cone
measure) of the set of its directions `u`, the points `R u` being the points of the part. -/
theorem equal_crust (R a b : ℝ) (hR : 0 < R) (ha : -R ≤ a) (hab : a < b) (hb : b ≤ R) :
    ENNReal.ofReal (R ^ 2) * (volume : Measure Space).toSphere
        {u : sphere (0 : Space) 1 | a ≤ R * (u : Space) 2 ∧ R * (u : Space) 2 ≤ b}
      = ENNReal.ofReal (2 * π * R * (b - a)) := by
  set c := a / R with hc
  set d := b / R with hd
  have hcd : c < d := div_lt_div_of_pos_right hab hR
  have hc1 : -1 ≤ c := by rw [hc, le_div_iff₀ hR]; linarith
  have hd1 : d ≤ 1 := by rw [hd, div_le_one hR]; exact hb
  have hca : R * c = a := by rw [hc]; field_simp
  have hdb : R * d = b := by rw [hd]; field_simp
  have hS : MeasurableSet
      {u : sphere (0 : Space) 1 | a ≤ R * (u : Space) 2 ∧ R * (u : Space) 2 ≤ b} := by
    have h2 : Continuous fun u : sphere (0 : Space) 1 => R * (u : Space) 2 := by fun_prop
    exact (isClosed_le continuous_const h2).measurableSet.inter
      (isClosed_le h2 continuous_const).measurableSet
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val ''
        {u : sphere (0 : Space) 1 | a ≤ R * (u : Space) 2 ∧ R * (u : Space) 2 ≤ b})
      = (capW c \ {0}) \ capV d := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      have hun : ‖(u : Space)‖ = 1 := by simp
      have hx : ‖t • (u : Space)‖ = t := by
        rw [norm_smul, hun, mul_one, Real.norm_of_nonneg ht.1.le]
      have h2 : (t • (u : Space)) 2 = t * (u : Space) 2 := rfl
      have k1 : c ≤ (u : Space) 2 := by rw [hc, div_le_iff₀ hR, mul_comm]; exact hu.1
      have k2 : (u : Space) 2 ≤ d := by rw [hd, le_div_iff₀ hR, mul_comm]; exact hu.2
      change (t • (u : Space) ∈ capW c \ {0}) ∧ t • (u : Space) ∉ capV d
      refine ⟨⟨⟨by rw [hx]; exact ht.2, ?_⟩, fun h => ?_⟩, fun h => ?_⟩
      · rw [hx, h2, mul_comm]; exact mul_le_mul_of_nonneg_left k1 ht.1.le
      · rw [mem_singleton_iff] at h
        rw [h, norm_zero] at hx
        exact ht.1.ne hx
      · have := h.2
        rw [hx, h2, mul_comm] at this
        exact absurd (lt_of_mul_lt_mul_left this ht.1.le) (not_lt.2 k2)
    · rintro ⟨⟨hx, h0⟩, hnV⟩
      have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
      have k1 : c * ‖x‖ ≤ x 2 := hx.2
      have k2 : x 2 ≤ d * ‖x‖ := le_of_not_gt fun h => hnV ⟨hx.1, h⟩
      have hu : ‖x‖⁻¹ • x ∈ sphere (0 : Space) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h2 : (‖x‖⁻¹ • x) 2 = x 2 / ‖x‖ := by
        rw [div_eq_inv_mul]; rfl
      refine ⟨‖x‖, ⟨hn, hx.1⟩, _, ⟨⟨_, hu⟩, ?_, rfl⟩, ?_⟩
      · change a ≤ R * (‖x‖⁻¹ • x) 2 ∧ R * (‖x‖⁻¹ • x) 2 ≤ b
        rw [h2, ← hca, ← hdb]
        exact ⟨mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).2 k1) hR.le,
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).2 k2) hR.le⟩
      · change ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_inv_smul₀ hn.ne']
  have hsub : capV d ⊆ capW c \ {0} := by
    intro x hx
    refine ⟨capW_anti hcd.le (capV_subset_capW d hx), fun h => ?_⟩
    rw [mem_singleton_iff] at h
    have := hx.2
    simp [h] at this
  rw [Measure.toSphere_apply' _ hS, hcone, finrank_euclideanSpace_fin,
    measure_sdiff hsub (measurable_capV d).nullMeasurableSet
      (by rw [capV_vol (by linarith) hd1]; exact ENNReal.ofReal_ne_top),
    measure_sdiff_null (measure_singleton (0 : Space)), capW_vol hc1 (by linarith),
    capV_vol (by linarith) hd1, ← ENNReal.ofReal_sub _ (by
      unfold capf; nlinarith [pi_pos]), Nat.cast_ofNat,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [← hca, ← hdb]
  unfold capf
  ring

/-! ### The length of a convex border -/

section Border
open Arche.Lessons.IntegralGeometry
open Lines Body SharedA Polygon Perimeter

/-- The border of a polygon has the length `P`. -/
lemma border_polygon (S : Set Plane) (hS : S.Finite)
    (hi : (interior (convexHull ℝ S)).Nonempty) :
    μH[1] (frontier (convexHull ℝ S)) = ENNReal.ofReal (P (convexHull ℝ S)) := by
  have hK := isBody_convexHull hS
  set K := convexHull ℝ S with hKdef
  set T := (finite_sides hS).toFinset with hTdef
  have hT : ∀ F, F ∈ T ↔ F ∈ sides K := fun F => (finite_sides hS).mem_toFinset
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  have hS0 : μH[1] S = 0 := hS.measure_zero _
  have hsub : (⋃ F ∈ T, F) ⊆ frontier K := by
    refine iUnion₂_subset fun F hF x hx => ?_
    have hFs := (hT F).1 hF
    refine ⟨subset_closure (sides_subset hFs hx), fun h => ?_⟩
    obtain ⟨⟨θ, hθ⟩, -⟩ := hFs
    exact notMem_face hK h θ (hθ ▸ hx)
  have hsup : frontier K ⊆ (⋃ F ∈ T, F) ∪ S := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    have hxK : x ∈ K := hK.1.isClosed.frontier_subset hx
    obtain ⟨F, hF, hxF⟩ := exists_side hS hi hxK hx.2 hxS
    exact Or.inl (mem_iUnion₂.2 ⟨F, (hT F).2 hF, hxF⟩)
  have h1 : μH[1] (frontier K) = μH[1] (⋃ F ∈ T, F) := by
    refine le_antisymm ?_ (measure_mono hsub)
    refine (measure_mono hsup).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hS0, add_zero]
  have h2 : μH[1] (⋃ F ∈ T, F) = ∑ F ∈ T, μH[1] F := by
    refine measure_biUnion_finset₀ (fun F hF F' hF' hne => ?_) fun F hF =>
      (isBody_side hK ((hT F).1 hF)).measurableSet.nullMeasurableSet
    refine measure_mono_null (fun x hx => ?_) hS0
    by_contra hxS
    exact hne (side_unique hS ((hT F).1 hF) ((hT F').1 hF') hx.1 hx.2 hxS)
  have h3 : ∀ F ∈ T, μH[1] F = ENNReal.ofReal (diam F) := by
    intro F hF
    obtain ⟨-, x, y, -, rfl⟩ := (hT F).1 hF
    rw [hausdorffMeasure_segment, ← convexHull_pair, convexHull_diam, diam_pair, edist_dist]
  rw [h1, h2, Finset.sum_congr rfl h3, ← ENNReal.ofReal_sum_of_nonneg fun F _ => diam_nonneg,
    ← P_polygon hS hi]

/-- The length of the border grows with the convex set. -/
lemma border_mono {K L : Set Plane} (hK : IsBody K) (hL : IsBody L)
    (hi : (interior K).Nonempty) (hKL : K ⊆ L) :
    μH[1] (frontier K) ≤ μH[1] (frontier L) := by
  have hne : K.Nonempty := hi.mono interior_subset
  have hex : ∀ y : Plane, ∃ p ∈ K, ∀ w ∈ K, ⟪y - p, w - p⟫ ≤ 0 := by
    intro y
    obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.1.isComplete hK.2 y
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hK.2 hp).1 he⟩
  choose q hq hv using hex
  have hlip : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hv x (q y) (hq y)
    have h2 := hv y (q x) (hq x)
    have key : ‖q x - q y‖ ^ 2 ≤ ⟪x - y, q x - q y⟫ := by
      have e : ⟪x - y, q x - q y⟫ - ‖q x - q y‖ ^ 2
          = -⟪x - q x, q y - q x⟫ - ⟪y - q y, q x - q y⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm]
        ring
      linarith
    have h3 := key.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (q x - q y)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · rw [sq] at h3; exact le_of_mul_le_mul_right h3 h
  have hsur : frontier K ⊆ q '' frontier L := by
    intro z hz
    have hzK : z ∈ K := hK.1.isClosed.frontier_subset hz
    obtain ⟨θ, hθ⟩ := exists_face hK hi hzK hz.2
    set f : ℝ → Plane := fun t => z + t • u θ with hf
    have hfc : Continuous f := by fun_prop
    set I := Ici (0 : ℝ) ∩ f ⁻¹' L with hI
    have h0 : (0 : ℝ) ∈ I := ⟨self_mem_Ici, by simpa [hf] using hKL hzK⟩
    have hbdd : BddAbove I := by
      obtain ⟨M, -, hM⟩ := hL.exists_bound
      refine ⟨M + ‖z‖, fun t ht => ?_⟩
      have h1 : ‖t • u θ‖ = t := by
        rw [norm_smul, norm_u, mul_one, Real.norm_of_nonneg ht.1]
      have h2 := norm_le_add_norm_add (t • u θ) z
      rw [add_comm (t • u θ) z] at h2
      have h3 := hM _ ht.2
      linarith
    have hIc : IsClosed I := isClosed_Ici.inter (hL.1.isClosed.preimage hfc)
    have hs := hIc.csSup_mem ⟨0, h0⟩ hbdd
    set t := sSup I with ht
    have hfr : f t ∈ frontier L := by
      refine ⟨subset_closure hs.2, fun hint => ?_⟩
      have hn := hfc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
      have : t + ε / 2 ∈ I := by
        refine ⟨mem_Ici.2 (add_nonneg (mem_Ici.1 hs.1) (by positivity)),
          interior_subset (s := L) (hb (?_ : t + ε / 2 ∈ ball t ε))⟩
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
      linarith [le_csSup hbdd this]
    refine ⟨f t, hfr, ?_⟩
    have h1 := hv (f t) z hzK
    have h2 : ⟪q (f t) - z, u θ⟫ ≤ 0 := by
      have := inner_le_h hK (hq (f t)) θ
      rw [← hθ.2] at this
      rw [inner_sub_left]; linarith
    have h3 : ‖q (f t) - z‖ ^ 2 ≤ 0 := by
      have e : ⟪f t - q (f t), z - q (f t)⟫
          = ‖q (f t) - z‖ ^ 2 - t * ⟪q (f t) - z, u θ⟫ := by
        have : f t - q (f t) = t • u θ - (q (f t) - z) := by simp only [hf]; abel
        rw [this, ← neg_sub (q (f t)) z, inner_neg_right, inner_sub_left,
          real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm (u θ)]
        ring
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t from hs.1) h2
      linarith
    have : ‖q (f t) - z‖ = 0 := by nlinarith [norm_nonneg (q (f t) - z)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  refine (measure_mono hsur).trans ?_
  simpa using hlip.hausdorffMeasure_image_le (d := 1) zero_le_one (frontier L)

lemma border_origin {K : Set Plane} (hK : IsBody K) (h0 : (0 : Plane) ∈ interior K) :
    μH[1] (frontier K) = ENNReal.ofReal (P K) := by
  have hi : (interior K).Nonempty := ⟨0, h0⟩
  have hKn : K.Nonempty := hi.mono interior_subset
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (mem_interior_iff_mem_nhds.1 h0)
  have key : ∀ c ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal c * μH[1] (frontier K) ≤ ENNReal.ofReal (P K) ∧
      ENNReal.ofReal c * ENNReal.ofReal (P K) ≤ μH[1] (frontier K) := by
    intro c hc
    set δ := (1 - c) * ρ with hδ
    have hδ0 : 0 < δ := mul_pos (by linarith [hc.2]) hρ
    have hδρ : δ < ρ := by
      have := mul_pos hc.1 hρ
      rw [hδ]; linarith
    obtain ⟨S, hSK, hS, hcov⟩ := finite_cover_balls_of_compact hK.1 hδ0
    set Q := convexHull ℝ S with hQdef
    have hQ := isBody_convexHull hS
    have hQK : Q ⊆ K := convexHull_min hSK hK.2
    have hKQ : K ⊆ Q + closedBall 0 δ := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      refine ⟨y, subset_convexHull ℝ S hy, x - y, ?_, add_sub_cancel y x⟩
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hxy).le
    have hQn : Q.Nonempty := by
      obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hKn.choose_spec)
      exact ⟨y, subset_convexHull ℝ S hy⟩
    have hcQ : c • K ⊆ Q := by
      have e : 1 - δ / ρ = c := by rw [hδ]; field_simp; ring
      rw [← e]
      exact smul_subset hK hQ hQn hδ0.le hδρ hball hKQ
    have hci : (interior (c • K)).Nonempty := by
      rw [interior_smul₀ hc.1.ne']
      exact hi.smul_set
    have hQi : (interior Q).Nonempty := hci.mono (interior_mono hcQ)
    have hfr : μH[1] (frontier (c • K)) = ENNReal.ofReal c * μH[1] (frontier K) := by
      have e : frontier (c • K) = c • frontier K := by
        have := (Homeomorph.smulOfNeZero (α := Plane) c hc.1.ne').image_frontier K
        exact this.symm
      rw [e, Measure.hausdorffMeasure_smul₀ zero_le_one hc.1.ne', NNReal.rpow_one,
        ENNReal.smul_def, smul_eq_mul]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hc.1.le]
    have hPQ := border_polygon S hS hQi
    constructor
    · rw [← hfr]
      refine (border_mono (hK.smul c) hQ hci hcQ).trans (hPQ.le.trans ?_)
      exact ENNReal.ofReal_le_ofReal (P_mono hQ hK hQn hQK)
    · rw [← ENNReal.ofReal_mul hc.1.le, ← P_smul hK hKn hc.1.le]
      refine (ENNReal.ofReal_le_ofReal (P_mono (hK.smul c) hQ hKn.smul_set hcQ)).trans ?_
      rw [← hPQ]
      exact border_mono hQ hK hQi hQK
  have hlim : ∀ X : ℝ≥0∞, Tendsto (fun c => ENNReal.ofReal c * X) (𝓝[<] 1) (𝓝 X) := by
    intro X
    have h1 : Tendsto (fun c => ENNReal.ofReal c) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  exact le_antisymm
    (le_of_tendsto (hlim _) (hev.mono fun c hc => (key c hc).1))
    (le_of_tendsto (hlim _) (hev.mono fun c hc => (key c hc).2))

/-- The length of the border of a compact convex set of the plane with interior points is its
perimeter `P`, the integral of the width over the directions `0 ≤ θ < π`. -/
theorem border_length {K : Set Plane} (hK : IsBody K) (hi : (interior K).Nonempty) :
    μH[1] (frontier K) = ENNReal.ofReal (P K) := by
  obtain ⟨z, hz⟩ := hi
  set e := Homeomorph.addRight (-z) with he
  set K' := e '' K with hK'
  have hadd : K' = K + {-z} := by
    rw [add_singleton]; rfl
  have hKn : K.Nonempty := ⟨z, interior_subset hz⟩
  have hb : IsBody K' := by rw [hadd]; exact hK.add (isBody_singleton _)
  have h0 : (0 : Plane) ∈ interior K' := by
    rw [hK', ← e.image_interior]
    exact ⟨z, hz, by simp [he]⟩
  have hP : P K' = P K := by
    rw [hadd]
    unfold P
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hs : ∀ φ, h ({-z} : Set Plane) φ = ⟪-z, u φ⟫ := fun φ => by simp [h]
    unfold w
    rw [h_add hK (isBody_singleton _) hKn (singleton_nonempty _),
      h_add hK (isBody_singleton _) hKn (singleton_nonempty _), hs, hs, u_add_pi, inner_neg_right]
    ring
  have hF : μH[1] (frontier K') = μH[1] (frontier K) := by
    rw [hK', ← e.image_frontier]
    exact (IsometryEquiv.addRight (-z)).hausdorffMeasure_image 1 (frontier K)
  rw [← hF, ← hP]
  exact border_origin hb h0

/-- `line-inside`: for compact convex `K ⊆ L` with interior points the measures of the lines that
meet them are in the ratio of the lengths of their borders, for every measure `ν ≠ 0` on the lines
that is invariant under motions and finite on the lines meeting a disc. The measure `μ` (`dp dθ`,
`Arche.Lessons.IntegralGeometry.Lines`) is such a measure. Length is the one-dimensional Hausdorff
measure. -/
theorem line_inside (K L : Set Plane) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hLc : IsCompact L) (hLv : Convex ℝ L) (hKi : (interior K).Nonempty)
    (hLi : (interior L).Nonempty) (_hKL : K ⊆ L) :
    (LineMeasure.Invariant μ ∧ LineMeasure.FiniteOnDiscs μ ∧ μ ≠ 0) ∧
    ∀ ν : Measure Line, LineMeasure.Invariant ν → LineMeasure.FiniteOnDiscs ν → ν ≠ 0 →
      ν (meets K) / ν (meets L) = μH[1] (frontier K) / μH[1] (frontier L) := by
  have hK : IsBody K := ⟨hKc, hKv⟩
  have hL : IsBody L := ⟨hLc, hLv⟩
  have hμ : μ (meets K) / μ (meets L) = μH[1] (frontier K) / μH[1] (frontier L) := by
    rw [μ_meets hK (hKi.mono interior_subset), μ_meets hL (hLi.mono interior_subset),
      border_length hK hKi, border_length hL hLi]
  refine ⟨⟨fun ψ a _ hS => LineMeasure.μ_act hS ψ a, fun x r => ?_, fun h => ?_⟩,
    fun ν hν hf hν0 => ?_⟩
  · change μ (meets (closedBall x r)) < ∞
    rcases lt_or_ge r 0 with hr | hr
    · simp [meets, closedBall_eq_empty.2 hr]
    · rw [μ_meets ⟨isCompact_closedBall x r, convex_closedBall x r⟩ (nonempty_closedBall.2 hr)]
      exact ENNReal.ofReal_lt_top
  · have := LineMeasure.μ_univ
    simp [h] at this
  · obtain ⟨c, hc⟩ := LineMeasure.eq_smul_μ hν hf
    have hc0 : c ≠ 0 := fun h => hν0 (by rw [hc, h, zero_smul])
    rw [hc, _root_.smul_apply, _root_.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul,
      ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top]
    exact hμ

/-- `constant-width`: a compact convex set of the plane whose width `max ⟪x, u⟫ - min ⟪x, u⟫` is
`w > 0` in every direction has a border of length `π w`. -/
theorem constant_width (K : Set Plane) (hKc : IsCompact K) (hKv : Convex ℝ K) (wd : ℝ)
    (hw : 0 < wd) (hwid : ∀ v : Plane, ‖v‖ = 1 →
      sSup ((fun x => ⟪x, v⟫) '' K) - sInf ((fun x => ⟪x, v⟫) '' K) = wd) :
    μH[1] (frontier K) = ENNReal.ofReal (π * wd) := by
  have hK : IsBody K := ⟨hKc, hKv⟩
  have hKn : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · have := hwid (u 0) (norm_u 0)
      simp [h0] at this
      linarith
    · exact h0
  have hwθ : ∀ θ, w K θ = wd := by
    intro θ
    have := hwid (u θ) (norm_u θ)
    rw [image_inner hK hKn, csSup_Icc, csInf_Icc] at this
    · unfold w; linarith
    all_goals
      have h1 := inner_le_h hK hKn.choose_spec θ
      have h2 := h_add_pi hK hKn.choose_spec θ
      linarith
  have hi : (interior K).Nonempty := by
    rw [hKv.interior_nonempty_iff_affineSpan_eq_top]
    by_contra hne
    have hdir : vectorSpan ℝ K ≠ ⊤ := by
      intro h
      refine hne ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty ℝ).2 hKn)).1 ?_)
      rw [direction_affineSpan, h]
    have hbot : (vectorSpan ℝ K)ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    set v := ‖n‖⁻¹ • n with hv
    have hvn : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn0)]
    obtain ⟨x0, hx0⟩ := hKn
    have hconst : (fun x => ⟪x, v⟫) '' K = {⟪x0, v⟫} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨x0, hx0, rfl⟩)
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ⟪x - x0, n⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (vsub_mem_vectorSpan ℝ hx hx0) hn
      have h2 : ⟪x - x0, v⟫ = 0 := by rw [hv, real_inner_smul_right, h1, mul_zero]
      rw [inner_sub_left, sub_eq_zero] at h2
      exact h2
    have := hwid v hvn
    rw [hconst, csSup_singleton, csInf_singleton, sub_self] at this
    linarith
  rw [border_length hK hi]
  congr 1
  unfold P
  simp_rw [hwθ]
  simp

end Border

end Arche.Lessons.Claims.Integral2
