import Arche.Lessons.Univalent.Defs
import Arche.Lessons.Univalent.SharedA

/-! ana.univalent.area: the area theorem, without a discussion of curves. -/

open Set Metric Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Real ENNReal
noncomputable section
namespace Arche.Lessons.Univalent.Area

open Arche.Lessons.Univalent.Defs Arche.Lessons.ComplexAnalysis Arche.Lessons.Univalent.SharedA

variable {ψ : ℂ → ℂ} {w z : ℂ} {s r : ℝ} {E : Set ℂ}

/-- A point outside a closed convex set in the plane is separated from it by a rotation:
`Re (c (u - w)) > 0` for all `u` in the set. -/
lemma separate (cl : IsClosed E) (cv : Convex ℝ E) (hw : w ∉ E) :
    ∃ c : ℂ, ∀ u ∈ E, 0 < (c * (u - w)).re := by
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point cv cl hw
  refine ⟨-(f 1 - f I * I), fun v hv => ?_⟩
  have key (x : ℂ) : f x = ((f 1 - f I * I) * x).re := by
    have : x = x.re • (1:ℂ) + x.im • I := by simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [neg_mul, neg_re, ← key, map_sub]
  linarith [h1 v hv]

/-- The mean value argument: a holomorphic function that vanishes at the centre cannot have
a positive real part on a circle. -/
lemma mean_zero {h : ℂ → ℂ} {U : Set ℂ} (oU : IsOpen U) (dh : DifferentiableOn ℂ h U)
    (hs : 0 < s) (hU : closedBall (0:ℂ) s ⊆ U) (h0 : h 0 = 0)
    (pos : ∀ z : ℂ, ‖z‖ = s → 0 < (h z).re) : False := by
  have mean := (CauchyFormula.cauchyFormula oU dh hs hU).2.2
  rw [h0] at mean
  have int0 : ∫ t in (0:ℝ)..2*π, h (circleMap 0 s t) = 0 := by
    have : (2 * (π:ℂ))⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
    exact (mul_eq_zero.mp mean.symm).resolve_left this
  have ch : Continuous fun t : ℝ => h (circleMap 0 s t) := by
    refine dh.continuousOn.comp_continuous (continuous_circleMap 0 s) fun t => hU ?_
    exact circleMap_mem_closedBall 0 hs.le t
  have ip : 0 < ∫ t in (0:ℝ)..2*π, (h (circleMap 0 s t)).re :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_re.comp ch).intervalIntegrable _ _)
      (fun t _ => pos _ (by simp [abs_of_pos hs])) Real.two_pi_pos
  have : ∫ t in (0:ℝ)..2*π, (h (circleMap 0 s t)).re =
      (∫ t in (0:ℝ)..2*π, h (circleMap 0 s t)).re :=
    reCLM.intervalIntegral_comp_comm (ch.intervalIntegrable _ _)
  rw [this, int0] at ip
  simp at ip

/-- Step 1. Every point outside a closed convex set around the image of a circle is a value
inside the circle. -/
lemma attained (dψ : DifferentiableOn ℂ ψ D) (hs : 0 < s) (s1 : s < 1)
    (cl : IsClosed E) (cv : Convex ℝ E) (sub : ∀ z : ℂ, ‖z‖ = s → z⁻¹ + ψ z ∈ E)
    (hw : w ∉ E) : ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < s ∧ z⁻¹ + ψ z = w := by
  by_contra! no
  -- the denominator of `h = 1/(g-w) = z/(1+z(ψ z - w))`, which has no pole at `0`
  let den := fun z => 1 + z * (ψ z - w)
  have fact {z : ℂ} (nz : z ≠ 0) : den z = z * (z⁻¹ + ψ z - w) := by simp only [den]; field_simp; ring
  have cd : DifferentiableOn ℂ den D :=
    (differentiableOn_id.mul (dψ.sub_const w)).const_add 1
  let U := D ∩ den ⁻¹' {0}ᶜ
  have oU : IsOpen U := cd.continuousOn.isOpen_inter_preimage open_D isOpen_compl_singleton
  have hU : closedBall (0:ℂ) s ⊆ U := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨mem_D.mpr (hz.trans_lt s1), ?_⟩
    change den z ≠ 0
    rcases eq_or_ne z 0 with rfl | nz
    · simp [den]
    rw [fact nz]
    refine mul_ne_zero nz (sub_ne_zero.mpr ?_)
    rcases hz.lt_or_eq with lt | eq
    · exact no z (norm_pos_iff.mpr nz) lt
    · exact fun e => hw (e ▸ sub z eq)
  obtain ⟨c, hc⟩ := separate cl cv hw
  have dh : DifferentiableOn ℂ (fun z => z / den z / c) U := by
    intro z hz
    have d1 : DifferentiableAt ℂ den z := cd.differentiableAt (nhds_D hz.1)
    exact ((differentiableAt_fun_id.fun_div d1 hz.2).div_const c).differentiableWithinAt
  refine mean_zero oU dh hs hU (by simp) fun z nz => ?_
  have z0 : z ≠ 0 := norm_pos_iff.mp (nz ▸ hs)
  have hp := hc _ (sub z nz)
  have : z / den z / c = (c * (z⁻¹ + ψ z - w))⁻¹ := by
    rw [fact z0, mul_inv, div_eq_mul_inv z, mul_inv, ← mul_assoc, mul_inv_cancel₀ z0, one_mul,
      div_eq_mul_inv, mul_comm]
  rw [this, inv_re]
  exact div_pos hp (normSq_pos.mpr fun e => by simp [e] at hp)

/-- The real linear map `u ↦ u + m ū`. -/
def oval (m : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + (ContinuousLinearMap.mul ℝ ℂ m).comp (conjCLE : ℂ →L[ℝ] ℂ)

lemma oval_apply (m u : ℂ) : oval m u = u + m * conj u := by simp [oval]

lemma oval_det (m : ℂ) : LinearMap.det (oval m : ℂ →ₗ[ℝ] ℂ) = 1 - ‖m‖^2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI, ContinuousLinearMap.coe_coe, oval_apply]
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

lemma oval_lower {m : ℂ} (hm : ‖m‖ ≤ 1/2) (u : ℂ) : ‖u‖ / 2 ≤ ‖oval m u‖ := by
  rw [oval_apply]
  have h1 := norm_sub_norm_le u (-(m * conj u))
  rw [sub_neg_eq_add, norm_neg, norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg u]

lemma oval_surj {m : ℂ} (hm : ‖m‖ ≤ 1/2) : Function.Surjective (oval m) := by
  have inj : Function.Injective (oval m : ℂ →ₗ[ℝ] ℂ) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have := oval_lower hm u
    rw [show oval m u = 0 from hu, norm_zero] at this
    exact norm_le_zero_iff.mp (by linarith)
  exact LinearMap.injective_iff_surjective.mp inj

/-- Step 2. The image of a small circle lies in a filled ellipse with a known area. -/
lemma ellipse (dψ : DifferentiableOn ℂ ψ D) (ψ0 : ψ 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∃ E : Set ℂ, IsClosed E ∧ Convex ℝ E ∧ (∀ z : ℂ, ‖z‖ = s → z⁻¹ + ψ z ∈ E) ∧
        volume E = ENNReal.ofReal (π * (1/s + C*s^2)^2 * (1 - ‖coeff ψ 1‖^2 * s^4)) := by
  obtain ⟨q, dq, eq, q0, -⟩ := quotient dψ
  obtain ⟨p, dp, ep, -, -⟩ := quotient dq
  rw [← coeff_one] at q0
  set β := coeff ψ 1
  have expand (z) : ψ z = β * z + z^2 * p z := by rw [eq z, ep z, ψ0, q0]; ring
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    (dp.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have bp : 0 < 2 * (‖β‖ + 1) := by positivity
  refine ⟨2*M, by positivity, min (1/2) (1 / (2 * (‖β‖ + 1))), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun s hs hle => ?_⟩
  have s2 : s ≤ 1/2 := hle.trans (min_le_left _ _)
  have sβ : ‖β‖ * s^2 ≤ 1/2 := by
    have h := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ bp] at h
    have a1 : ‖β‖ * s^2 ≤ ‖β‖ * s :=
      mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
    nlinarith [norm_nonneg β]
  let m : ℂ := β * (s:ℂ)^2
  have nm : ‖m‖ = ‖β‖ * s^2 := by simp [m]
  have hm : ‖m‖ ≤ 1/2 := nm ▸ sβ
  have R0 : 0 ≤ 1/s + 2*M*s^2 := by positivity
  refine ⟨oval m '' closedBall 0 (1/s + 2*M*s^2),
    ((isCompact_closedBall _ _).image (oval m).continuous).isClosed,
    (convex_closedBall _ _).linear_image (oval m : ℂ →ₗ[ℝ] ℂ), ?_, ?_⟩
  · intro z hz
    have z0 : z ≠ 0 := norm_pos_iff.mp (hz ▸ hs)
    obtain ⟨e, he⟩ := oval_surj hm (z^2 * p z)
    have ne : ‖e‖ ≤ 2*M*s^2 := by
      have h1 := oval_lower hm e
      rw [he, norm_mul, norm_pow, hz] at h1
      have h2 := hM z (by rw [mem_closedBall_zero_iff, hz]; exact s2)
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]
    refine ⟨z⁻¹ + e, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_inv, hz, one_div]
      linarith
    · have cz : conj z⁻¹ * (s:ℂ)^2 = z := by
        have := Complex.mul_conj z
        rw [normSq_eq_norm_sq, hz] at this
        push_cast at this
        rw [← this, map_inv₀]
        have : conj z ≠ 0 := by simpa using z0
        field_simp
      rw [map_add, he, oval_apply, expand]
      simp only [m]
      linear_combination β * cz
  · rw [Measure.addHaar_image_continuousLinearMap, oval_det, Complex.volume_closedBall, nm]
    have pos : 0 ≤ 1 - (‖β‖ * s^2)^2 := by nlinarith [mul_nonneg (norm_nonneg β) (sq_nonneg s)]
    rw [abs_of_nonneg pos, ← ENNReal.ofReal_pow R0, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul pos]
    congr 1
    ring

/-- The coefficients and exponents of the derivative `-z⁻² + ∑ n bₙ zⁿ⁻¹`. -/
def co (b : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then -1 else n * b n
def ex (n : ℕ) : ℤ := if n = 0 then -2 else n - 1

lemma ex_inj : Function.Injective ex := by
  intro a b h
  simp only [ex] at h
  split_ifs at h <;> omega

lemma ex_ne (n : ℕ) : ex n ≠ -1 := by simp only [ex]; split_ifs <;> omega

lemma pole_deriv (dψ : DifferentiableOn ℂ ψ D) (hz : z ∈ D) (nz : z ≠ 0) :
    DifferentiableAt ℂ (fun z => z⁻¹ + ψ z) z ∧
    HasSum (fun n => co (coeff ψ) n * z^(ex n)) (deriv (fun z => z⁻¹ + ψ z) z) := by
  have H := (hasDerivAt_inv nz).fun_add (dψ.differentiableAt (nhds_D hz)).hasDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.deriv, ← hasSum_nat_add_iff' 1]
  have K := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv dψ hz)
  have e : -(z^2)⁻¹ + deriv ψ z - ∑ i ∈ Finset.range 1, co (coeff ψ) i * z^(ex i) =
      deriv ψ z - ∑ i ∈ Finset.range 1, coeff ψ i * (i * z^(i-1)) := by
    simp [co, ex, zpow_neg]
  rw [e]
  refine K.congr_fun fun n => ?_
  simp [co, ex]
  ring

/-- The area of the image of a ring, by the change of variables and the orthogonality of
the powers. -/
lemma ring_area (dψ : DifferentiableOn ℂ ψ D)
    (inj : InjOn (fun z => z⁻¹ + ψ z) (D \ {0})) (hs : 0 < s) (hsr : s < r) (r1 : r < 1) :
    volume ((fun z => z⁻¹ + ψ z) '' ring s r) =
      ∑' n, ENNReal.ofReal (π * ‖co (coeff ψ) n‖^2 *
        (r^(2*(ex n+1)) - s^(2*(ex n+1))) / (ex n + 1)) := by
  have sub : ring s r ⊆ D \ {0} := fun z hz =>
    ⟨mem_D.mpr (hz.2.trans r1), norm_pos_iff.mp (hs.trans hz.1)⟩
  rw [area_formula
    (fun z hz => (pole_deriv dψ (sub hz).1 (sub hz).2).1)
    (ring_open s r).measurableSet (inj.mono sub)]
  exact ring_integral hs hsr.le (measurable_deriv _) ex_inj ex_ne
    fun z hz => (pole_deriv dψ (sub hz).1 (sub hz).2).2

/-- The summand of index `n+1` in the area. -/
lemma area_term (b : ℕ → ℂ) (s r : ℝ) (n : ℕ) : Real.pi * ‖((n+1 : ℕ):ℂ) * b (n+1)‖^2 *
    (r^(2*(ex (n+1)+1)) - s^(2*(ex (n+1)+1))) / (ex (n+1) + 1) =
    Real.pi * ((n+1) * ‖b (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1)))) := by
  have h1 : ((ex (n+1) : ℤ) : ℝ) + 1 = n + 1 := by simp [ex]
  have h2 : 2 * (ex (n+1) + 1) = ((2*(n+1) : ℕ) : ℤ) := by simp [ex]
  rw [h1, h2, zpow_natCast, zpow_natCast, norm_mul, Complex.norm_natCast]
  have : (n:ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Step 3. Compare the two areas. The sum is taken up to an arbitrary index. -/
lemma twoAreas (dψ : DifferentiableOn ℂ ψ D)
    (inj : InjOn (fun z => z⁻¹ + ψ z) (D \ {0})) (hs : 0 < s) (hsr : s < r) (r1 : r < 1)
    (cl : IsClosed E) (cv : Convex ℝ E) (sub : ∀ z : ℂ, ‖z‖ = s → z⁻¹ + ψ z ∈ E) {C : ℝ}
    (vol : volume E = ENNReal.ofReal (π * (1/s + C*s^2)^2 * (1 - ‖coeff ψ 1‖^2 * s^4))) (N : ℕ) :
    π * (1/s^2 - 1/r^2) + π * ∑ n ∈ Finset.range N,
      (n+1) * ‖coeff ψ (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1))) ≤ π * (1/s + C*s^2)^2 := by
  have inside : (fun z => z⁻¹ + ψ z) '' ring s r ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra out
    obtain ⟨x, x0, xs, e⟩ := attained dψ hs (hsr.trans r1) cl cv sub out
    have := inj ⟨mem_D.mpr (xs.trans (hsr.trans r1)), norm_pos_iff.mp x0⟩
      ⟨mem_D.mpr (hz.2.trans r1), norm_pos_iff.mp (hs.trans hz.1)⟩ e
    rw [this] at xs
    exact absurd hz.1 (not_lt.mpr xs.le)
  have le := measure_mono (μ := volume) inside
  rw [ring_area dψ inj hs hsr r1, vol] at le
  have rp := hs.trans hsr
  have pw (n : ℕ) : s^(2*(n+1)) ≤ r^(2*(n+1)) := pow_le_pow_left₀ hs.le hsr.le _
  have inv : 1/r^2 ≤ 1/s^2 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hs.le hsr.le _)
  have term0 : π * ‖co (coeff ψ) 0‖^2 * (r^(2*(ex 0+1)) - s^(2*(ex 0+1))) / (ex 0 + 1) =
      π * (1/s^2 - 1/r^2) := by
    have h1 : ((ex 0 : ℤ) : ℝ) + 1 = -1 := by norm_num [ex]
    have h2 : 2 * (ex 0 + 1) = -(2:ℤ) := by simp [ex]
    have h3 (x : ℝ) : x^(-(2:ℤ)) = 1/x^2 := by rw [zpow_neg, one_div]; norm_cast
    have h4 : ‖co (coeff ψ) 0‖ = 1 := by simp [co]
    rw [h1, h2, h3, h3, h4]
    ring
  have terms (n : ℕ) : π * ‖co (coeff ψ) (n+1)‖^2 *
      (r^(2*(ex (n+1)+1)) - s^(2*(ex (n+1)+1))) / (ex (n+1) + 1) =
      π * ((n+1) * ‖coeff ψ (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1)))) := by
    rw [← area_term (coeff ψ) s r n]; simp [co]
  have fin := (sum_le_tsum (Finset.range (N+1))).trans le
  rw [Finset.sum_range_succ', term0] at fin
  simp_rw [terms] at fin
  have nn (n : ℕ) : 0 ≤ π * ((n+1) * ‖coeff ψ (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1)))) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (by positivity) (sub_nonneg.mpr (pw n)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => nn n, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun n _ => nn n) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr inv)),
    ← Finset.mul_sum] at fin
  have T : 0 ≤ π * (1/s + C*s^2)^2 := by positivity
  have fin' := fin.trans (ENNReal.ofReal_le_ofReal (q := π * (1/s + C*s^2)^2) (by
    refine mul_le_of_le_one_right T ?_
    nlinarith [mul_nonneg (sq_nonneg ‖coeff ψ 1‖) (pow_nonneg hs.le 4)]))
  rw [ENNReal.ofReal_le_ofReal_iff T] at fin'
  linarith

/-- Step 4, the partial sums. Let `s → 0`, then `r → 1`. -/
lemma partialSums (dψ : DifferentiableOn ℂ ψ D) (ψ0 : ψ 0 = 0)
    (inj : InjOn (fun z => z⁻¹ + ψ z) (D \ {0})) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n+1) * ‖coeff ψ (n+1)‖^2 ≤ 1 := by
  obtain ⟨C, C0, s₀, h0, h1, H⟩ := ellipse dψ ψ0
  have first (r : ℝ) (rp : 0 < r) (r1 : r < 1) : ∑ n ∈ Finset.range N,
      (n+1) * ‖coeff ψ (n+1)‖^2 * r^(2*(n+1)) ≤ 1/r^2 := by
    have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), ∑ n ∈ Finset.range N,
        (n+1) * ‖coeff ψ (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1))) ≤
        1/r^2 + 2*C*s + C^2*s^4 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min h0 rp)] with s hs
      obtain ⟨E, cl, cv, sub, vol⟩ := H s hs.1 (hs.2.le.trans (min_le_left _ _))
      have T := twoAreas dψ inj hs.1 (hs.2.trans_le (min_le_right _ _)) r1 cl cv sub vol N
      rw [← mul_add] at T
      have T := le_of_mul_le_mul_left T Real.pi_pos
      have e : (1/s + C*s^2)^2 = 1/s^2 + 2*C*s + C^2*s^4 := by
        have := hs.1.ne'
        field_simp
        ring
      rw [e] at T
      linarith
    have c1 : Continuous fun s : ℝ => ∑ n ∈ Finset.range N,
        (n+1) * ‖coeff ψ (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1))) := by fun_prop
    have c2 : Continuous fun s : ℝ => 1/r^2 + 2*C*s + C^2*s^4 := by fun_prop
    have := le_of_tendsto_of_tendsto (c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (c2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ev
    simpa using this
  have c1 : Continuous fun r : ℝ => ∑ n ∈ Finset.range N,
      (n+1) * ‖coeff ψ (n+1)‖^2 * r^(2*(n+1)) := by fun_prop
  have c2 : ContinuousAt (fun r : ℝ => 1/r^2) 1 := 
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 one_ne_zero)
  have := le_of_tendsto_of_tendsto (c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (c2.tendsto.mono_left nhdsWithin_le_nhds) (show ∀ᶠ r in 𝓝[<] (1:ℝ), _ from by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using first r hr.1 hr.2)
  simpa using this

/-- ana.univalent.area.proof. The area theorem: summability, the bound `1`, the bound for `b₁`
and the case of equality. The hypothesis says that `g(z) - 1/z` is the sum of a power series
on the punctured disc. -/
theorem area {g : ℂ → ℂ} {b : ℕ → ℂ} (inj : InjOn g (D \ {0}))
    (h : ∀ z ∈ D, z ≠ 0 → HasSum (fun n => b n * z^n) (g z - 1/z)) :
    (Summable fun n : ℕ => n * ‖b n‖^2) ∧ ∑' n : ℕ, n * ‖b n‖^2 ≤ 1 ∧ ‖b 1‖ ≤ 1 ∧
    (‖b 1‖ = 1 → ∀ z ∈ D, z ≠ 0 → g z = 1/z + b 0 + b 1 * z) := by
  -- the reduction to `b₀ = 0`
  let ψ := fun z => if z = 0 then 0 else g z - 1/z - b 0
  let β := fun n => if n = 0 then 0 else b n
  have S : ∀ z ∈ ball (0:ℂ) 1, HasSum (fun n => β n * z^n) (ψ z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | nz
    · have : HasSum (fun _ : ℕ => (0:ℂ)) 0 := hasSum_zero
      convert this using 1
      · funext n
        cases n <;> simp [β]
      · simp [ψ]
    · have := (h z hz nz).sub (hasSum_ite_eq 0 (b 0))
      simp only [ψ, nz, ite_false]
      refine this.congr_fun fun n => ?_
      cases n <;> simp [β]
  have dψ : DifferentiableOn ℂ ψ D := fun z hz =>
    ((PowerSeries.onDomain (Analytic.roomBall 0 1) zero_mem
      (a := β) (f := ψ) (fun z hz => by simpa using S z hz)).1 z hz).2.differentiableWithinAt
  have cψ (n) : coeff ψ (n+1) = b (n+1) := by rw [coeff_unique one_pos S]; simp [β]
  have inj' : InjOn (fun z => z⁻¹ + ψ z) (D \ {0}) := by
    have : EqOn (fun z => g z - b 0) (fun z => z⁻¹ + ψ z) (D \ {0}) := by
      intro z hz
      have nz : z ≠ 0 := hz.2
      simp only [ψ, nz, ite_false]; ring
    exact InjOn.congr (fun x hx y hy e => inj hx hy (sub_left_inj.mp e)) this
  have P (N : ℕ) := partialSums dψ (by simp [ψ]) inj' N
  simp_rw [cψ] at P
  have nn (n : ℕ) : 0 ≤ (n:ℝ) * ‖b n‖^2 := by positivity
  have Q (N : ℕ) : ∑ n ∈ Finset.range N, (n:ℝ) * ‖b n‖^2 ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono N.le_succ) fun n _ _ => nn n).trans ?_
    rw [Finset.sum_range_succ']
    simpa using P N
  have sm : Summable fun n : ℕ => (n:ℝ) * ‖b n‖^2 := summable_of_sum_range_le nn Q
  have b1 : ‖b 1‖ ≤ 1 := by
    have := P 1
    simp at this
    nlinarith [norm_nonneg (b 1)]
  refine ⟨sm, sm.tsum_le_of_sum_range_le Q, b1, fun eq z hz nz => ?_⟩
  have rest (n : ℕ) : b (n+2) = 0 := by
    have t := (sm.sum_le_tsum {1, n+2} fun n _ => nn n).trans (sm.tsum_le_of_sum_range_le Q)
    rw [Finset.sum_pair (by omega), eq] at t
    have : ((n+2 : ℕ):ℝ) * ‖b (n+2)‖^2 ≤ 0 := by push_cast at t ⊢; linarith
    have p : (0:ℝ) < ((n+2 : ℕ):ℝ) := by positivity
    have : ‖b (n+2)‖^2 ≤ 0 := by
      by_contra! q
      nlinarith [mul_pos p q]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
  have F : HasSum (fun n => b n * z^n) (∑ n ∈ Finset.range 2, b n * z^n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (by simpa using hn) : 2 ≤ n)
      rw [add_comm 2 k, rest k, zero_mul]
  have := (h z hz nz).unique F
  simp [Finset.sum_range_succ] at this ⊢
  linear_combination this

end Arche.Lessons.Univalent.Area
