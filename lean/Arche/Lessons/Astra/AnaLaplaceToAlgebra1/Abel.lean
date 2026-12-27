import Mathlib

open Set MeasureTheory Real Filter
open scoped Topology

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Abel

noncomputable section

def q (x : ℝ) := (√x)⁻¹

def A (f : ℝ → ℝ) (h : ℝ) := ∫ v in Ioc 0 h, f v * q (h-v)

def Admissible (H : ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f (Ioc 0 H) ∧ IntegrableOn f (Ioc 0 H)

lemma q_nonneg (t : ℝ) : 0 ≤ q t := inv_nonneg.mpr (sqrt_nonneg _)

lemma q_zero {t : ℝ} (ht : t ≤ 0) : q t = 0 := by simp [q, sqrt_eq_zero_of_nonpos ht]

lemma q_meas : Measurable q := by unfold q; fun_prop

/-- The shifted form of the sine-squared substitution on the inner interval. -/
theorem roots {v y : ℝ} (h : v < y) :
    (∫ r in Ioc v y, q (r-v) * q (y-r)) = π := by
  let f := fun θ => v + (y-v) * sin θ ^ 2
  let d := fun θ => 2 * (y-v) * sin θ * cos θ
  have hd (θ : ℝ) (_ : θ ∈ Ioo 0 (π/2)) : HasDerivAt f (d θ) θ := by
    convert (((hasDerivAt_sin θ).pow 2).const_mul (y-v)).const_add v using 1
    unfold d
    ring
  have hs (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) : 0 < sin θ ∧ 0 < cos θ :=
    ⟨sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos]),
      cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos], hθ.2⟩⟩
  have ht := sub_pos.mpr h
  have hn (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) : 0 ≤ d θ := by
    obtain ⟨a,b⟩ := hs θ hθ
    unfold d; positivity
  have hh := integral_Icc_deriv_smul_of_deriv_nonneg (g := fun r => q (r-v) * q (y-r))
    (by unfold f; fun_prop : ContinuousOn f (Icc 0 (π/2))) hd hn (by positivity)
  have h0 : f 0 = v := by simp [f]
  have h1 : f (π/2) = y := by simp [f]
  rw [h0,h1, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hh
  rw [integral_Ioc_eq_integral_Ioo, ← hh]
  calc
    _ = ∫ _ in Ioo 0 (π/2), (2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      obtain ⟨a,b⟩ := hs θ hθ
      have he : y - f θ = (y-v) * cos θ ^ 2 := by
        unfold f; rw [show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]; ring
      dsimp only
      rw [smul_eq_mul, he, show f θ - v = (y-v) * sin θ ^ 2 by unfold f; ring]
      simp only [d,q,sqrt_mul ht.le, sqrt_sq a.le, sqrt_sq b.le]
      have hrt := sqrt_pos_of_pos ht
      field_simp
      ring_nf
      simp [sq_sqrt ht.le]
    _ = π := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by positivity), smul_eq_mul]
      ring

theorem s1 {t : ℝ} (ht : 0 < t) : A q t = π := by simpa [A] using roots ht


private theorem extend {h y : ℝ} (hy : h ≤ y) (f : ℝ → ℝ) :
    (∫ v in Ioc 0 y, f v * q (h-v)) = A f h := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hy)
  intro v hv
  have hl : h ≤ v := le_of_not_ge fun h' => hv.2 ⟨hv.1.1,h'⟩
  rw [q_zero (sub_nonpos.mpr hl), mul_zero]

/-- The absolute integral of each vertical kernel slice is π on the open interval. -/
private theorem slice {v y : ℝ} (hv : v ∈ Ioo 0 y) :
    (∫ h in Ioc 0 y, q (h-v) * q (y-h)) = π := by
  rw [← roots hv.2]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_left hv.1.le)
  intro h hh
  have hl : h ≤ v := le_of_not_gt fun h' => hh.2 ⟨h', hh.1.2⟩
  rw [q_zero (sub_nonpos.mpr hl), zero_mul]

theorem twice {f : ℝ → ℝ} {y : ℝ} (hf : IntegrableOn f (Ioc 0 y)) :
    IntegrableOn (fun h => A f h * q (y-h)) (Ioc 0 y) ∧
    A (A f) y = π * ∫ v in Ioc 0 y, f v := by
  let μ := volume.restrict (Ioc 0 y)
  let K := fun v h => f v * q (h-v) * q (y-h)
  have hav : ∀ᵐ v ∂μ, v ∈ Ioo 0 y := by
    unfold μ; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_fst.mul
      (q_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable).mul
      (q_meas.comp (measurable_const.sub measurable_snd)).aestronglyMeasurable
  have hi : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff hm]
    constructor
    · filter_upwards [hav] with v hv
      have hs : Integrable (fun h => q (h-v) * q (y-h)) μ := by
        by_contra h
        exact pi_pos.ne' ((slice hv).symm.trans (integral_undef h))
      simpa only [K, Function.uncurry, mul_assoc] using hs.const_mul (f v)
    · refine (hf.norm.mul_const π).congr ?_
      filter_upwards [hav] with v hv
      simp only [K, Function.uncurry, mul_assoc, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (q_nonneg _)]
      rw [integral_const_mul, show (∫ h, q (h-v)*q (y-h) ∂μ) = π from slice hv]
  have he : (fun h => ∫ v, K v h ∂μ) =ᵐ[μ] fun h => A f h * q (y-h) := by
    filter_upwards [hav] with h hh
    simp only [K, integral_mul_const, μ, extend hh.2.le]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  change (∫ h, A f h * q (y-h) ∂μ) = _
  rw [← integral_congr_ae he, ← integral_integral_swap hi, mul_comm π, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hav] with v hv
  simp only [K, mul_assoc, integral_const_mul, μ, slice hv]


private theorem q_integrable {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn q (Ioc 0 y) ∧ (∫ x in Ioc 0 y, q x) = 2 * √y := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 y) : HasDerivAt (fun x => 2 * √x) (q x) x := by
    convert ((hasDerivAt_id' x).sqrt hx.1.ne').const_mul 2 using 1
    dsimp [q]
    ring
  have hc : ContinuousOn (fun x => 2 * √x) (Icc 0 y) := by fun_prop
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => q_nonneg x)
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hy, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hy hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr hi)]
  simp

private theorem q_rev {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun v => q (y-v)) (Ioc 0 y) ∧ (∫ v in Ioc 0 y, q (y-v)) = 2 * √y := by
  have he : (∫ v in Ioc 0 y, q (y-v)) = 2 * √y := by
    rw [← intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero, intervalIntegral.integral_of_le hy.le, (q_integrable hy.le).2]
  refine ⟨?_,he⟩
  by_contra h
  exact (show 0 < 2 * √y by positivity).ne' (he.symm.trans (integral_undef h))


variable {H : ℝ} {f g : ℝ → ℝ}

theorem exists_integral (hf : Admissible H f) {y : ℝ} (hy : y ∈ Ioc 0 H) :
    IntegrableOn (fun v => f v * q (y-v)) (Ioc 0 y) := by
  obtain ⟨a,ha,hb⟩ := exists_between hy.1
  rw [← Ioc_union_Ioc_eq_Ioc ha.le hb.le]
  apply IntegrableOn.union
  · have hc : ContinuousOn (fun v => q (y-v)) (Icc 0 a) := by
      unfold q
      exact (show ContinuousOn (fun v => √(y-v)) _ by fun_prop).inv₀
        fun v hv => (sqrt_pos_of_pos (sub_pos.mpr (hv.2.trans_lt hb))).ne'
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact Integrable.mul_bdd (hf.2.mono_set (Ioc_subset_Ioc_right (hb.le.trans hy.2)))
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => hM v (Ioc_subset_Icc_self hv))
  · have hc := hf.1.mono (show Icc a y ⊆ Ioc 0 H from
      fun v hv => ⟨ha.trans_le hv.1,hv.2.trans hy.2⟩)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact Integrable.bdd_mul ((q_rev hy.1).1.mono_set (Ioc_subset_Ioc_left ha.le))
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => hM v (Ioc_subset_Icc_self hv))

lemma A_congr (he : EqOn f g (Ioc 0 H)) {y : ℝ} (hy : y ≤ H) : A f y = A g y := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  exact congrArg (· * q (y-v)) (he (Ioc_subset_Ioc_right hy hv))

theorem undo (hf : Admissible H f) {y : ℝ} (hy : y ∈ Ioc 0 H) :
    (∫ v in Ioc 0 y, f v) = (1 / π) * A (A f) y := by
  rw [(twice (hf.2.mono_set (Ioc_subset_Ioc_right hy.2))).2]
  field_simp [pi_pos.ne']

private theorem primitive (hf : Admissible H f) {y : ℝ} (hy : y ∈ Ioo 0 H) :
    HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f y) y := by
  have hc := hf.1.mono Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mpr
      (hf.2.mono_set (Ioc_subset_Ioc_right hy.2.le)))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hc.continuousAt (isOpen_Ioo.mem_nhds hy))

theorem unique (hf : Admissible H f) (hg : Admissible H g)
    (he : EqOn (A f) (A g) (Ioc 0 H)) : EqOn f g (Ioc 0 H) := by
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.1 hg.1 (Ioc_subset_closure_interior _ _)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  apply (primitive hf hy).unique
  apply (primitive hg hy).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
  have h := Ioo_subset_Ioc_self hu
  rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
    undo hf h, undo hg h, A_congr he hu.2.le]

theorem s2 (hf : Admissible H f) :
    (∀ y ∈ Ioc 0 H, IntegrableOn (fun v => f v * q (y-v)) (Ioc 0 y) ∧
      IntegrableOn (fun h => A f h * q (y-h)) (Ioc 0 y) ∧
      (∫ v in Ioc 0 y, f v) = (1/π) * A (A f) y) ∧
    ∀ g, Admissible H g → EqOn (A f) (A g) (Ioc 0 H) → EqOn f g (Ioc 0 H) :=
  ⟨fun y hy => ⟨exists_integral hf hy, (twice (hf.2.mono_set (Ioc_subset_Ioc_right hy.2))).1,
    undo hf hy⟩, fun _ hg he => unique hf hg he⟩

#check HasDerivWithinAt.continuousWithinAt
#check AccPt
#check accPt_principal_iff
#check HasDerivAt.nonneg_of_monotoneOn
#check derivWithin_of_mem_nhds

