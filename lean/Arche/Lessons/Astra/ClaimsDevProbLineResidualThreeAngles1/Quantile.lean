import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Quantile
open MeasureTheory Set Shared

def mass (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (volume.withDensity (fun x => ENNReal.ofReal (f x))).real {x | |x| ≤ r}

/-- The entire level set has one point, and every solution lies strictly
inside the rounding window. -/
def Rounded (f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∃! r : ℝ, 0 ≤ r ∧ mass f r = 19/20) ∧
  ∀ r : ℝ, mass f r = 19/20 → c - 0.005 < r ∧ r < c + 0.005

lemma mass_eq {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) {r : ℝ} (hr : 0 ≤ r) :
    mass f r = ∫ x in (-r)..r, f x := by
  have he : {x : ℝ | |x| ≤ r} = Icc (-r) r := by ext; simp [abs_le]
  have hi : IntegrableOn f (Icc (-r) r) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have ha : 0 ≤ᵐ[volume.restrict (Icc (-r) r)] f := Filter.Eventually.of_forall fun x => (hp x).le
  rw [mass,he,measureReal_def,withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi ha,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae ha),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]

theorem rounded {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hc : 0.005 < c) (hb : bracket f c) : Rounded f c := by
  let F (t : ℝ) := ∫ x in (0:ℝ)..t, f x
  have d (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have mono : StrictMono F := strictMono_of_deriv_pos fun t => (d t).deriv.symm ▸ hp t
  let H (t : ℝ) := ∫ x in (-t)..t, f x
  have e : H = fun t => F t - F (-t) := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 t)
      (hf.intervalIntegrable 0 (-t))).symm
  have hcont : Continuous H := by rw [e]; fun_prop
  have hm : StrictMono H := by
    rw [e]
    intro a b hab
    exact sub_lt_sub (mono hab) (mono (neg_lt_neg hab))
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo
    (show c - 0.005 ≤ c + 0.005 by linarith) hcont.continuousOn (show
      (19/20 : ℝ) ∈ Ioo (H (c-0.005)) (H (c+0.005)) from hb)
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have unique (s : ℝ) (hs : 0 ≤ s) (hsm : mass f s = 19/20) : s = r :=
    hm.injective (((mass_eq hf hp hs).symm.trans hsm).trans h.symm)
  refine ⟨⟨r, ⟨hr0, (mass_eq hf hp hr0).trans h⟩,
    fun s hs => unique s hs.1 hs.2⟩, ?_⟩
  intro s hsm
  have hs : 0 ≤ s := by
    by_contra! hneg
    have empty : {x : ℝ | |x| ≤ s} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (not_le.mpr hneg) ((abs_nonneg x).trans hx)
    norm_num [mass, empty] at hsm
  rwa [unique s hs hsm]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Quantile

