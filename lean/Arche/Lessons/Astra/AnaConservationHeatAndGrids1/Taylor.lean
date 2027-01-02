import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Taylor
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

abbrev Pt := ℝ × ℝ
def offset (b τ : ℝ) : Pt := (b*τ,τ)
def slope (b : ℝ) (φ : Field) (p : Pt) := dt φ p + b*dx φ p

lemma off_eq (b τ : ℝ) : offset b τ = τ • (b, (1:ℝ)) := by
  ext <;> simp [offset,mul_comm]

lemma linear (b τ : ℝ) (φ : Field) (p : Pt) :
    fderiv ℝ φ p (offset b τ) = τ * slope b φ p := by
  have e : (b,(1:ℝ)) = ((0,1) : Pt) + b • ((1,0) : Pt) := by ext <;> simp
  rw [off_eq,e,map_smul,map_add,map_smul]
  rfl

lemma derivative_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hd : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ∃ K : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ K :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))

lemma uniform_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ K : ℝ, ∀ p a : E, |g (p+a) - g p - fderiv ℝ g p a| ≤ K * ‖a‖ ^ 2 := by
  have d₂ : ContDiff ℝ 1 (fderiv ℝ g) := hd.fderiv_right (by simp)
  obtain ⟨K,hK⟩ := derivative_bound d₂ (hc.fderiv ℝ)
  have k0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have bd (p r : E) : ‖fderiv ℝ g r - fderiv ℝ g p‖ ≤ K * ‖r-p‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g) (𝕜 := ℝ)
      (fun x _ => d₂.differentiable (by simp) x) (fun x _ => hK x)
      convex_univ (mem_univ p) (mem_univ r)
  refine ⟨K,fun p a => ?_⟩
  have ha : p + a ∈ Metric.closedBall p ‖a‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  have est := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := g) (φ := fderiv ℝ g p)
    (s := Metric.closedBall p ‖a‖) (fun x _ => hd.differentiable (by simp) x)
    (C := K*‖a‖) (fun x hx => (bd p x).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx) k0))
    (convex_closedBall p ‖a‖) (Metric.mem_closedBall_self (norm_nonneg _)) ha
  rwa [add_sub_cancel_left, Real.norm_eq_abs,mul_assoc,← sq] at est

/-- A common quadratic error on the entire plane. -/
lemma remainder (hφ : Test Upper φ) (b : ℝ) :
    ∃ C, ∀ (p : Pt) (τ : ℝ),
      |φ (p + offset b τ) - φ p - τ * slope b φ p| ≤ C * τ^2 := by
  obtain ⟨K,hK⟩ := uniform_error hφ.smooth hφ.compact
  refine ⟨K * ‖(b,(1:ℝ))‖^2,fun p τ => ?_⟩
  rw [← linear]
  refine (hK p (offset b τ)).trans_eq ?_
  rw [off_eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma zero_out (hφ : Test Upper φ) (b : ℝ) :
    ∃ S : Set Pt, IsCompact S ∧ ∀ p ∉ S, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      φ (p + offset b τ) = 0 ∧ φ p = 0 ∧ slope b φ p = 0 := by
  let K := tsupport φ ×ˢ Icc (0:ℝ) 1
  let F : Pt × ℝ → Pt := fun x => x.1 - offset b x.2
  have c : Continuous F := continuous_fst.sub
    ((continuous_const.mul continuous_snd).prodMk continuous_snd)
  refine ⟨F '' K, (hφ.compact.isCompact.prod isCompact_Icc).image c,fun p hp τ hτ a => ?_⟩
  have out : p ∉ tsupport φ := fun h =>
    hp ⟨(p,0),⟨h,by simp⟩,by simp [F,offset]⟩
  have out' : p + offset b τ ∉ tsupport φ := fun h =>
    hp ⟨(p + offset b τ,τ),⟨h,hτ,a⟩,by simp [F]⟩
  exact ⟨image_eq_zero_of_notMem_tsupport out',image_eq_zero_of_notMem_tsupport out,
    by simp [slope,dt_zero out,dx_zero out]⟩

lemma slope_int (hφ : Test Upper φ) (b : ℝ) (hu : Data B u) :
    Integrable fun p => u p * slope b φ p :=
  Doubling.integrable_mul hu.meas hu.bd
    (hφ.continuous_dt.add (continuous_const.mul hφ.continuous_dx))
    (HasCompactSupport.intro hφ.compact.isCompact fun p hp => by
      simp [slope,dt_zero hp,dx_zero hp])

lemma test_int (hφ : Test Upper φ) (a : Pt) (hu : Data B u) :
    Integrable fun p => u p * φ (p+a) :=
  Doubling.integrable_mul hu.meas hu.bd
    (hφ.smooth.continuous.comp (continuous_id.add continuous_const))
    (hφ.compact.comp_homeomorph (Homeomorph.addRight a))

lemma test_int₀ (hφ : Test Upper φ) (hu : Data B u) : Integrable fun p => u p * φ p :=
  Doubling.integrable_mul hu.meas hu.bd hφ.smooth.continuous hφ.compact

/-- Apply the uniform Taylor bound only on the common compact support. -/
lemma estimate (hφ : Test Upper φ) (b B : ℝ) :
    ∃ C, ∀ (τ : ℝ), 0 < τ → τ ≤ 1 → ∀ u : Field, Data B u →
      (∫ p, u p * φ (p+offset b τ)) - (∫ p, u p * φ p) ≤
        τ * (∫ p, u p * slope b φ p) + C * τ^2 := by
  obtain ⟨K,hK⟩ := remainder hφ b
  obtain ⟨S,hS,z⟩ := zero_out hφ b
  refine ⟨B*K*volume.real S,fun τ hτ h u hu => ?_⟩
  rw [← sub_le_iff_le_add', ← integral_sub (test_int hφ _ hu) (test_int₀ hφ hu),
    ← integral_const_mul, ← integral_sub _ ((slope_int hφ b hu).const_mul τ)]
  let F := fun p => u p * φ (p+offset b τ) - u p * φ p - τ * (u p * slope b φ p)
  change (∫ p, F p) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (f := F)
    (fun p hp => by obtain ⟨h₁,h₂,h₃⟩ := z p hp τ hτ.le h; simp [F,h₁,h₂,h₃])]
  apply (le_abs_self _).trans
  apply (norm_setIntegral_le_of_norm_le_const (C := B*(K*τ^2)) (μ := volume) (f := F)
    hS.measure_lt_top (fun p _ => ?_)).trans
  · exact le_of_eq (by ring)
  · rw [show F p = u p * (φ (p+offset b τ) - φ p - τ*slope b φ p) by unfold F; ring,
      Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hu.bd p) (hK p τ) (abs_nonneg _) hu.nonneg
  · exact (test_int hφ _ hu).sub (test_int₀ hφ hu)

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Taylor
