import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Shared
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Smooth
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Regular
noncomputable section
open Set Shared
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem regular (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ) (x : E)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, 0 < φ (t • x)) :
    ContDiffAt ℝ ∞ (fun y => rho φ y • y) x ∧
    ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun y => rho φ y • y) (L : E →L[ℝ] E) x := by
  have h : ContDiffAt ℝ ∞ (rho φ) x := contDiffAt_const.add
    ((contDiff_norm_sq ℝ).contDiffAt.mul ((Smooth.smooth φ hp x hx).pow 2))
  refine ⟨h.smul contDiffAt_id, ?_⟩
  let D := fderiv ℝ (rho φ) x
  have hd : HasFDerivAt (rho φ) D x := (h.differentiableAt (by simp)).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have h1 : HasFDerivAt (rho φ) D ((fun t : ℝ => t • x) 1) := by simpa using hd
  have hp' : 0 ≤ D x := (HasFDerivAt.comp_hasDerivAt (l := rho φ) 1 h1 hr).hasDerivWithinAt.nonneg_of_monotoneOn
    (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)))
    (mono φ hp.continuous x hx)
  let L : E →L[ℝ] E := rho φ x • ContinuousLinearMap.id ℝ E + D.smulRight x
  have ker : L.toLinearMap.ker = ⊥ := by
    apply bot_unique
    intro v hv
    change rho φ x • v + D v • x = 0 at hv
    have he := congrArg D hv
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at he
    have hdv : D v = 0 := (mul_eq_zero.mp
      (show (rho φ x + D x) * D v = 0 by linarith)).resolve_left (add_pos_of_pos_of_nonneg (pos φ x) hp').ne'
    rw [hdv,zero_smul,add_zero] at hv
    exact (smul_eq_zero.mp hv).resolve_left (pos φ x).ne'
  have surj := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)
  exact ⟨ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr surj), hd.smul (hasFDerivAt_id x)⟩
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Regular
