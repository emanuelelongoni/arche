import Mathlib
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Approx

theorem dense {p : ℝ≥0∞} (_hp : 1 ≤ p) (ht : p ≠ ∞) {f : ℝ → ℝ}
    (hf : MemLp f p volume) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧ MemLp g p volume ∧
      eLpNorm (f - g) p volume < ENNReal.ofReal ε := by
  obtain ⟨g, hg, h, hc, hm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le ht
    (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  exact ⟨g, hc, hg, hm, h.trans_lt (ENNReal.ofReal_lt_ofReal_iff he |>.mpr (half_lt_self he))⟩

theorem shifts {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun t : ℝ => ∫ x, |f (x+t) - f x|) (𝓝 0) (𝓝 0) := by
  let g : ℝ → C(ℝ, ℝ) := fun t => ⟨fun x => x+t, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 + p.1)
    fun_prop
  have hm : ∀ t, MeasurePreserving (g t) volume volume :=
    fun t => measurePreserving_add_right volume t
  let F := hf.toL1 f
  let G := fun t => Lp.compMeasurePreserving (g t) (hm t) F
  have hG : Continuous G :=
    (continuous_const (y := F)).compMeasurePreservingLp hg hm ENNReal.one_ne_top
  have eq (t : ℝ) : ⇑(G t) =ᵐ[volume] fun x => f (x+t) :=
    (Lp.coeFn_compMeasurePreserving F (hm t)).trans
      ((hm t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1)
  have h := (hG.dist (continuous_const (y := G 0))).tendsto 0
  simp only [dist_self] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [eq t, eq 0] with x hx h0
  simp [hx, h0, Real.dist_eq]

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Approx
