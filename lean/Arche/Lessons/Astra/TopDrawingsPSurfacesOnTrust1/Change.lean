import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Gradient
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LocalIndex

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Change
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Flow
open Arche.Lessons.VectorFields.ZeroIndex
open LocalIndex (V transport)

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 2) ∞ M]
  [IsManifold (𝓡 2) 1 M] {p : M} {X : Fields.Field (𝓡 2) M}


/-- An isolated zero remains isolated in planar coordinates. -/
theorem punctured (c : Chart (𝓡 2) M V) (hp : p ∈ c.source)
    (nz : ∀ᶠ q in 𝓝[≠] p, X q ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (LocalIndex.e (c p)), transport (loc c X) z ≠ 0 := by
  have hc : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.symm.contMDiffOn.contMDiffAt
      (c.open_target.mem_nhds (mem_target c hp))).continuousAt
    rw [ContinuousAt,left_inv c hp] at h
    exact h
  refine (LocalIndex.punctured_back (c p)).eventually (show ∀ᶠ x in 𝓝[≠] (c p), LocalIndex.e (loc c X x) ≠ 0 from ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds (mem_target c hp)),
    self_mem_nhdsWithin, (hc.eventually (eventually_nhdsWithin_iff.mp nz)).filter_mono
      nhdsWithin_le_nhds] with x hx ne h
  have reg : X (c.symm x) ≠ 0 := h (by
    intro eq
    exact ne ((right_inv c hx).symm.trans (congrArg c eq)))
  exact (map_ne_zero_iff LocalIndex.e LocalIndex.e.injective).mpr fun eq =>
    reg (d_inj c (mem_source c hx) (eq.trans (map_zero _).symm))

theorem cont (hX : Smooth (𝓡 2) X) (c : Chart (𝓡 2) M V)
    {z : ℂ} (hz : LocalIndex.e.symm z ∈ c.target) : ContinuousAt (transport (loc c X)) z :=
  LocalIndex.e.continuous.continuousAt.comp
    ((loc_smooth c hz (hX _)).continuousAt.comp LocalIndex.e.symm.continuous.continuousAt)

/-- On the overlap, the differential of the transition is the
composition of the inverse chart differential and the new one. -/
theorem change_chart (hX : Smooth (𝓡 2) X) (c b : Chart (𝓡 2) M V)
    (hp : p ∈ c.source) (hb : p ∈ b.source)
    (nz : ∀ᶠ q in 𝓝[≠] p, X q ≠ 0) {n : ℤ}
    (hn : IsIndex (transport (loc c X)) (LocalIndex.e (c p)) n) :
    IsIndex (transport (loc b X)) (LocalIndex.e (b p)) n := by
  let U := LocalIndex.e.symm ⁻¹' (c.target ∩ c.symm ⁻¹' b.source)
  have op : IsOpen U := (c.symm.toOpenPartialHomeomorph.isOpen_inter_preimage
    b.open_source).preimage LocalIndex.e.symm.continuous
  have center : LocalIndex.e (c p) ∈ U := by
    change LocalIndex.e.symm (LocalIndex.e (c p)) ∈ c.target ∩ c.symm ⁻¹' b.source
    rw [LocalIndex.e.symm_apply_apply]
    exact ⟨mem_target c hp,show c.symm (c p) ∈ b.source by rwa [left_inv c hp]⟩
  let φ := transport (b ∘ c.symm)
  let L := LocalIndex.e.toContinuousLinearEquiv.toContinuousLinearMap
  let R := LocalIndex.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A (z : ℂ) := L.comp ((d b (c.symm (LocalIndex.e.symm z))).comp ((e c (LocalIndex.e.symm z)).comp R))
  have s (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ ∞ (b ∘ c.symm) (LocalIndex.e.symm z) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hz.2)).comp _
      (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hz.1))
  have df (z : ℂ) (hz : z ∈ U) : HasFDerivAt φ (A z) z := by
    have h : HasFDerivAt (b ∘ c.symm) ((d b (c.symm (LocalIndex.e.symm z))).comp (e c (LocalIndex.e.symm z)))
        (LocalIndex.e.symm z) := by
      have t := mfderiv_comp (LocalIndex.e.symm z) (b.mdifferentiableAt (by simp) hz.2)
        (c.symm.mdifferentiableAt (by simp) hz.1)
      rw [mfderiv_eq_fderiv] at t
      have eq : fderiv ℝ (b ∘ c.symm) (LocalIndex.e.symm z) =
          (d b (c.symm (LocalIndex.e.symm z))).comp (e c (LocalIndex.e.symm z)) := t
      rw [← eq]
      exact ((s z hz).differentiableAt (by simp)).hasFDerivAt
    exact L.hasFDerivAt.comp _ (h.comp _ R.hasFDerivAt)
  have ca : ContinuousOn A U := by
    have smooth : ContDiffOn ℝ ∞ φ U := fun z hz =>
      (L.contDiff.contDiffAt.comp z ((s z hz).comp z R.contDiff.contDiffAt)).contDiffWithinAt
    exact (smooth.continuousOn_fderiv_of_isOpen op (by simp)).congr
      (fun z hz => (df z hz).fderiv.symm)
  have det (z : ℂ) (hz : z ∈ U) : (A z).det ≠ 0 := by
    intro zero
    apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp zero)
    apply LinearMap.ker_eq_bot.mpr
    intro x y heq
    have h := d_inj b hz.2 (LocalIndex.e.injective heq)
    have h' := congrArg (d c (c.symm (LocalIndex.e.symm z))) h
    change d c (c.symm (LocalIndex.e.symm z)) (e c (LocalIndex.e.symm z) (LocalIndex.e.symm x)) =
      d c (c.symm (LocalIndex.e.symm z)) (e c (LocalIndex.e.symm z) (LocalIndex.e.symm y)) at h'
    rw [d_e c hz.1,d_e c hz.1] at h'
    exact LocalIndex.e.symm.injective h'
  have coincide (z : ℂ) (hz : z ∈ U) :
      transport (loc b X) (φ z) = A z (transport (loc c X) z) := by
    change LocalIndex.e (loc b X (LocalIndex.e.symm (LocalIndex.e (b (c.symm (LocalIndex.e.symm z)))))) =
      LocalIndex.e (d b (c.symm (LocalIndex.e.symm z)) (e c (LocalIndex.e.symm z) (LocalIndex.e.symm (LocalIndex.e (loc c X (LocalIndex.e.symm z))))))
    rw [LocalIndex.e.symm_apply_apply,LocalIndex.e.symm_apply_apply,loc_apply b X hz.2]
    have h := e_d c (mem_source c hz.1) (X (c.symm (LocalIndex.e.symm z)))
    rw [right_inv c hz.1] at h
    unfold loc
    rw [h]
  have atp : φ (LocalIndex.e (c p)) = LocalIndex.e (b p) := by
    simp only [φ,transport,Function.comp_apply,LocalIndex.e.symm_apply_apply,left_inv c hp]
  rw [← atp]
  exact coordinates op center (fun _ hz => (cont hX c hz.1.1).continuousWithinAt)
    (punctured c hp nz) df ca det (fun z hz => coincide z hz.1) hn

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Change
