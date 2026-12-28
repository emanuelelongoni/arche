import Mathlib
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Inverse

theorem smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (ho : IsOpen U) (F : V → V) (hf : ContDiffOn ℝ ∞ F U)
    (hb : BijOn F U univ) (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x)) :
    ∃ G : V → V, ContDiff ℝ ∞ G ∧ (∀ x, G x ∈ U) ∧ InvOn G F U univ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let G := Function.invFunOn F U
  have hi : InvOn G F U univ := hb.invOn_invFunOn
  have hg (y) : G y ∈ U := by
    obtain ⟨x,hx,rfl⟩ := hb.surjOn (mem_univ y)
    rwa [hi.1 hx]
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,hg,hi⟩
  intro y
  obtain ⟨x,hx,rfl⟩ := hb.surjOn (mem_univ y)
  let d := fderiv ℝ F x
  have inj : Function.Injective d.toLinearMap := hd x hx
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have h := hf.contDiffAt (ho.mem_nhds hx)
  have he : HasFDerivAt F (e : V →L[ℝ] V) x := (h.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ct := h.to_localInverse he hn
  apply ct.congr_of_eventuallyEq
  have hU := ct.continuousAt.eventually (ho.eventually_mem (show h.localInverse he hn (F x) ∈ U by
    rwa [h.localInverse_apply_image he hn]))
  filter_upwards [hU,(h.hasStrictFDerivAt he hn).eventually_right_inverse] with z hz heq
  exact hb.injOn (hg z) hz ((hi.2 (mem_univ z)).trans heq.symm)

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Inverse

