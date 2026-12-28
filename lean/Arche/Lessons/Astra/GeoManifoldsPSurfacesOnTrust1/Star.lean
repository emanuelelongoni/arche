import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bij
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Regular
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Star
noncomputable section
open Filter Set Topology Shared
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def BallLike (U : Set E) : Prop :=
  ∃ F G : E → E, (∀ x ∈ U, ContDiffAt ℝ ∞ F x ∧ G (F x) = x) ∧
    ContDiff ℝ ∞ G ∧ ∀ y, G y ∈ U ∧ F (G y) = y

lemma centered {U : Set E} (ho : IsOpen U) (hz : (0:E) ∈ U)
    (h : StarConvex ℝ 0 U) : BallLike U := by
  obtain ⟨φ,supp,hφ,bound⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have positive (x : E) : x ∈ U ↔ 0 < φ x := by
    rw [← supp, Function.mem_support]
    exact ⟨fun hn => lt_of_le_of_ne (bound (mem_range_self x)).1 hn.symm, fun hp => hp.ne'⟩
  have seg (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < φ (t • x) := by
    apply (positive _).mp
    simpa using h hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let F (x : E) := rho φ x • x
  have bij : BijOn F U univ := Bij.bij φ hφ U hz positive seg
  have sur (y : E) : ∃ x ∈ U, F x = y := bij.surjOn (mem_univ y)
  choose G mem right using sur
  have left (x : E) (hx : x ∈ U) : G (F x) = x := bij.injOn (mem _) hx (right _)
  refine ⟨F,G,fun x hx => ⟨(Regular.regular φ hφ x (seg x hx)).1,left x hx⟩,
    contDiff_iff_contDiffAt.mpr ?_, fun y => ⟨mem y,right y⟩⟩
  intro y
  obtain ⟨x,hx,rfl⟩ := (show ∃ x ∈ U, F x = y from ⟨_,mem y,right y⟩)
  obtain ⟨hf,L,hl⟩ := Regular.regular φ hφ x (seg x hx)
  change ContDiffAt ℝ ∞ F x at hf
  change HasFDerivAt F (L : E →L[ℝ] E) x at hl
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hf.to_localInverse hl n
  apply hi.congr_of_eventuallyEq
  have hu : ∀ᶠ z in 𝓝 (F x), hf.localInverse hl n z ∈ U :=
    hi.continuousAt (ho.mem_nhds (by rwa [hf.localInverse_apply_image hl n]))
  have eq : ∀ᶠ z in 𝓝 (F x), F (hf.localInverse hl n z) = z :=
    (hf.hasStrictFDerivAt hl n).eventually_right_inverse
  filter_upwards [hu,eq] with z hz' he using bij.injOn (mem z) hz' ((right z).trans he.symm)

theorem certificate (U : Set E) (ho : IsOpen U) :
    (∀ z ∈ U, StarConvex ℝ z U → BallLike U) ∧
    (U.Nonempty → Convex ℝ U → BallLike U) := by
  suffices star : ∀ z ∈ U, StarConvex ℝ z U → BallLike U from
    ⟨star,fun ⟨z,hz⟩ hc => star z hz (hc.starConvex hz)⟩
  intro z hz h
  let V := (fun x => x + z) ⁻¹' U
  have hv : StarConvex ℝ 0 V := by
    intro y hy a b ha hb hab
    change a • (0:E) + b • y + z ∈ U
    have e : a • z + b • (y + z) ∈ U := h hy ha hb hab
    rwa [smul_zero, zero_add, show b • y + z = a • z + b • (y + z) by
      rw [smul_add, add_left_comm, ← add_smul, hab, one_smul]]
  obtain ⟨F,G,hf,hg,he⟩ := centered (ho.preimage (continuous_id.add continuous_const))
    (by simpa [V] using hz : (0:E) ∈ V) hv
  refine ⟨fun x => F (x-z), fun y => G y + z, ?_, hg.add contDiff_const, ?_⟩
  · intro x hx
    obtain ⟨hd,hi⟩ := hf (x-z) (show x-z+z ∈ U by simpa using hx)
    exact ⟨hd.comp x (contDiffAt_id.sub contDiffAt_const), by simp only [hi,sub_add_cancel]⟩
  · intro y
    exact ⟨(he y).1, by simp only [add_sub_cancel_right, (he y).2]⟩
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Star
