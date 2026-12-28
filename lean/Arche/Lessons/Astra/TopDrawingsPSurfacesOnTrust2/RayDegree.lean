import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Sides
import Arche.Lessons.Manifolds.DegreeTwo
import Arche.Lessons.Manifolds.ChartFields

/-! The two sides of an embedded surface, Steps 1 and 2. Degree modulo two, homotopy in a ball and the regular-ray formula. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RayDegree

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Sides
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open DegreeTwo TauCeti
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1

local instance rank : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
local instance conn : ConnectedSpace Sphere :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Space])) (0 : Space) zero_le_one)

/-- The surface is presented as the image of a smooth embedding. -/
structure Embedded (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  F : S → Space
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ F
  inj : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ,Space) F x)
  emb : IsEmbedding F

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]
  [T2Space S] [CompactSpace S] [SecondCountableTopology S]

namespace Embedded
variable (A : Embedded S)

def ray (y : Space) (hy : y ∉ range A.F) (p : S) : Sphere :=
  ⟨radial y (A.F p),by
    have ne : A.F p ≠ y := fun e => hy ⟨p,e⟩
    rw [mem_sphere_zero_iff_norm,radial,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]⟩

lemma normalize {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {H M : Type}
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ B H} {f : M → Space}
    (h : ContMDiff J 𝓘(ℝ,Space) ∞ f) (n : ∀ p, f p ≠ 0) :
    ContMDiff J 𝓘(ℝ,Space) ∞ (fun p => ‖f p‖⁻¹ • f p) := by
  intro p
  exact (((contDiffAt_norm ℝ (n p)).inv (norm_ne_zero_iff.mpr (n p))).smul contDiffAt_id
    |>.contMDiffAt).comp p (h p)

lemma sm {y} (h : y ∉ range A.F) : ContMDiff (𝓡 2) (𝓡 2) ∞ (A.ray y h) := by
  refine ContMDiff.codRestrict_sphere (f := fun p => radial y (A.F p)) ?_ _
  exact normalize (A.smooth.sub contMDiff_const) (fun p => sub_ne_zero.mpr (fun e => h ⟨p,e⟩))

lemma proper {y} (h : y ∉ range A.F) : Proper (A.ray y h) :=
  fun _ hk => (hk.isClosed.preimage (A.sm h).continuous).isCompact

def D (y : Space) := if h : y ∉ range A.F then deg₂ (𝓡 2) (𝓡 2) (A.ray y h) else 0

lemma binary (y : Space) : A.D y = 0 ∨ A.D y = 1 := by
  unfold D deg₂
  split_ifs <;> simp

lemma family (y : ℝ → Space) (cy : ContDiff ℝ ∞ y) (ny : ∀ t, y t ∉ range A.F) :
    ∀ a b, A.D (y a) = A.D (y b) := by
  let g := fun t => A.ray (y t) (ny t)
  have f : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ,Space) ∞
      (fun z : ℝ × S => A.F z.2 - y z.1) :=
    (A.smooth.comp contMDiff_snd).sub (cy.contMDiff.comp contMDiff_fst)
  have c : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S => g z.1 z.2) := by
    refine ContMDiff.codRestrict_sphere (f := fun z : ℝ × S => radial (y z.1) (A.F z.2)) ?_ _
    exact normalize f (fun z => sub_ne_zero.mpr fun e => ny _ ⟨_,e⟩)
  have h : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞ (total g) :=
    contMDiff_fst.prodMk c
  have p : Proper (total g) := by
    intro K hk
    refine ((hk.image continuous_fst).prod (isCompact_univ (X := S))).of_isClosed_subset
      (hk.isClosed.preimage h.continuous) ?_
    intro z hz
    exact ⟨⟨total g z,hz,rfl⟩,mem_univ _⟩
  intro a b
  rw [D,D,dite_eq_left (ny a),dite_eq_left (ny b)]
  exact (deg₂_slice (g := g) rfl h p a).trans (deg₂_slice (g := g) rfl h p b).symm

lemma in_ball {x : Space} {r : ℝ} (off : Disjoint (ball x r) (range A.F))
    {y z} (hy : y ∈ ball x r) (hz : z ∈ ball x r) : A.D y = A.D z := by
  let f := fun t => (1 - Real.smoothTransition t) • y + Real.smoothTransition t • z
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hf : ContDiff ℝ ∞ f := ((contDiff_const.sub c).smul contDiff_const).add
    (c.smul contDiff_const)
  have nf : ∀ t, f t ∉ range A.F := fun t => Set.disjoint_left.mp off
    (convex_ball x r hy hz (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _))
  simpa [f,Real.smoothTransition.zero,Real.smoothTransition.one] using A.family f hf nf 0 1

lemma nearby {y : Space} (h : y ∉ range A.F) : ∀ᶠ z in 𝓝 y, A.D z = A.D y := by
  have cl := isCompact_range A.smooth.continuous
  obtain ⟨r,hr,m⟩ := Metric.isOpen_iff.mp cl.isClosed.isOpen_compl _ h
  filter_upwards [ball_mem_nhds y hr] with z hz using
    A.in_ball (Set.disjoint_left.mpr fun _ hu => m hu) hz (mem_ball_self hr)

lemma away : ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → y ∉ range A.F ∧ A.D y = 0 := by
  obtain ⟨R,hR,sub⟩ := (isCompact_range A.smooth.continuous).isBounded.subset_ball_lt 0 (0:Space)
  refine ⟨R,hR,fun y hy => ?_⟩
  have out : y ∉ range A.F := fun h =>
    (not_lt_of_ge hy) (mem_ball_zero_iff.mp (sub h))
  refine ⟨out,(A.binary y).resolve_right (fun h => ?_)⟩
  rw [D,dite_eq_left out] at h
  have hn := hR.trans_le hy
  let u : Sphere := ⟨‖y‖⁻¹ • y,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']⟩
  obtain ⟨p,hp⟩ := DegreeTwo.surjective rfl (A.sm out) (A.proper out) h u
  have m : A.F p ∈ range A.F ∩ radial y ⁻¹' {(u:Space)} :=
    ⟨⟨p,rfl⟩,congrArg Subtype.val hp⟩
  rw [fibre _ _ _ (mem_sphere_zero_iff_norm.mp u.property)] at m
  obtain ⟨m,t,ht,eq⟩ := m
  have low := mem_ball_zero_iff.mp (sub m)
  have eq' : A.F p = (1 + t * ‖y‖⁻¹) • y := by
    rw [add_smul,one_smul,mul_smul]
    exact eq.symm
  rw [eq',norm_smul,Real.norm_of_nonneg (by positivity)] at low
  have := mul_pos ht (inv_pos.mpr hn)
  nlinarith

def tangent (p : S) : Plane →L[ℝ] Space := mfderiv (𝓡 2) 𝓘(ℝ,Space) A.F p

lemma proj {y} (h : y ∉ range A.F) (p : S) (v : Plane)
    (zero : mfderiv (𝓡 2) (𝓡 2) (A.ray y h) p v = 0) :
    A.tangent p v ∈ Submodule.span ℝ {A.F p-y} := by
  have ne : A.F p ≠ y := fun e => h ⟨p,e⟩
  have dr : DifferentiableAt ℝ (radial y) (A.F p) :=
    (((differentiableAt_id.sub_const y).norm ℝ (sub_ne_zero.mpr ne)).inv
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))).smul (differentiableAt_id.sub_const y)
  let inc := (Subtype.val : Sphere → Space)
  have si : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ inc := contMDiff_coe_sphere
  have a := mfderiv_comp p ((si _).mdifferentiableAt (by simp))
    (((A.sm h) p).mdifferentiableAt (by simp))
  have b := mfderiv_comp p dr.mdifferentiableAt ((A.smooth p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at b
  have eq : inc ∘ A.ray y h = radial y ∘ A.F := rfl
  rw [eq,b] at a
  apply (kernel _ _ ne _).mp
  have e := DFunLike.congr_fun a v
  change fderiv ℝ (radial y) (A.F p) (A.tangent p v) =
    mfderiv (𝓡 2) 𝓘(ℝ,Space) inc (A.ray y h p)
      (mfderiv (𝓡 2) (𝓡 2) (A.ray y h) p v) at e
  rw [zero,map_zero] at e
  exact e

/-- Transversality along the ray. -/
def transverse (y u : Space) :=
  ∀ p : S, ∀ t : ℝ, 0 < t → y + t • u = A.F p → u ∉ range (A.tangent p)

lemma regular {y} (h : y ∉ range A.F) (u : Sphere) (tr : A.transverse y u) :
    IsRegularValue (𝓡 2) (𝓡 2) (A.ray y h) u := by
  intro p hp
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) (A.ray y h) p
  have line : A.F p ∈ range A.F ∩ radial y ⁻¹' {(u:Space)} := ⟨⟨p,rfl⟩,congrArg Subtype.val hp⟩
  rw [fibre _ _ _ (mem_sphere_zero_iff_norm.mp u.property)] at line
  obtain ⟨_,t,ht,eq⟩ := line
  have ne := tr p t ht eq
  have diff : A.F p-y = t • (u:Space) := by rw [← eq,add_sub_cancel_left]
  refine isRegularPoint_iff.mpr (LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp ?_)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp (A.proj h p v hv)
  rw [diff,smul_smul] at er
  by_cases z : r*t = 0
  · rw [z,zero_smul] at er
    exact A.inj p (er.symm.trans (map_zero (A.tangent p)).symm)
  exact False.elim (ne ⟨(r*t)⁻¹ • v,by rw [map_smul,← er,inv_smul_smul₀ z]⟩)

theorem count {y} (h : y ∉ range A.F) {u : Space} (hu : ‖u‖ = 1) (tr : A.transverse y u) :
    (hits (range A.F) y u).Finite ∧ A.D y = (hits (range A.F) y u).ncard % 2 := by
  let v : Sphere := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  have regular := A.regular h v tr
  have e : hits (range A.F) y u = A.F '' (A.ray y h ⁻¹' {v}) := by
    rw [← fibre _ _ _ hu]
    ext x
    constructor
    · rintro ⟨⟨p,rfl⟩,hx⟩
      exact ⟨p,Subtype.ext hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,congrArg Subtype.val (show A.ray y h p = v from hp)⟩
  rw [e,Set.ncard_image_of_injective _ A.emb.injective,D,dite_eq_left h]
  exact ⟨(regular.finite_preimage_of_isProperMap rfl (DegreeTwo.isProperMap (A.sm h)
    (A.proper h))).image _,deg₂_eq rfl (A.sm h) (A.proper h) regular⟩

end Embedded

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RayDegree
