import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Transfer

/-! Three-dimensional Euclidean coordinates on the affine span, followed by uniform scaling. An isometry in these coordinates lifts to the surrounding space. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Frame

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Pattern Transfer


variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (P Q : Solid W) {r : ℝ}

abbrev directions := vectorSpan ℝ P.body

def origin : W := (Classical.arbitrary (Flag P)).v.val

theorem start : origin P ∈ P.body := (Classical.arbitrary (Flag P)).v.property.1

def basis : directions P ≃ₗᵢ[ℝ] Space :=
  (stdOrthonormalBasis ℝ (directions P)).equiv (stdOrthonormalBasis ℝ Space)
    (finCongr (by rw [finrank_euclideanSpace_fin]; exact P.three))

def readVec : W →ₗ[ℝ] Space :=
  (basis P).toLinearEquiv.toLinearMap.comp (directions P).orthogonalProjectionOnto.toLinearMap

def liftVec : Space →ₗᵢ[ℝ] W :=
  (directions P).subtypeₗᵢ.comp (basis P).symm.toLinearIsometry

def shift (r : ℝ) : W →ᵃ[ℝ] Space where
  toFun x := r • readVec P (x - origin P)
  linear := r • readVec P
  map_vadd' x v := by simp [add_sub_assoc,smul_add]

def back (r : ℝ) : Space →ᵃ[ℝ] W where
  toFun y := r⁻¹ • liftVec P y + origin P
  linear := r⁻¹ • (liftVec P).toLinearMap
  map_vadd' y v := by simp [smul_add,add_assoc]

theorem read_sub (x : directions P) : readVec P x.val = basis P x := by
  change basis P ((directions P).orthogonalProjectionOnto x.val) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem recover (hr : 0 < r) : LeftInvOn (back P r) (shift P r) P.body := by
  intro x hx
  let v : directions P := ⟨x - origin P, vsub_mem_vectorSpan ℝ hx (start P)⟩
  change r⁻¹ • liftVec P (r • readVec P v.val) + origin P = x
  rw [read_sub,map_smul,inv_smul_smul₀ hr.ne']
  change ((basis P).symm (basis P v)).val + origin P = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact sub_add_cancel _ _

theorem metric (hr : 0 < r) {x y : W} (hx : x ∈ P.body) (hy : y ∈ P.body) :
    dist (shift P r x) (shift P r y) = r * dist x y := by
  let a : directions P := ⟨x - origin P,vsub_mem_vectorSpan ℝ hx (start P)⟩
  let b : directions P := ⟨y - origin P,vsub_mem_vectorSpan ℝ hy (start P)⟩
  change dist (r • readVec P a.val) (r • readVec P b.val) = _
  rw [read_sub,read_sub,dist_smul₀,Real.norm_of_nonneg hr.le,(basis P).isometry.dist_eq]
  change r * dist (x - origin P) (y - origin P) = _
  rw [dist_sub_right]

def model (hr : 0 < r) : Solid Space :=
  ⟨shift P r '' P.body,poly_image _ P.poly,(dim_image (recover P hr)).trans P.three⟩

theorem transport (hr : 0 < r) :
    ∃ φ : Vertex P ≃ Vertex (model P hr), Preserves φ ∧
      ∀ x y, dist (φ x).val (φ y).val = r * dist x.val y.val := by
  obtain ⟨φ,h,j⟩ := change (Q := model P hr) (P := P) (recover P hr) rfl
  exact ⟨φ,h,fun x y => by rw [j,j,metric P hr x.property.1 y.property.1]⟩

/-- Similarity in the order of the statement. -/
def Similar : Prop :=
  ∃ (g : W → W) (a : ℝ), Isometry g ∧ 0 < a ∧ (fun x => a • g x) '' P.body = Q.body

theorem lift_similarity (hr : 0 < r) (g : Space → Space) (hg : Isometry g)
    (hi : g '' (model P one_pos).body = (model Q hr).body) : Similar P Q := by
  let u := hg.affineIsometryOfStrictConvexSpace
  let L : directions P →ₗᵢ[ℝ] W := (liftVec Q).comp
    (u.linearIsometry.comp (basis P).toLinearIsometry)
  let a := liftVec Q (g 0) + r • origin Q
  let f (x : W) := L.extend (x - origin P) + a
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    unfold f
    rw [dist_add_right, L.extend.isometry.dist_eq, dist_sub_right]
  refine ⟨f,r⁻¹,iso,inv_pos.mpr hr,?_⟩
  have agree : EqOn (fun x => r⁻¹ • f x) (fun x => back Q r (g (shift P 1 x))) P.body := by
    intro x hx
    let v : directions P := ⟨x - origin P, vsub_mem_vectorSpan ℝ hx (start P)⟩
    have slope : u.linearIsometry (basis P v) = g (basis P v) - g 0 := by
      have e := u.toAffineMap.linear_apply_vsub (basis P v) 0
      rw [vsub_eq_sub,sub_zero] at e
      exact e
    change r⁻¹ • (L.extend v.val + a) = r⁻¹ • liftVec Q (g ((1:ℝ) • readVec P v.val)) + origin Q
    rw [L.extend_apply,read_sub,one_smul]
    change r⁻¹ • (liftVec Q (u.linearIsometry (basis P v)) + (liftVec Q (g 0) + r • origin Q)) = _
    rw [slope,map_sub,← add_assoc,sub_add_cancel,smul_add,inv_smul_smul₀ hr.ne']
  rw [image_congr agree, ← image_image (back Q r) (fun x => g (shift P 1 x)), ← image_image g (shift P 1)]
  change back Q r '' (g '' (model P one_pos).body) = _
  rw [hi]
  exact (recover Q hr).image_image

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Frame
