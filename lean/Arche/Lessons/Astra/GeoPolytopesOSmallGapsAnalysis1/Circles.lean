import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Names
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Large

/-! The dodecahedral pentagons of Step 6. The centre is the orthogonal projection of zero onto the supporting plane. Equal short steps subtend exactly one fifth of a turn. The two neighbours at every corner are distinct, ruling out immediate reversal. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circles

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Golden Tables Samples Large Names


open Arche.Lessons.Linear.RotationGroupsOfSolids
local notation "φ" => Real.goldenRatio

theorem normI {x} (hx : x ∈ vertices ico) : ⟪x,x⟫ = φ + 2 := by
  rw [← ico_points] at hx
  obtain ⟨i,rfl⟩ := hx
  have r : ∀ i, product (ptsI i) (ptsI i) = (2,1) := by decide +kernel
  rw [Golden.inner,r]; simp [value,add_comm]

theorem normD {w} (hw : w ∈ vertices dod) : ⟪w,w⟫ = 3 := by
  rw [← dod_points] at hw
  obtain ⟨i,rfl⟩ := hw
  have r : ∀ i, product (ptsD i) (ptsD i) = (3,0) := by decide +kernel
  rw [Golden.inner,r]; norm_num [value]

def centre (x : Space) := ((φ + 1)/(φ + 2)) • x
def radiusSq := 4 / (φ + 2)

theorem plane {x} (hx : x ∈ vertices ico) : ⟪x, centre x⟫ = φ ^ 2 := by
  have h := Real.goldenRatio_pos
  rw [centre,real_inner_smul_right,normI hx,div_mul_cancel₀ _ (by positivity),Real.goldenRatio_sq]

theorem radius {x w} (hx : x ∈ vertices ico) (hw : w ∈ vertices dod)
    (e : ⟪x,w⟫ = φ ^ 2) : dist w (centre x) ^ 2 = radiusSq := by
  have h := Real.goldenRatio_pos
  have wc : ⟪w,centre x⟫ = ((φ+1)/(φ+2))*φ^2 := by
    rw [centre,real_inner_smul_right, real_inner_comm x w,e]
  rw [dist_eq_norm,norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,normD hw,wc,centre,
    real_inner_smul_left,real_inner_smul_right,normI hx,Real.goldenRatio_sq,radiusSq,
    div_mul_cancel₀ _ (show φ + 2 ≠ 0 by positivity)]
  have sq := Real.goldenRatio_sq
  generalize Real.goldenRatio = v at sq h ⊢
  field_simp
  nlinarith [sq]

theorem cos_fifth : Real.cos (2 * π / 5) = (φ - 1)/2 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
  have e : (1 + Real.sqrt 5) / 4 = φ / 2 := by unfold Real.goldenRatio; ring
  rw [e]
  nlinarith [Real.goldenRatio_sq]

theorem steps {x a b} (hx : x ∈ vertices ico) (ha : a ∈ vertices dod) (hb : b ∈ vertices dod)
    (ea : ⟪x,a⟫ = φ ^ 2) (eb : ⟪x,b⟫ = φ ^ 2) (e : dist a b = 2/φ) :
    ∠ a (centre x) b = 2 * π / 5 := by
  have r := radius hx ha ea
  have d := radius hx hb eb
  have same := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d.trans r.symm)
  have h := Real.goldenRatio_pos
  have size : (2 / φ) ^ 2 = (2 - 2 * Real.cos (2 * π / 5)) * radiusSq := by
    rw [cos_fifth,radiusSq,div_pow (2 : ℝ) φ,Real.goldenRatio_sq]
    have sq := Real.goldenRatio_sq
    generalize Real.goldenRatio = v at sq h ⊢
    field_simp
    nlinarith [sq]
  have law := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    a (centre x) b
  rw [same,e] at law
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩
  · exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  · apply mul_left_cancel₀ (show radiusSq ≠ 0 by unfold radiusSq; positivity)
    rw [← r] at size ⊢
    linarith

def FifthTurns : Prop :=
  2 / φ < 2 ∧ ∀ x ∈ vertices ico, ⟪x, centre x⟫ = φ ^ 2 ∧
    ∀ a ∈ vertices dod, ⟪x,a⟫ = φ ^ 2 → dist a (centre x) ^ 2 = radiusSq ∧
      ∀ b ∈ vertices dod, ⟪x,b⟫ = φ ^ 2 → dist a b = 2/φ →
        ∠ a (centre x) b = 2 * π / 5

theorem fifth_turns : FifthTurns :=
  ⟨(div_lt_iff₀ Real.goldenRatio_pos).mpr (by linarith [Real.one_lt_goldenRatio]),
    fun _ hx => ⟨plane hx,fun _ ha ea =>
      ⟨radius hx ha ea,fun _ hb eb e => steps hx ha hb ea eb e⟩⟩⟩

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circles
