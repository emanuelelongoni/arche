import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circles
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Small
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Large
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Similarity

/-! geo.polytopes.regular-solids.proof. Classification by angles, five coordinate realizations by supporting polygons, and uniqueness from the pattern and rigidity. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Five

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Golden Tables Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Small Large Names Rims Similarity


open Arche.Lessons.Linear.RotationGroupsOfSolids
local notation "φ" => Real.goldenRatio

theorem tetrahedron : Realizes (vertices tetra) 3 3 (2 * Real.sqrt 2) := by
  rw [← tetra_points]
  apply realize checkedT (by positivity)
  · norm_num [value,mul_pow,Real.sq_sqrt]
  · rw [triangle]; norm_num [value,mul_pow,Real.sq_sqrt]

theorem octahedron : Realizes (vertices oct) 3 4 (Real.sqrt 2) := by
  rw [← oct_points]
  apply realize checkedO (by positivity)
  · norm_num [value,Real.sq_sqrt]
  · rw [triangle]; norm_num [value,Real.sq_sqrt]

theorem hexahedron : Realizes (vertices cube) 4 3 2 := by
  rw [← cube_points]
  apply realize checkedC (by positivity)
  · norm_num [value]
  · rw [square_chord]; norm_num [value]

/-- Step 4. Each orientation of the table is also checked with all its
equality cases by the supports fields of checkedI and checkedD. -/
theorem one_table : ∀ w ∈ vertices dod, ∀ x ∈ vertices ico, ⟪w,x⟫ ≤ φ ^ 2 := by
  rw [← dod_points,← ico_points]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  have t := (level checkedI i j).1
  unfold normal at t
  rw [real_inner_smul_left,inv_mul_le_iff₀ (positivity_test checkedI.many.2.2.2),mul_one] at t
  change ⟪vec (Samples.ptsD i),vec (Samples.ptsI j)⟫ ≤ value (1,1) at t
  rw [Real.goldenRatio_sq,add_comm]
  simpa [value] using t

theorem icosahedron : Realizes (vertices ico) 3 5 2 := by
  rw [← ico_points]
  apply realize checkedI (by positivity)
  · norm_num [value]
  · rw [triangle]; norm_num [value]

theorem dodecahedron : Realizes (vertices dod) 5 3 (2 / φ) := by
  rw [← dod_points]
  have pos := Real.goldenRatio_pos
  apply realize checkedD (by positivity)
  · rw [div_pow,eq_div_iff (pow_ne_zero 2 pos.ne'),Real.goldenRatio_sq]
    norm_num [value]
    nlinarith [Real.goldenRatio_sq]
  · rw [pentagon,div_pow (2 : ℝ) φ,← mul_div_assoc,mul_comm (φ ^ 2),mul_div_cancel_right₀ _ (pow_ne_zero 2 pos.ne')]
    norm_num [value]

/-- All five models, including the actual vertex sets and the edge lengths. -/
def Models : Prop :=
  Realizes (vertices tetra) 3 3 (2 * Real.sqrt 2) ∧
  Realizes (vertices oct) 3 4 (Real.sqrt 2) ∧
  Realizes (vertices cube) 4 3 2 ∧
  Realizes (vertices ico) 3 5 2 ∧
  Realizes (vertices dod) 5 3 (2 / φ)

universe u

/-- The short version of Step 2 does not need coordinates. -/
theorem complete_family {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {P : Solid W} (S : Set (Facet P)) (ne : S.Nonempty)
    (other : ∀ F ∈ S, ∀ e : Edge P, e.val ⊆ F.val → ∃ G ∈ S, G ≠ F ∧ e.val ⊆ G.val) :
    S = univ := by
  let listed (x : Flag P) := x.f ∈ S
  have hc : Shared.Holds (Exchanges.c P) listed := by
    apply Shared.holds
    intro x h
    obtain ⟨G,hG,d,sub⟩ := other x.f h x.e x.ef
    let y : Flag P := ⟨x.v,x.e,G,x.ve,sub⟩
    rcases Exchanges.by_c x y rfl rfl with he|he
    · exact (d (congrArg Flag.f he)).elim
    · unfold listed; rw [← he]; exact hG
  obtain ⟨F,m⟩ := ne
  obtain ⟨x,hx⟩ := Exchanges.onto_f F
  apply eq_univ_of_forall
  intro G
  obtain ⟨y,hy⟩ := Exchanges.onto_f G
  have start : listed x := by unfold listed; rwa [hx]
  have done := ((Paths.flags P).connected listed (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    hc x y).mp start
  exact hy ▸ (show y.f ∈ S from done)

/-- Parts (a), (b), (c). A and C allow the solid to sit in any
finite-dimensional real inner-product space. -/
theorem certificate :
    (∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      {P : Solid W} {p q : ℕ} {s : ℝ}, IsRegular P p q s →
      Arche.Lessons.Reflections.Platonic.pairs p q) ∧
    Models ∧
    (∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      {P Q : Solid W} {p q : ℕ} {s t : ℝ},
      IsRegular P p q s → IsRegular Q p q t → Frame.Similar P Q) ∧
    (∀ w ∈ vertices dod, ∀ x ∈ vertices ico, ⟪w,x⟫ ≤ φ ^ 2) ∧
    Circles.FifthTurns ∧
    (∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {P : Solid W} (S : Set (Facet P)), S.Nonempty →
      (∀ F ∈ S, ∀ e : Edge P, e.val ⊆ F.val → ∃ G ∈ S, G ≠ F ∧ e.val ⊆ G.val) → S = univ) ∧
    (∀ {k : ℕ} {X : Set Space} {c : Fin k → Space}, X.Finite →
      dim (convexHull ℝ X) = 3 → Test X c → (Complete X c ↔ 0 < k)) := by
  refine ⟨?_,⟨tetrahedron,octahedron,hexahedron,icosahedron,dodecahedron⟩,?_,one_table,Circles.fifth_turns,?_,?_⟩
  · intro W _ _ _ P p q s h; exact classification h
  · intro W _ _ _ P Q p q s t a b; exact unique_form a b
  · intro W _ _ _ P S ne g; exact complete_family S ne g
  · intro k X c h d t; exact criterion h d t

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Five
