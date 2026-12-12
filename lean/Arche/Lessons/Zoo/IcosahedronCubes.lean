import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronPerpendicular

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
attribute [local instance] vectorAction
attribute [local instance] cellAction

-- cubes
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The direct image action on sets of axes. -/
local instance tripleAction : SMul G (Set (Set V)) :=
  (inferInstance : MulAction G (Set (Set V))).toSMul

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Transport a triple by rotating its three perpendicular axes. -/
theorem moveTriple (g : G) {t : Set (Set V)} (ht : t ∈ triples) : g • t ∈ triples := by
  change (fun a : Set V => g • a) '' t ∈ triples
  refine ⟨Set.image_subset_iff.mpr (fun _ ha => moveAxis g (ht.1 ha)),ht.2.1.image _,
    (Set.ncard_image_of_injective _ (MulAction.injective g)).trans ht.2.2.1,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
  exact movePerp g (ht.2.2.2 ha hb (fun e => ne (e ▸ rfl)))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The eight sign choices are the four diagonal images and their opposites. -/
theorem cubeCorners (x : V) (hx : x ∈ cube) : (φ^2/3:ℝ) • x ∈ points 3 := by
  have move (g : G) : g • c₀ ∈ points 3 :=
    ⟨_,cellMove g baseFace,by rw [centreMove 3 g (finI.subset baseFace.1),faceSum]⟩
  have a : c₀ ∈ points 3 := ⟨_,baseFace,faceSum⟩
  have b := move A
  have c := move B
  have d := move D
  have neg (y : V) (hy : y ∈ points 3) := (cellShell (Or.inr rfl)).neg hy
  have cases : x = ![1,1,1] ∨ x = ![1,-1,-1] ∨ x = ![-1,1,-1] ∨ x = ![-1,-1,1] ∨
      x = ![-1,-1,-1] ∨ x = ![-1,1,1] ∨ x = ![1,-1,1] ∨ x = ![1,1,-1] := by
    simp only [funext_iff,Fin.forall_fin_succ]
    have h := hx 0
    have i := hx 1
    have j := hx 2
    norm_num
    tauto
  have act (g : G) (v : V) : g • v = g.val.val *ᵥ v := rfl
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · convert a using 1; funext i; fin_cases i <;> norm_num [c₀] <;> ring
  · convert b using 1; rw [act]; funext i; fin_cases i <;> norm_num [A,d₁,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · convert c using 1; rw [act]; funext i; fin_cases i <;> norm_num [B,d₂,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · convert d using 1; rw [act]; funext i; fin_cases i <;> norm_num [D,d₃,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · convert neg _ a using 1; funext i; fin_cases i <;> norm_num [c₀] <;> ring
  · convert neg _ b using 1; rw [act]; funext i; fin_cases i <;> norm_num [A,d₁,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · convert neg _ c using 1; rw [act]; funext i; fin_cases i <;> norm_num [B,d₂,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · convert neg _ d using 1; rw [act]; funext i; fin_cases i <;> norm_num [D,d₃,c₀,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The coordinate cube and every image of its face axes. -/
def cubes : Prop := (∀ x ∈ cube, (φ^2/3:ℝ) • x ∈ points 3) ∧
  ∀ t ∈ triples, ∃ g : G, g • T = t

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Any axis determines its unique triple, so moving z suffices. -/
theorem inscribed : cubes := by
  refine ⟨cubeCorners,?_⟩
  intro t ht
  obtain ⟨a,ha⟩ := (Set.ncard_pos ht.2.1).mp (by rw [ht.2.2.1]; decide)
  obtain ⟨g,rfl⟩ := axisOrbit.ge (ht.1 ha)
  exact ⟨g,(uniqueTriple (moveTriple g firstTriple) (show g • line z ∈ g • T from
    ⟨_,Or.inl rfl,rfl⟩)).trans (uniqueTriple ht ha).symm⟩

