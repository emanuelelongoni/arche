import Arche.Lessons.Zoo.CubeRotations
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Geometry
open Matrix Arche.Lessons.Linear RotationGroupsOfSolids Arche.Lessons.Zoo.CubeRotations
local notation "V" => (Fin 3 → ℝ)

lemma card : Nat.card (Rot oct) = 24 := by rw [← cubeStep.1]; exact order

private lemma frame {a b : V} (ha : a ∈ oct) (hb : b ∈ oct) (hab : a ⬝ᵥ b = 0) :
    ∃! g : Rot oct, g.val.val *ᵥ e 0 = a ∧ g.val.val *ᵥ e 1 = b := by
  rw [← cubeStep.1]
  simp only [e,mulVec_single_one]
  obtain ⟨g,h⟩ := pairBijective.2 ⟨⟨a,ha⟩,⟨b,hb,other ha hab⟩⟩
  refine ⟨g,⟨congrArg (fun p => p.1.val) h,congrArg (fun p => p.2.val) h⟩,?_⟩
  rintro k ⟨x,y⟩
  apply pairBijective.1
  rw [h]
  apply Sigma.ext (Subtype.ext x)
  exact Subtype.heq_iff_coe_eq (by rw [show (readPair k).1 = ⟨a,ha⟩ from Subtype.ext x]; intros; rfl) |>.mpr y

lemma sharp {a b c d : V} (ha : a ∈ oct) (hb : b ∈ oct) (hc : c ∈ oct) (hd : d ∈ oct)
    (hab : a ⬝ᵥ b = 0) (hcd : c ⬝ᵥ d = 0) :
    ∃! g : Rot oct, g.val.val *ᵥ a = c ∧ g.val.val *ᵥ b = d := by
  obtain ⟨x,⟨xa,xb⟩,_⟩ := frame ha hb hab
  obtain ⟨y,⟨yc,yd⟩,u⟩ := frame hc hd hcd
  have test (g : Rot oct) (i : Fin 3) :
      g.val.val *ᵥ (x.val.val *ᵥ e i) = (g*x).val.val *ᵥ e i := mulVec_mulVec _ _ _
  refine ⟨y*x⁻¹,?_,?_⟩
  · dsimp only
    rw [← xa,← xb,test,test,inv_mul_cancel_right]
    exact ⟨yc,yd⟩
  intro g h
  rw [← xa,← xb,test,test] at h
  exact eq_mul_inv_of_mul_eq (u _ h)
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Geometry
