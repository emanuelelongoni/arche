import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Block
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem certificate (F : X × Y → Y) (a : X) (b : Y) (L : X × Y →L[ℝ] Y)
    (h : HasFDerivAt F L (a,b)) (B : Y ≃L[ℝ] Y) (hb : ∀ t, L (0,t) = B t) :
    ∃ D : (X × Y) ≃L[ℝ] (X × Y),
      HasFDerivAt (fun z => (z.1,F z)) (D : X × Y →L[ℝ] X × Y) (a,b) ∧
      (∀ s t, D (s,t) = (s,L (s,0) + B t)) ∧
      ∀ s u, D.symm (s,u) = (s,B.symm (u - L (s,0))) := by
  have split (s : X) (t : Y) : L (s,t) = L (s,0) + B t := by
    rw [← hb,← map_add]
    simp
  let D : (X × Y) ≃L[ℝ] (X × Y) :=
    { toFun := fun z => (z.1,L z)
      invFun := fun z => (z.1,B.symm (z.2 - L (z.1,0)))
      left_inv := by rintro ⟨s,t⟩; simp [split s t]
      right_inv := by rintro ⟨s,u⟩; dsimp; rw [split]; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨D,hasFDerivAt_fst.prodMk h,fun s t => Prod.ext rfl (split s t),fun _ _ => rfl⟩
end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Block
