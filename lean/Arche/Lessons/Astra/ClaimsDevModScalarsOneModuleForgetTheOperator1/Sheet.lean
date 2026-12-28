import Mathlib
import Arche.Lessons.Next.N9Scalars.FiveDimensions
namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Sheet
open Arche.Lessons.Next.N9Scalars.FiveDimensions
abbrev F := ZMod 3
theorem certificate :
    Nat.card (Mat F) = 19683 ∧ Nat.card (comm F) = 243 ∧ Nat.card (comm2 F) = 9 ∧
    ∀ C : Mat F, C ∈ comm2 F ↔ ∃ a b : F, C = a • (1 : Mat F) + b • A F := by
  rw [comm2_eq, ← Nat.card_congr (coord5 F).toEquiv, ← Nat.card_congr (coord2 F).toEquiv]
  refine ⟨?_,?_,?_,fun C => ?_⟩
  · simp [Mat,Matrix,Nat.card_eq_fintype_card,F,ZMod.card]
  · simp [Nat.card_eq_fintype_card,F,ZMod.card]
  · simp [Nat.card_eq_fintype_card,F,ZMod.card]
  rw [mem_poly,A_eq]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a-b,b,by rw [smul_add,sub_smul]; abel⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a+b,b,by rw [smul_add,add_smul,add_assoc]⟩
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Sheet
