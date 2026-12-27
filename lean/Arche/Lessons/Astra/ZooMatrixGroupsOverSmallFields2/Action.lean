import Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orbit

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Action

open Matrix ClaimsDevLinCanonicalCyclicSixOf1.Orbit

theorem action :
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    Nat.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 ∧
    ∃ ρ : GL (Fin 3) (ZMod 2) →* Equiv.Perm {v : Fin 3 → ZMod 2 // v ≠ 0},
      Function.Injective ρ ∧ ∀ A v, (ρ A v).val = A.val *ᵥ v.val := by
  refine ⟨?_, ?_, act, faithful, act_apply⟩
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_three]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : Fin 3 → ZMod 2 => v = 0)]
    simp [ZMod.card]

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Action
