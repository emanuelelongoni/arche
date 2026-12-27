import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orbit

open Matrix

abbrev Nonzero := {v : Fin 3 → ZMod 2 // v ≠ 0}

/-- Restriction of matrix multiplication to nonzero columns. -/
noncomputable def act : GL (Fin 3) (ZMod 2) →* Equiv.Perm Nonzero where
  toFun A := (GeneralLinearGroup.toLin A).toLinearEquiv.toEquiv.subtypeEquiv
    (p := fun v => v ≠ 0) (by
      intro v
      exact ((GeneralLinearGroup.toLin A).toLinearEquiv.map_ne_zero_iff).symm)
  map_one' := by
    ext v : 2
    change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v.val = v.val
    rw [one_mulVec]
  map_mul' A B := by
    ext v : 2
    change ((A * B).val *ᵥ v.val) = A.val *ᵥ B.val *ᵥ v.val
    rw [mulVec_mulVec, GeneralLinearGroup.coe_mul]

lemma act_apply (A : GL (Fin 3) (ZMod 2)) (v : Nonzero) :
    (act A v).val = A.val *ᵥ v.val := rfl

lemma faithful : Function.Injective act := by
  intro A B e
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have nz : (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  exact congrArg (fun σ : Equiv.Perm Nonzero => (σ ⟨Pi.single i 1, nz⟩).val) e

/-- An order-seven matrix acts by a single cycle moving every nonzero vector. -/
theorem single_cycle (A : GL (Fin 3) (ZMod 2)) (h : orderOf A = 7) :
    Fintype.card Nonzero = 7 ∧ (act A).IsCycle ∧
    (act A).supportFinset = Finset.univ ∧
    ∀ v : Nonzero, (act A v).val = A.val *ᵥ v.val := by
  have card : Fintype.card Nonzero = 7 := by
    rw [Fintype.card_subtype_compl (fun v : Fin 3 → ZMod 2 => v = 0)]
    simp [ZMod.card]
  have ord : orderOf (act A) = Fintype.card Nonzero :=
    (orderOf_injective act faithful A).trans (h.trans card.symm)
  have cycle := Equiv.Perm.isCycle_of_prime_order'' (by rw [card]; decide) ord
  exact ⟨card, cycle, Finset.eq_univ_of_card _ (cycle.orderOf.symm.trans ord), act_apply A⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orbit
