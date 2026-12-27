import Mathlib

namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Exponent

open scoped commutatorElement

theorem kills {G : Type*} [Group G] [(Subgroup.center G).FiniteIndex] {g : G}
    (h : g ∈ commutator G) : g ^ (Subgroup.center G).index = 1 := by
  -- The transfer into the centre is the index-th power homomorphism.
  let V := MonoidHom.transferCenterPow G
  have le : commutator G ≤ V.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩
    change V ⁅a,b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (V b).property (V a))
  have hV : V g = 1 := le h
  rw [← MonoidHom.transferCenterPow_apply]
  exact congrArg Subtype.val hV

/-- The same exponent conclusion fails for the ambient group. -/
theorem ambient :
    (Subgroup.center (Multiplicative ℤ × Equiv.Perm (Fin 3))).index = 6 ∧
    ∀ n : ℕ, 0 < n →
      ((Multiplicative.ofAdd (1 : ℤ), (1 : Equiv.Perm (Fin 3))) ^ n) ≠ 1 := by
  constructor
  · have h : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
      have all : ∀ z : Equiv.Perm (Fin 3), (∀ g, g * z = z * g) → z = 1 := by decide
      exact bot_unique fun z hz => all z (Subgroup.mem_center_iff.mp hz)
    rw [Subgroup.center_prod, Subgroup.index_prod, h, Subgroup.center_eq_top,
      Subgroup.index_top, Subgroup.index_bot, one_mul, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  · intro n hn h
    have e := congrArg (fun x : Multiplicative ℤ × Equiv.Perm (Fin 3) => x.1.toAdd) h
    simp [hn.ne'] at e


theorem certificate : (type_of% (@kills)) ∧ (type_of% ambient) := ⟨@kills,ambient⟩
end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Exponent
