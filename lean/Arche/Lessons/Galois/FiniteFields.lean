/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Joey van Langen, Casper Putz
-/
import Mathlib
-- Adapted from Mathlib.FieldTheory.Finite.Basic.
namespace Arche.Lessons.Galois.FiniteFields
open Finset Polynomial FiniteField
variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]
local notation "q" => Fintype.card K

/-- fld.frobenius.finite.proof -/
theorem powers : ∃ φ : L ≃ₐ[K] L, (∀ x, φ x = x ^ q) ∧
    orderOf φ = Module.finrank K L ∧
    Function.Bijective (fun n : Fin (Module.finrank K L) => φ ^ n.val) := by
  have := Module.finite_of_finite K (M := L)
  have := Fintype.ofFinite L
  let power : L →ₐ[K] L := {
    __ := powMonoidHom q
    map_zero' := zero_pow Fintype.card_pos.ne'
    map_add' _ _ := by
      obtain ⟨p, _, _, hp, card_eq⟩ := FiniteField.card' K
      have : CharP L p := charP_of_injective_algebraMap' K p
      have : ExpChar L p := .prime hp
      simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, powMonoidHom_apply, card_eq]
      exact add_pow_expChar_pow ..
    commutes' _ := by simp [← map_pow, pow_card] }
  let φ : L ≃ₐ[K] L := AlgEquiv.ofBijective power
    (Finite.injective_iff_bijective.mp power.injective)
  have act : ⇑φ = (· ^ q) := rfl
  have ord : orderOf φ = Module.finrank K L := by
    apply (orderOf_eq_iff Module.finrank_pos).mpr
    refine ⟨DFunLike.ext _ _ fun x ↦ ?_, fun m lt pos eq ↦ ?_⟩
    · simp_rw [AlgEquiv.coe_pow, act, pow_iterate, AlgEquiv.one_apply,
        ← Module.card_eq_pow_finrank, pow_card]
    have := card_le_degree_of_subset_roots (R := L) (p := X ^ q ^ m - X) (Z := univ) fun x _ ↦ by
      simp_rw [mem_roots', IsRoot, eval_sub, eval_pow, eval_X]
      have := congr($eq x)
      rw [AlgEquiv.coe_pow, act, pow_iterate, AlgEquiv.one_apply, ← sub_eq_zero] at this
      refine ⟨fun h ↦ ?_, this⟩
      simpa [Fintype.one_lt_card.ne, pos.ne, eqComm] using congr($(h).coeff 1)
    refine this.not_gt (((natDegree_sub_le ..).trans_eq ?_).trans_lt <|
      (Nat.pow_lt_pow_right Fintype.one_lt_card lt).trans_eq Module.card_eq_pow_finrank.symm)
    simp [Nat.one_le_pow _ _ Fintype.card_pos]
  refine ⟨φ, fun _ => rfl, ord, ?_⟩
  let e := (finCongr ord).symm.trans (finEquivPowers (orderOf_pos_iff.mp
    (ord.symm ▸ Module.finrank_pos)))
  apply (Subtype.val_injective.comp e.injective).bijective_of_nat_card_le
  rw [Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv]
  exact (card_algHom_le_finrank K L L).trans_eq (by simp)
end Arche.Lessons.Galois.FiniteFields
