import Mathlib
import Arche.Lessons.Catalogue.Actions.OrbitsAndPairs

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Averages
noncomputable section

open MulAction Arche.Lessons.Catalogue.Actions.OrbitsAndPairs
open scoped Classical
variable (G X : Type*) [Group G] [Fintype G] [MulAction G X]

theorem letters [Fintype X] [Nonempty X] :
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, (Nat.card (fixedBy X g) : ℚ) = 1 :=
  ((orbitsOnPairs (G := Equiv.Perm X) (X := X)).2.2.2.2
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩ inferInstance).1

theorem pairs [Finite X] :
    1 / (Nat.card G : ℚ) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) ^ 2 =
      Nat.card (orbitRel.Quotient G (X × X)) :=
  (orbitsOnPairs (G := G) (X := X)).2.1.symm

theorem variance [Fintype X] [Nontrivial X] :
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, (Nat.card (fixedBy X g) : ℚ) ^ 2 = 2 ∧
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, ((Nat.card (fixedBy X g) : ℚ) - 1) ^ 2 = 1 := by
  have tr : IsPretransitive (Equiv.Perm X) X :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  have h := (orbitsOnPairs (G := Equiv.Perm X) (X := X)).2.2.2
  have two := (h.1 tr (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)).2.mpr
  have r : Nat.card (orbitRel.Quotient (Equiv.Perm X) (X × X)) = 2 := by
    apply two
    intro x y u v hxy huv
    let s := Equiv.swap x u
    have e : s x = u := Equiv.swap_apply_left x u
    have ne : u ≠ s y := e ▸ s.injective.ne hxy
    refine ⟨s.trans (Equiv.swap (s y) v), ?_, Equiv.swap_apply_left _ _⟩
    change Equiv.swap (s y) v (s x) = u
    rw [e, Equiv.swap_apply_of_ne_of_ne ne huv]
  rw [pairs, (h.2 tr inferInstance).2, r]
  norm_num

private lemma total [Finite X] :
    ∑ g : G, Nat.card (fixedBy X g) = Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Quotient (orbitRel G X))
  simpa only [← Nat.card_eq_fintype_card] using
    sum_card_fixedBy_eq_card_orbits_mul_card_group G X

omit [Fintype G] in
private lemma identityCount :
    Nat.card (fixedBy X (1 : G)) = Nat.card X := by
  simp [fixedBy]

theorem somebody [Nontrivial X] [IsPretransitive G X] :
    ∃ g : G, ∀ x : X, g • x ≠ x := by
  let a := Classical.arbitrary X
  have : Finite X := Finite.of_surjective (fun g : G => g • a) (exists_smul_eq G a)
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk'' a⟩
  have one : Nat.card (orbitRel.Quotient G X) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  by_contra! h
  have lt : (∑ _ : G, 1) < ∑ g : G, Nat.card (fixedBy X g) := by
    refine Finset.sum_lt_sum (fun g _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · obtain ⟨x, hx⟩ := h g
      have : Nonempty (fixedBy X g) := ⟨⟨x, hx⟩⟩
      exact Nat.card_pos
    · rw [identityCount]
      exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [total G X, one, Nat.card_eq_fintype_card] at lt
  simp at lt

theorem only_e [Finite X] :
    (Nat.card (orbitRel.Quotient G X) : ℚ) = Nat.card X / (Nat.card G : ℚ) ↔
      ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ← Nat.cast_mul,
    Nat.cast_inj, ← total, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
    identityCount, Nat.add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [fixedBy, Set.eq_empty_iff_forall_notMem, Set.not_infinite.mpr (Set.toFinite _)]


end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Averages
