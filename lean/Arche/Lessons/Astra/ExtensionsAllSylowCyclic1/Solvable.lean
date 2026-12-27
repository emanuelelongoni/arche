import Mathlib

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Solvable
open scoped IsMulCommutative
open Subgroup

variable (G : Type*) [Group G] [Finite G] [IsZGroup G]

omit [Finite G] in
lemma subgroup (H : Subgroup G) : IsZGroup H :=
  IsZGroup.of_injective H.subtype_injective

lemma quotient (N : Subgroup G) [N.Normal] : IsZGroup (G ⧸ N) :=
  IsZGroup.of_surjective (QuotientGroup.mk'_surjective N)

lemma by_order (G : Type*) [Group G] [Finite G] [IsZGroup G] : Group.IsSolvable G := by
  by_cases h : Nat.card G = 1
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    exact Group.isSolvable_of_comm (fun x y => Subsingleton.elim _ _)
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime h
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have cyc := IsZGroup.isZGroup p hp P
  let K := (MonoidHom.transferSylow P (cyc.normalizer_le_centralizer rfl)).ker
  have comp : K.IsComplement' P := cyc.isComplement' rfl
  have lt : Nat.card K < Nat.card G := by
    have nt := P.ne_bot_of_dvd_card (Nat.card G).minFac_dvd
    have gt : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr
      (P.toSubgroup.nontrivial_iff_ne_bot.mpr nt)
    have hK := Nat.card_pos (α := K)
    have eq := K.card_mul_index
    rw [comp.symm.index_eq_card] at eq
    nlinarith
  have quo : IsCyclic (G ⧸ K) :=
    isCyclic_of_surjective _ comp.symm.QuotientMulEquiv.symm.surjective
  have sq : Group.IsSolvable (G ⧸ K) := Group.isSolvable_of_comm mul_comm
  have sk : Group.IsSolvable K := @by_order K _ _ (subgroup G K)
  exact (Group.isSolvable_iff_subgroup_quotient K).mpr ⟨sk,sq⟩
termination_by Nat.card G

theorem certificate :
    (∀ H : Subgroup G, IsZGroup H) ∧
    (∀ N : Subgroup G, ∀ [N.Normal], IsZGroup (G ⧸ N)) ∧ Group.IsSolvable G :=
  ⟨subgroup G, fun N _ => quotient G N, by_order G⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Solvable
