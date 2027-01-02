import Arche.Lessons.Astra.SolvableSchurZassenhaus1.Average
import Arche.Lessons.Solvable.ClimbAChiefSeries

namespace Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall
open Subgroup MulAction
open Arche.Lessons.Astra.SolvableSchurZassenhaus1
open Arche.Lessons.Solvable.ClimbAChiefSeries (complement_eq_stabilizer)

variable {G : Type*} [Group G]

def Result (A : Subgroup G) : Prop :=
  (∃ K, A.IsComplement' K) ∧
  (∀ K K' : Subgroup G, A.IsComplement' K → A.IsComplement' K' →
    ∃ a : A, K.map (MulAut.conj a.val).toMonoidHom = K') ∧
  (∀ K : Subgroup G, A.IsComplement' K ↔ Nat.card K = A.index)

variable [Finite G] (A : Subgroup G)

lemma by_order (hc : Nat.Coprime (Nat.card A) A.index) (K : Subgroup G) :
    A.IsComplement' K ↔ Nat.card K = A.index := by
  refine ⟨fun h => h.symm.index_eq_card.symm,fun hk => ?_⟩
  -- The intersection order divides both coprime orders. Multiplication
  -- is then injective, with source and target of the same size.
  exact isComplement'_of_card_mul_and_disjoint (by rw [hk,A.card_mul_index])
    (disjoint_of_coprime_natCard (by rwa [hk]))

variable [A.Normal] [IsMulCommutative A]

omit [Finite G] [IsMulCommutative A] in
private lemma normalized :
    ∃ s : G ⧸ A → G, (∀ x, QuotientGroup.mk' A (s x) = x) ∧ s 1 = 1 := by
  classical
  refine ⟨fun x => if x = 1 then 1 else Quotient.out x,fun x => ?_,by simp⟩
  dsimp only
  split
  · next h => rw [map_one,h]
  · exact QuotientGroup.out_eq' _

/-- Average the factor set and then the difference of two splittings.
The additive cochains in the lesson are written multiplicatively in A. -/
theorem average (hc : Nat.Coprime (Nat.card A) A.index) : Result A := by
  classical
  let _ := Fintype.ofFinite (G ⧸ A)
  refine ⟨?_,?_,by_order A hc⟩
  · obtain ⟨s,hs,_⟩ := normalized A
    rw [index_eq_card,Nat.card_eq_fintype_card (α := G ⧸ A)] at hc
    -- correct takes the product of the defects over the last variable,
    -- extracts its index-th root and corrects s by its inverse.
    obtain ⟨t,ht⟩ := Average.correct hc s hs
    exact ⟨t.range,Average.from_section t ht⟩
  · intro K K' hK hK'
    obtain ⟨s,hs,rfl⟩ := Average.to_section hK
    obtain ⟨t,ht,rfl⟩ := Average.to_section hK'
    rw [index_eq_card,Nat.card_eq_fintype_card (α := G ⧸ A)] at hc
    -- The derivation x ↦ t x * (s x)⁻¹ is principal by the same averaging.
    obtain ⟨a,ha⟩ := Average.average_two hc s t hs ht
    refine ⟨a,?_⟩
    rw [← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun x => (ha x).symm)

open MulOpposite Subgroup.leftTransversals
open scoped IsMulCommutative

-- Use inverse representatives: a transversal R is stored as R⁻¹.
-- Thus left translation by g acts by right multiplication by g⁻¹,
-- and diff(S⁻¹,R⁻¹) multiplies s_X r_X⁻¹, indexed by the inverse cosets.
private noncomputable def delta (R S : A.LeftTransversal) : A :=
  diff (MonoidHom.id A) S R

private lemma shift (R : A.LeftTransversal) (a : A) :
    delta A R (op (a.val⁻¹) • R) = a ^ A.index := by
  change diff (MonoidHom.id A) (op ((a⁻¹ : A) : G) • R) R = _
  rw [← diff_inv,smul_diff',diff_self,one_mul,inv_pow,inv_inv]

private lemma regular (hc : Nat.Coprime (Nat.card A) A.index) (α β : A.QuotientDiff) :
    ∃! a : A, a • α = β := by
  refine Quotient.inductionOn α ?_
  intro R
  refine Quotient.inductionOn β ?_
  intro S
  -- The product identity for diff says two classes agree precisely
  -- when their differences from the fixed base R agree.
  have compare (U : A.LeftTransversal) :
      (Quotient.mk'' U : A.QuotientDiff) = Quotient.mk'' S ↔ delta A R U = delta A R S := by
    change _ ↔ diff (MonoidHom.id A) U R = diff (MonoidHom.id A) S R
    rw [← diff_mul_diff (MonoidHom.id A) U S R,mul_eq_right]
    exact ⟨fun h => Quotient.exact' h,fun h => Quotient.sound' h⟩
  have criterion (a : A) :
      (Quotient.mk'' (op (a.val⁻¹) • R) : A.QuotientDiff) = Quotient.mk'' S ↔
        a ^ A.index = delta A R S := by
    rw [← shift A R a]
    exact compare _
  let a := (powCoprime hc).symm (delta A R S)
  have ha : a ^ A.index = delta A R S := (powCoprime hc).apply_symm_apply _
  refine ⟨a,(criterion a).mpr ha,fun b hb => (powCoprime hc).injective ?_⟩
  exact ((criterion b).mp hb).trans ha.symm

theorem transversals (hc : Nat.Coprime (Nat.card A) A.index) : Result A := by
  have stab (α : A.QuotientDiff) : A.IsComplement' (stabilizer G α) := by
    apply isComplement'_stabilizer
    · intro a ha
      exact (regular A hc α α).unique ha (one_smul _ _)
    · intro g
      exact (regular A hc (g • α) α).exists
  refine ⟨⟨_,stab default⟩,?_,by_order A hc⟩
  intro K K' hK hK'
  obtain ⟨α,rfl⟩ := complement_eq_stabilizer hc hK
  obtain ⟨β,rfl⟩ := complement_eq_stabilizer hc hK'
  obtain ⟨a,ha,_⟩ := regular A hc α β
  refine ⟨a,?_⟩
  rw [← ha]
  exact (stabilizer_smul_eq_stabilizer_map_conj (a : G) α).symm

end Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall
