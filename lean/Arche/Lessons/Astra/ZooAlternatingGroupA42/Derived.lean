import Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups

namespace Arche.Lessons.Astra.ZooAlternatingGroupA42.Derived
open Arche.Lessons.Astra.ZooAlternatingGroupA41
open Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes
open Arche.Drills.Claims.AlternatingFour (A4 card_a4 order_c)
open Arche.Lessons.CertFour.PermSmall.Shared (VA card_VA)
open scoped commutatorElement Pointwise

local instance normalV : VA.Normal := (Subgroups.byLattice VA).mpr (.inr (.inl rfl))

lemma cardQ : Nat.card (A4 ⧸ VA) = 3 := by
  have m : Nat.card (A4 ⧸ VA) * Nat.card VA = Nat.card A4 := VA.index_mul_card
  rw [card_VA, card_a4] at m
  omega

lemma derived (cy : IsCyclic (A4 ⧸ VA)) : commutator A4 = VA := by
  have small : commutator A4 ≤ VA := by
    have h := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' VA)
    rwa [QuotientGroup.ker_mk'] at h
  have nontrivial : commutator A4 ≠ ⊥ := by
    have h : ⁅x,a⁆ ∈ commutator A4 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have eq : ⁅x,a⁆ = b := by decide +kernel
    intro e
    rw [e, eq, Subgroup.mem_bot] at h
    exact (show b ≠ 1 by decide +kernel) h
  rcases (Subgroups.byLattice (commutator A4)).mp inferInstance with e|e|e
  · exact (nontrivial e).elim
  · exact e
  · have h : VA = ⊤ := top_unique (e ▸ small)
    have u := card_VA
    rw [h,Subgroup.card_top,card_a4] at u
    contradiction

theorem certificate :
    VA.Normal ∧ commutator A4 = VA ∧ Nat.card (A4 ⧸ VA) = 3 ∧ IsCyclic (A4 ⧸ VA) ∧
    Nonempty ((A4 ⧸ VA) ≃* Multiplicative (ZMod 3)) ∧
    Nonempty (Group.Abelianization A4 ≃* Multiplicative (ZMod 3)) ∧
    P = Subgroup.zpowers x ∧ VA ⊓ P = ⊥ ∧ (VA : Set A4) * (P : Set A4) = Set.univ ∧
    VA.IsComplement' P ∧ ¬ P.Normal ∧
    x*a*x⁻¹ = c ∧ x*c*x⁻¹ = b ∧ x*b*x⁻¹ = a := by
  have cy := isCyclic_of_prime_card cardQ
  have comm := derived cy
  let e : (A4 ⧸ VA) ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq cardQ (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  have p3 : Nat.card P = 3 := by rw [p_eq, Nat.card_zpowers, order_c]
  have disj : Disjoint VA P := Subgroup.disjoint_of_coprime_natCard (by rw [card_VA,p3]; decide)
  have comp : VA.IsComplement' P :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [card_VA,p3,card_a4]) disj
  refine ⟨normalV,comm,cardQ,cy,⟨e⟩,⟨(QuotientGroup.quotientMulEquivOfEq comm).trans e⟩,
    p_eq,disj.eq_bot,Subgroup.IsComplement.mul_eq comp,comp,?_,by decide +kernel⟩
  intro n
  rcases (Subgroups.byLattice P).mp n with h|h|h
  · rw [h,Subgroup.card_bot] at p3; contradiction
  · rw [h,card_VA] at p3; contradiction
  · rw [h,Subgroup.card_top,card_a4] at p3; contradiction

end Arche.Lessons.Astra.ZooAlternatingGroupA42.Derived
