import Arche.Lessons.SmallSimple.OneSixtyEight
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

namespace Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Examples

open Arche.Lessons.SmallSimple.OneSixtyEight
open Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)
abbrev A := alternatingGroup (Fin 5)
abbrev L := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)
abbrev C (p : ℕ) := Multiplicative (ZMod p)

universe u

def Claim : Prop :=
  (Nat.card A = 60 ∧ IsSimpleGroup A ∧ ∃ x y : A, x * y ≠ y * x) ∧
  (Nat.card L = 168 ∧ IsSimpleGroup L ∧ ∃ x y : L, x * y ≠ y * x) ∧
  (Nat.card S = 336 ∧ (∀ x : S, x ∈ Subgroup.center S ↔ x = 1 ∨ x = -1) ∧
    Nat.card (Subgroup.center S) = 2) ∧
  ((Finset.range 200).filter Nat.Prime).card = 46 ∧
  (∀ p : ℕ, p ≤ 199 → p.Prime → Nat.card (C p) = p ∧ IsSimpleGroup (C p)) ∧
  (∀ (G : Type u) [Group G] [IsSimpleGroup G],
    (Nat.card G = 60 → Nonempty (G ≃* A)) ∧
    (Nat.card G = 168 → Nonempty (G ≃* L)) ∧
    (Nat.card G ≤ 200 → (∀ x y : G, x * y = y * x) →
      ∃ p : ℕ, p ≤ 199 ∧ p.Prime ∧ Nonempty (G ≃* C p)))

private lemma prime {G : Type*} [Group G] [IsSimpleGroup G]
    (comm : ∀ x y : G, x * y = y * x) : (Nat.card G).Prime := by
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  exact IsSimpleGroup.prime_card

/-- Both identifications can be used without assumptions, since the order-168
identification is available in the separate small-simple lesson. -/
theorem examples : Claim.{u} := by
  have a : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have sa : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have s : Nat.card S = 336 := by
    rw [Matrix.card_SL_field]
    simp [Fin.prod_univ_two]
  have z (x : S) : x ∈ Subgroup.center S ↔ x = 1 ∨ x = -1 := by
    rw [← ker_eq_center,mem_ker_iff]
  have two : Nat.card (Subgroup.center S) = 2 := by
    rw [Nat.subtype_card ({1, -1} : Finset S) (fun x => by rw [z]; simp),
      Finset.card_pair (by decide : (1 : S) ≠ -1)]
  have l : Nat.card L = 168 := by
    have eq : Nat.card S = Nat.card L * Nat.card (Subgroup.center S) :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)
    rw [s,two] at eq
    omega
  have sl : IsSimpleGroup L :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; norm_num)
  refine ⟨⟨a,sa,nonabelian a⟩,⟨l,sl,?_⟩,⟨s,z,two⟩,?_,?_,?_⟩
  · by_contra! comm
    have := prime comm
    rw [l] at this
    exact (by norm_num : ¬ Nat.Prime 168) this
  · decide +kernel
  · intro p _ hp
    have : Fact p.Prime := ⟨hp⟩
    have card : Nat.card (C p) = p := Nat.card_zmod p
    exact ⟨card,isSimpleGroup_of_prime_card (hp := ⟨hp⟩) card⟩
  · intro G _ _
    refine ⟨indexFiveSubgroup G,fun h => (one_sixty_eight G h).1,?_⟩
    intro bound comm
    have hp := prime comm
    have small : Nat.card G ≠ 200 := by
      intro e
      rw [e] at hp
      exact (by norm_num : ¬ Nat.Prime 200) hp
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    exact ⟨Nat.card G,by omega,hp,⟨(zmodCyclicMulEquiv
      (isCyclic_of_prime_card (α := G) (p := Nat.card G) rfl)).symm⟩⟩

end Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Examples
