import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check06

open Equiv.Perm
variable {G : Type*} [Group G]

abbrev E (G : Type*) [Group G] := {x : G // orderOf x = 3}
abbrev R (G : Type*) [Group G] := {x : G // x ^ 3 = 1}

-- A product-one triple is represented by its first two entries.
def shift (z : G × G) : G × G := (z.2, (z.1 * z.2)⁻¹)

lemma triples : Nat.card (Function.fixedPoints (shift (G := G))) = Nat.card (R G) := by
  let f : R G → Function.fixedPoints (shift (G := G)) := fun x =>
    ⟨(x.val, x.val), by
      change (x.val, (x.val * x.val)⁻¹) = (x.val, x.val)
      rw [← sq, inv_eq_of_mul_eq_one_right (show x.val ^ 2 * x.val = 1 by
        rw [← pow_succ]; exact x.property)]⟩
  refine (Nat.card_congr (Equiv.ofBijective f ?_)).symm
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : Function.fixedPoints (shift (G := G)) => z.val.1) h)
  · rintro ⟨⟨x,y⟩, h⟩
    change (y, (x * y)⁻¹) = (x, y) at h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [pow_succ, sq, ← inv_eq_iff_mul_eq_one]
    exact e

lemma divThree [Fintype G] (h : 3 ∣ Fintype.card G) : 3 ∣ Nat.card (R G) := by
  classical
  have cycle : (shift (G := G))^[3 ^ 1] = id := by
    funext z
    change shift (shift (shift z)) = z
    simp [shift, mul_assoc]
  have hc := card_fixedPoints_modEq (p := 3) (n := 1) cycle
  rw [← triples, Nat.card_eq_fintype_card]
  exact Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (by
    rw [Fintype.card_prod]; exact (dvd_mul_of_dvd_left h _).modEq_zero_nat))

def flip (x : E G) : E G := ⟨x.val⁻¹, (orderOf_inv _).trans x.property⟩

lemma evenCount [Fintype G] : 2 ∣ Nat.card (E G) := by
  classical
  have cycle : (flip (G := G))^[2 ^ 1] = id := by
    funext x
    exact Subtype.ext (inv_inv x.val)
  have hc := card_fixedPoints_modEq (p := 2) (n := 1) cycle
  have empty : IsEmpty (Function.fixedPoints (flip (G := G))) := by
    constructor
    rintro ⟨x,h⟩
    have e : x.val⁻¹ = x.val := congrArg Subtype.val (show flip x = x from h)
    have d := orderOf_dvd_of_pow_eq_one (show x.val ^ 2 = 1 by rw [sq]; exact inv_eq_iff_mul_eq_one.mp e )
    rw [x.property] at d
    exact absurd d (by decide)
  have zero : Fintype.card (Function.fixedPoints (flip (G := G))) = 0 := Fintype.card_eq_zero
  rw [zero] at hc
  exact Nat.modEq_zero_iff_dvd.mp (by rw [Nat.card_eq_fintype_card]; exact hc)

lemma removeOne [Fintype G] : Nat.card (R G) = Nat.card (E G) + 1 := by
  classical
  have eq : (Finset.univ.filter fun x : G => x ^ 3 = 1) =
      insert 1 (Finset.univ.filter fun x : G => orderOf x = 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases e : x = 1
      · exact Or.inl e
      · exact Or.inr (orderOf_eq_prime h e)
    · rintro (rfl|h)
      · exact one_pow _
      · rw [← h]; exact pow_orderOf_eq_one _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, eq, Finset.card_insert_of_notMem (by simp)]

abbrev A := ↥(alternatingGroup (Fin 4))
abbrev B := Multiplicative (Fin 3)

set_option maxHeartbeats 1500000 in
theorem certificate (G : Type*) [Group G] [Fintype G] (h : 3 ∣ Fintype.card G) :
    (Nat.card (E G) % 3 = 2 ∧ 2 ∣ Nat.card (E G) ∧ Nat.card (E G) ≠ 5 ∧
      Nat.card (E G) ≠ 6 ∧ Nat.card (E G) ≠ 11) ∧
    (Fintype.card B = 3 ∧ Nat.card (E B) = 2) ∧
    (Fintype.card A = 12 ∧ Nat.card (E A) = 8) := by
  have countB : Nat.card (R B) = 3 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have countA : Nat.card (R A) = 9 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [removeOne] at countA countB
  have d := divThree h
  rw [removeOne] at d
  have e := evenCount (G := G)
  exact ⟨by omega, ⟨by decide, by omega⟩, ⟨by decide +kernel, by omega⟩⟩

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check06
