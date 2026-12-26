import Mathlib

namespace Arche.Lessons.Astra.PermutationsGrpPermutations1.Tuples

open MulAction

theorem certificate (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (k : ℕ) (_hk : 1 ≤ k) (h : k ≤ Nat.card X) [IsMultiplyPretransitive G X k] :
    (Nat.card X).descFactorial k ∣ Nat.card G ∧
    (Nat.card G = (Nat.card X).descFactorial k ↔
      ∀ x y : Fin k ↪ X, ∃! g : G, g • x = y) := by
  classical
  have count : Nat.card (Fin k ↪ X) = (Nat.card X).descFactorial k := by
    let := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Nat.card_eq_fintype_card]
  have pos := Nat.descFactorial_pos.mpr h
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp (count.symm ▸ pos : 0 < Nat.card (Fin k ↪ X))).1
  have size (x : Fin k ↪ X) :
      (Nat.card X).descFactorial k * Nat.card (stabilizer G x) = Nat.card G := by
    simpa only [index_stabilizer_of_transitive,count] using (stabilizer G x).index_mul_card
  refine ⟨⟨_,(size z).symm⟩,?_,?_⟩
  · intro eq x y
    have one : Nat.card (stabilizer G x) = 1 :=
      Nat.eq_of_mul_eq_mul_left pos (by rw [size,eq,mul_one])
    have := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    refine ⟨g,hg,fun u hu => ?_⟩
    have mem : g⁻¹*u ∈ stabilizer G x := by
      rw [mem_stabilizer_iff,mul_smul,hu,←hg,inv_smul_smul]
    exact (inv_mul_eq_one.mp (congrArg Subtype.val
      (Subsingleton.elim (⟨_,mem⟩ : stabilizer G x) 1))).symm
  · intro sharp
    have sub : Subsingleton (stabilizer G z) := by
      constructor
      intro a b
      exact Subtype.ext ((sharp z z).unique a.property b.property)
    rw [← size z,Nat.card_eq_one_iff_unique.mpr ⟨sub,⟨1⟩⟩,mul_one]

end Arche.Lessons.Astra.PermutationsGrpPermutations1.Tuples
