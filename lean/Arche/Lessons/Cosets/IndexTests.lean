import Arche.Lessons.Cosets.Poincare
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.IndexTests
open scoped Pointwise
open Cardinal Poincare

abbrev EvenZ := AddSubgroup.zmultiples (2 : ℤ)
def includeEven : (EvenZ ⧸ (⊥ : AddSubgroup EvenZ)) → (ℤ ⧸ (⊥ : AddSubgroup ℤ)) :=
  fun c => QuotientAddGroup.mk ((QuotientAddGroup.quotientBot (G := EvenZ) c).val)

theorem evenWitness :
    Cardinal.mk (EvenZ ⧸ (⊥ : AddSubgroup EvenZ)) = ℵ₀ ∧
    Cardinal.mk (ℤ ⧸ (⊥ : AddSubgroup ℤ)) = ℵ₀ ∧
    (∀ n : ℤ, QuotientAddGroup.mk (2*n+1) ∉ Set.range includeEven) ∧
    ¬ Function.Surjective includeEven ∧
    (EvenZ : Set ℤ) + (↑(⊥ : AddSubgroup ℤ) : Set ℤ) = EvenZ ∧ (EvenZ : Set ℤ) ≠ Set.univ := by
  have odd (n : ℤ) : 2*n+1 ∉ EvenZ := by
    intro hm
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    rw [zsmul_eq_mul] at hz
    omega
  have miss (n : ℤ) : QuotientAddGroup.mk (2*n+1) ∉ Set.range includeEven := by
    rintro ⟨c,hc⟩
    have eq := congrArg (QuotientAddGroup.quotientBot (G := ℤ)) hc
    change (QuotientAddGroup.quotientBot (G := EvenZ) c).val = 2*n+1 at eq
    exact odd n (eq ▸ (QuotientAddGroup.quotientBot (G := EvenZ) c).property)
  refine ⟨?_, ?_, miss, fun hs => miss 0 (hs _), ?_, fun h => odd 0 (by change _ ∈ (EvenZ : Set ℤ); rw [h]; trivial)⟩
  · rw [Cardinal.mk_congr (QuotientAddGroup.quotientBot (G := EvenZ)).toEquiv,
      Cardinal.mk_congr (AddSubgroup.zmultiplesEquivInt (by decide : (2:ℤ) ≠ 0)).toEquiv, mk_int]
  · exact (Cardinal.mk_congr (QuotientAddGroup.quotientBot (G := ℤ)).toEquiv).trans mk_int
  · ext n
    simp

variable {G : Type*} [Group G]
theorem pairTest (H K : Subgroup G) :
    (∀ a b : G, ((a : G ⧸ H), (b : G ⧸ K)) ∈ Set.range (cosetPairEmbedding H K) ↔
      a⁻¹*b ∈ (H : Set G) * (K : Set G)) ∧
    (Function.Surjective (cosetPairEmbedding H K) ↔ (H : Set G) * (K : Set G) = Set.univ) := by
  have test (a b : G) := (cosetPairInImageIffMeet H K a b).trans (cosetsMeetIffDifferenceInProduct H K a b)
  refine ⟨test, ?_, ?_⟩
  · intro onto
    apply Set.eq_univ_of_forall
    intro b
    simpa using (test 1 b).mp (onto _)
  · rintro eq ⟨a,b⟩
    refine Quotient.inductionOn₂ a b ?_
    intro u v
    exact (test u v).mpr (by rw [eq]; trivial)

theorem ratio [Finite G] (H K : Subgroup G) :
    (H.index : ℚ) * K.index / (H ⊓ K).index =
      (Nat.card G : ℚ) / ((H : Set G) * (K : Set G)).ncard := by
  let I := H ⊓ K
  let n := ((H : Set G) * (K : Set G)).ncard
  have p := (SubgroupProducts.productCountByMultiplicationFibres H K).1
  have pos : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul (p ▸
    (mul_ne_zero (Nat.card_pos (α := H)).ne' (Nat.card_pos (α := K)).ne')))
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr I.index_ne_zero_of_finite)
    (Nat.cast_ne_zero.mpr pos.ne')).mpr
  suffices H.index * K.index * n = Nat.card G * I.index by exact_mod_cast this
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := I))
  calc
    _ = H.index * K.index * (Nat.card H * Nat.card K) := by rw [mul_assoc, p]
    _ = H.index * Nat.card H * (K.index * Nat.card K) := by ring
    _ = _ := by rw [H.index_mul_card, K.index_mul_card, mul_assoc (Nat.card G) I.index, I.index_mul_card]

end Arche.Lessons.Cosets.IndexTests
