import Arche.Developments.ThreeCorners.Claim2

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim4
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products

/-!
Certificate for the claim `m4` of `dev.alg.structures.two-factors.three-corners`, the divisors of
twelve in the section "What stands at a given place?". `divAlg` is the set `Div` of the divisors of 12
with the greatest common divisor and the least common multiple as keys. For a divisor `d` the number
itself is written `d.1.1`.
-/

/-- "The same power of 2": the same exponent of 2. -/
def sameTwo : Cong divAlg := ker exp2Hom
/-- "The same power of 3": the same exponent of 3. -/
def sameThree : Cong divAlg := ker exp3Hom

theorem powers : ∀ (d : Div) (i : Fin 3) (j : Fin 2),
    d.1.1 = 2 ^ i.1 * 3 ^ j.1 → exp2 d = i ∧ exp3 d = j := by decide

theorem meets : ∀ (i : Fin 3) (j : Fin 2), ∃ d : Div, exp2 d = i ∧ exp3 d = j := by decide

theorem bijective : Function.Bijective (classes sameTwo sameThree) := by
  refine ⟨(classes_injective _ _).2 fun a b => ⟨?_, ?_⟩, (classes_surjective _ _).2 fun a c => ?_⟩
  · rintro ⟨h, k⟩
    exact (by decide : ∀ a b : Div, exp2 a = exp2 b → exp3 a = exp3 b → a = b) a b h k
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨d, h, k⟩ := meets (exp2 a) (exp3 c)
    exact ⟨d, h.symm, k⟩

/-- The classes of the kernel of a map onto `n` values are `n` in number. -/
theorem card_classes {σ : Signature} {A : Alg σ} {B : Alg σ} (f : Hom A B)
    (hf : Function.Surjective f) : Nat.card (ker f).quotient = Nat.card B := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun _ _ h => h) ⟨?_, fun b => ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound h
  · obtain ⟨a, rfl⟩ := hf b
    exact ⟨Quotient.mk _ a, rfl⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the divisors of 12 are 1, 2, 3, 4, 6, 12, and they are the numbers `2^i 3^j` with
    -- `i = 0, 1, 2` and `j = 0, 1`
    (∀ n : ℕ, n ∣ 12 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12) ∧
    (∀ n : ℕ, n ∣ 12 ↔ ∃ i < 3, ∃ j < 2, n = 2 ^ i * 3 ^ j) ∧
    -- the keys of `divAlg` are the greatest common divisor and the least common multiple
    ((∀ n : ℕ, n ∣ 12 ↔ ∃ d : Div, d.1.1 = n) ∧
      (∀ a b : Div, (Div.meet a b).1.1 = Nat.gcd a.1.1 b.1.1 ∧
        (Div.join a b).1.1 = Nat.lcm a.1.1 b.1.1) ∧
      (∀ x : Fin 2 → Div, divAlg.op .meet x = Div.meet (x 0) (x 1) ∧
        divAlg.op .join x = Div.join (x 0) (x 1))) ∧
    -- "the same power of 2" and "the same power of 3" are congruences for these keys
    ∃ α β : Cong divAlg,
      (∀ (d e : Div) (i i' : Fin 3) (j j' : Fin 2), d.1.1 = 2 ^ i.1 * 3 ^ j.1 →
        e.1.1 = 2 ^ i'.1 * 3 ^ j'.1 → (α.rel d e ↔ i = i') ∧ (β.rel d e ↔ j = j')) ∧
      -- the table has three rows and two columns
      Nat.card α.quotient = 3 ∧ Nat.card β.quotient = 2 ∧
      -- each class of the first and each class of the second have exactly one divisor in common
      ∀ (p : α.quotient) (q : β.quotient), ∃! d, α.proj d = p ∧ β.proj d = q := by
  have six (n : ℕ) : n ∣ 12 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12 := by
    constructor
    · intro h
      have : n ≤ 12 := Nat.le_of_dvd (by decide) h
      interval_cases n <;> revert h <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  refine ⟨six, fun n => (six n).trans ⟨?_, ?_⟩, ⟨fun n => ⟨fun h => ?_, ?_⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩, sameTwo, sameThree, fun d e i i' j j' hd he => ?_, ?_, ?_,
    (Claim2.places_iff _ _).1 bijective⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨i, hi, j, hj, rfl⟩
    interval_cases i <;> interval_cases j <;> decide
  · exact ⟨⟨⟨n, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩, h⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    exact d.2
  · obtain ⟨rfl, rfl⟩ := powers d i j hd
    obtain ⟨rfl, rfl⟩ := powers e i' j' he
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact (card_classes exp2Hom fun i => (meets i 0).imp fun _ h => h.1).trans (Nat.card_fin 3)
  · exact (card_classes exp3Hom fun j => (meets 0 j).imp fun _ h => h.2).trans (Nat.card_fin 2)

end Arche.Developments.ThreeCorners.Claim4
