import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.QuadraticAlgebra.Defs

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.cancel.few-divisors.nine-at-most`, the problem "A field
for nothing".

The elements `a + b i` with `a` and `b` on the clock with `n` hours are the pairs `⟨a, b⟩` of
`QuadraticAlgebra (ZMod n) (-1) 0`, where the second generator has the square `-1`.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

/-- All `a + b i` with `a` and `b` on the clock with `n` hours, and `i² = -1`. -/
abbrev Plane (n : ℕ) : Type := QuadraticAlgebra (ZMod n) (-1) 0

/-- The rule for products. -/
theorem mk_mul {n : ℕ} (a b c d : ZMod n) :
    (⟨a, b⟩ : Plane n) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩ := by
  ext
  · simp; ring
  · simp

/-- The size is `n²`. -/
theorem card_plane (n : ℕ) : Nat.card (Plane n) = n ^ 2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod, Nat.card_zmod, pow_two]

/-- With five hours `a + b i` is a zero divisor exactly if it is not `0` and `a² + b² = 0`. -/
theorem five_iff (z : Plane 5) :
    IsLeftZeroDivisor z ↔ z ≠ 0 ∧ z.re ^ 2 + z.im ^ 2 = 0 := by
  have inv : ∀ n : ZMod 5, n ≠ 0 → ∃ m, m * n = 1 := by decide
  obtain ⟨a, b⟩ := z
  constructor
  · rintro ⟨hz, ⟨c, d⟩, hw, h⟩
    refine ⟨hz, ?_⟩
    by_contra hn
    obtain ⟨m, hm⟩ := inv _ hn
    simp only at hm
    rw [mk_mul] at h
    have h1 : a * c - b * d = 0 := congrArg QuadraticAlgebra.re h
    have h2 : a * d + b * c = 0 := congrArg QuadraticAlgebra.im h
    apply hw
    ext
    · change c = 0
      linear_combination (-c) * hm + m * a * h1 + m * b * h2
    · change d = 0
      linear_combination (-d) * hm - m * b * h1 + m * a * h2
  · rintro ⟨hz, hn⟩
    simp only at hn
    refine ⟨hz, ⟨a, -b⟩, fun h => hz ?_, ?_⟩
    · have h1 : a = 0 := congrArg QuadraticAlgebra.re h
      have h2 : -b = 0 := congrArg QuadraticAlgebra.im h
      rw [h1, neg_eq_zero.mp h2]
      rfl
    · rw [mk_mul]
      ext
      · change a * a - b * -b = 0
        linear_combination hn
      · change a * -b + b * a = 0
        ring

/-- The claim `m8`. -/
theorem certificate :
    -- the product is the one of the text, and `i² = -1`
    (∀ (n : ℕ) (a b c d : ZMod n),
      (⟨a, b⟩ : Plane n) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩) ∧
    (∀ n : ℕ, (⟨0, 1⟩ : Plane n) * ⟨0, 1⟩ = -1) ∧
    -- three hours: nine elements, and a field
    (Nat.card (Plane 3) = 9 ∧ IsField (Plane 3)) ∧
    -- five hours: `25` elements and exactly eight zero divisors
    (Nat.card (Plane 5) = 25 ∧ {z : Plane 5 | IsLeftZeroDivisor z}.ncard = 8 ∧
      {z : Plane 5 | IsRightZeroDivisor z} = {z : Plane 5 | IsLeftZeroDivisor z}) ∧
    -- they are the `a + b i` other than `0` with `a² + b² = 0`, that is, with `a = 2 b` or `a = -2 b`
    (∀ z : Plane 5, IsLeftZeroDivisor z ↔ z ≠ 0 ∧ z.re ^ 2 + z.im ^ 2 = 0) ∧
    (∀ z : Plane 5, IsLeftZeroDivisor z ↔ z ≠ 0 ∧ (z.re = 2 * z.im ∨ z.re = -2 * z.im)) := by
  have lines : ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 0 ↔ (a = 2 * b ∨ a = -2 * b) := by decide
  refine ⟨fun n => mk_mul, fun n => ?_, ⟨card_plane 3, ?_, mul_comm, ?_⟩,
    ⟨card_plane 5, ?_, ?_⟩, five_iff, fun z => ?_⟩
  · rw [mk_mul]
    ext
    · change (0 : ZMod n) * 0 - 1 * 1 = -1
      ring
    · change (0 : ZMod n) * 1 + 1 * 0 = -0
      ring
  · exact ⟨0, 1, fun h => absurd (congrArg QuadraticAlgebra.re h) (by decide)⟩
  · have key : ∀ a b : ZMod 3, ¬ (a = 0 ∧ b = 0) →
        ∃ c d : ZMod 3, a * c - b * d = 1 ∧ a * d + b * c = 0 := by decide
    rintro ⟨a, b⟩ hz
    obtain ⟨c, d, h1, h2⟩ := key a b fun ⟨h1, h2⟩ => hz (by rw [h1, h2]; rfl)
    exact ⟨⟨c, d⟩, by rw [mk_mul, h1, h2]; rfl⟩
  · have e : {z : Plane 5 | IsLeftZeroDivisor z} = (QuadraticAlgebra.equivProd _ _).symm ''
        ((Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p ≠ 0 ∧ p.1 ^ 2 + p.2 ^ 2 = 0 :
          Finset (ZMod 5 × ZMod 5)) : Set (ZMod 5 × ZMod 5)) := by
      ext z
      rw [Equiv.image_eq_preimage_symm]
      change IsLeftZeroDivisor z ↔ _
      rw [five_iff]
      simp [QuadraticAlgebra.ext_iff, QuadraticAlgebra.equivProd]
    rw [e, Set.ncard_image_of_injective _ (Equiv.injective _), Set.ncard_coe_finset]
    decide
  · ext z
    simp only [Set.mem_ofPred_eq, IsLeftZeroDivisor, IsRightZeroDivisor, mul_comm z]
  · rw [five_iff, lines]

end Arche.Developments.NineAtMost.Claim8
