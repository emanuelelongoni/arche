import Arche.Developments.NoNumberToDivide.Claim3

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the section
"The product comes back".

`R` is the ring of all `a + b s` with `s ^ 2 = -5`; `P'` and `Q'` are the mirror images of `P` and `Q`.
The number of elements of `R/I` is `Nat.card (R ⧸ I)`.
-/

open Ideal Claim1

/-- `P = (3, 1 + 2 s)`. -/
def P : Ideal R := span {3, 1 + 2 * s}
/-- `P' = (3, 1 - 2 s)`. -/
def P' : Ideal R := span {3, 1 - 2 * s}
/-- `Q = (7, 1 + 2 s)`. -/
def Q : Ideal R := span {7, 1 + 2 * s}
/-- `Q' = (7, 1 - 2 s)`. -/
def Q' : Ideal R := span {7, 1 - 2 * s}

/-- A product of two ideals with two generators each is `(g)`, if `g` divides the four products of
generators and is a combination of them. -/
theorem product {a b c d g : R} (h1 : g ∣ a * c) (h2 : g ∣ a * d) (h3 : g ∣ b * c) (h4 : g ∣ b * d)
    (x y z w : R) (h : x * (a * c) + y * (a * d) + z * (b * c) + w * (b * d) = g) :
    span {a, b} * span {c, d} = span {g} := by
  apply le_antisymm
  · rw [span_pair_mul_span_pair, span_le]
    rintro u (rfl | rfl | rfl | rfl) <;> exact mem_span_singleton.mpr (by assumption)
  · rw [span_singleton_le_iff_mem, ← h]
    have m {i j : R} (hi : i ∈ ({a, b} : Set R)) (hj : j ∈ ({c, d} : Set R)) :
        i * j ∈ span {a, b} * span {c, d} := mul_mem_mul (subset_span hi) (subset_span hj)
    exact add_mem (add_mem (add_mem (mul_mem_left _ _ (m (by simp) (by simp)))
      (mul_mem_left _ _ (m (by simp) (by simp)))) (mul_mem_left _ _ (m (by simp) (by simp))))
      (mul_mem_left _ _ (m (by simp) (by simp)))

theorem Q_eq : Q = span {((7 : ℕ) : R), s - ((3 : ℤ) : R)} := by
  apply le_antisymm <;> rw [Q, span_le] <;> rintro x (rfl | rfl)
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨1, 2, by decide⟩
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨-1 - s, 4, by decide⟩

/-- The claim `m2`. -/
theorem certificate :
    -- an ideal times its mirror image
    P * P' = span {3} ∧ Q * Q' = span {7} ∧
    -- the four other pairs
    P * Q = span {1 + 2 * s} ∧ P' * Q' = span {1 - 2 * s} ∧
    P' * Q = span {4 + s} ∧ P * Q' = span {4 - s} ∧
    -- all four
    P * P' * Q * Q' = span {21} ∧
    -- the numbers of elements of `R/P` and `R/Q`
    Nat.card (R ⧸ P) = 3 ∧ Nat.card (R ⧸ Q) = 7 := by
  have h1 : P * P' = span {3} := product ⟨3, by decide⟩ ⟨1 - 2 * s, by decide⟩
    ⟨1 + 2 * s, by decide⟩ ⟨7, by decide⟩ (-2) 0 0 1 (by decide)
  have h2 : Q * Q' = span {7} := product ⟨7, by decide⟩ ⟨1 - 2 * s, by decide⟩
    ⟨1 + 2 * s, by decide⟩ ⟨3, by decide⟩ 1 0 0 (-2) (by decide)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact product ⟨1 - 2 * s, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨1 + 2 * s, by decide⟩
      0 (-2) 1 0 (by decide)
  · exact product ⟨1 + 2 * s, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨1 - 2 * s, by decide⟩
      0 (-2) 1 0 (by decide)
  · exact product ⟨4 - s, by decide⟩ ⟨2 + s, by decide⟩ ⟨-2 - 3 * s, by decide⟩ ⟨4 - s, by decide⟩
      s (-1) 1 0 (by decide)
  · exact product ⟨4 + s, by decide⟩ ⟨2 - s, by decide⟩ ⟨-2 + 3 * s, by decide⟩ ⟨4 + s, by decide⟩
      (-s) (-1) 1 0 (by decide)
  · rw [mul_assoc, h1, h2, span_singleton_mul_span_singleton]
    exact congrArg (fun x : R => span {x}) (by decide)
  · have := Claim3.card_ideal 3 1 (by decide)
    rw [P, Claim3.P_eq]
    simpa using this
  · rw [Q_eq]
    exact Claim3.card_ideal 7 3 (by decide)

end Arche.Developments.NoNumberToDivide.Claim2
