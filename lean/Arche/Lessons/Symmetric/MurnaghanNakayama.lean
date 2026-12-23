import Mathlib

namespace Arche.Lessons.Symmetric.MurnaghanNakayama
open MvPolynomial
variable {m : ℕ}

/-- grp.symmetric.murnaghan-nakayama.proof, step 1. Each summand
lowers one exponent, with a zero contribution on underflow. -/
theorem lower (g : MvPolynomial (Fin m) ℤ) (l : Fin m →₀ ℕ) (r : ℕ) :
    (g * ∑ i : Fin m, X i ^ r).coeff l =
      ∑ i : Fin m, if Finsupp.single i r ≤ l then
        g.coeff (l - Finsupp.single i r) else 0 := by
  classical
  rw [Finset.mul_sum, coeff_sum]
  simp only [X_pow_eq_monomial, coeff_mul_monomial', mul_one]

-- Alternation is a property of the coefficient array.
def Alt (c : List ℤ → ℤ) :=
  ∀ (u v : List ℤ) (a b : ℤ), c (u ++ a :: b :: v) = -c (u ++ b :: a :: v)

lemma move (c : List ℤ → ℤ) (h : Alt c) (u w v : List ℤ) (a : ℤ) :
    c (u ++ a :: (w ++ v)) = (-1) ^ w.length * c (u ++ w ++ a :: v) := by
  induction w generalizing u with
  | nil => simp
  | cons b w ih =>
    rw [List.cons_append, h]
    have step := ih (u ++ [b])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step ⊢
    rw [step, List.length_cons, pow_succ]
    ring

lemma collision (c : List ℤ → ℤ) (h : Alt c) (u w v : List ℤ) (a : ℤ) :
    c (u ++ a :: (w ++ a :: v)) = 0 := by
  rw [move c h]
  have e := h (u ++ w) v a a
  have z : c (u ++ w ++ a :: a :: v) = 0 := by omega
  rw [z, mul_zero]

/-- grp.symmetric.murnaghan-nakayama.proof, step 2. Decode a shifted
exponent and the lowered exponent after h adjacent exchanges. -/
theorem rows (next first r h d : ℤ) :
    (next + (d - 1)) - d = next - 1 ∧
    (first + d - r) - (d - h) = first - r + h := by
  constructor <;> ring

-- Rows are intervals (remaining length, original length].
/-- grp.symmetric.murnaghan-nakayama.proof, step 2. For two successive
affected rows, the overlap is a single column precisely for the
prescribed upper row length. -/
theorem overlap (a b u v : ℤ) (hab : b ≤ a) (huv : v ≤ u) :
    (∃! j : ℤ, (u < j ∧ j ≤ a) ∧ (v < j ∧ j ≤ b)) ↔ u = b - 1 := by
  constructor
  · rintro ⟨j,hj,only⟩
    have := only b (by omega)
    have := only (u+1) (by omega)
    omega
  · intro e
    exact ⟨b, by omega, fun j hj => by omega⟩

-- The intermediate rows telescope, including an empty middle block.
def removed : ℤ → List ℤ → ℤ → ℤ
  | a, [], z => a - z
  | a, b :: bs, z => a - (b - 1) + removed b bs z

lemma telescope (a z : ℤ) (w : List ℤ) :
    removed a w z = a - z + w.length := by
  induction w generalizing a with
  | nil => simp [removed]
  | cons b w ih =>
    rw [removed, ih, List.length_cons]
    push_cast
    ring

/-- grp.symmetric.murnaghan-nakayama.proof, step 2. The size condition
determines the bottom row in both directions. -/
theorem size (a z r : ℤ) (w : List ℤ) :
    removed a w z = r ↔ z = a - r + w.length := by
  rw [telescope]
  omega

end Arche.Lessons.Symmetric.MurnaghanNakayama
