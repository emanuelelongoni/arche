import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# The two symmetries on the set of windmills

The set of triples and the two maps `f` and `g` of
ring.gauss.fermat.proof-by-windmills, for an arbitrary integer `n` in place of the prime.
The atom nt.second-proofs.false-one-modulo-four.witness uses the same maps for `n = 21`.
-/

namespace Arche.Lessons.ClassicalNumbers.Shared

/-- The triples `(x, y, z)` of positive integers with `x² + 4yz = n`. -/
def windmills (n : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {s | 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.1 ^ 2 + 4 * s.2.1 * s.2.2 = n}

/-- The exchange of `y` and `z`. -/
def f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (x, y, z) => (x, z, y)

/-- The map `g` with its three cases. The cases `x = y - z` and `x = 2y`, which do not occur
among the windmills of an odd number that is not a square, are left fixed. -/
def g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (x, y, z) =>
  if x < y - z then (x + 2 * z, z, y - x - z)
  else if y - z < x ∧ x < 2 * y then (2 * y - x, y, x - y + z)
  else if 2 * y < x then (x - 2 * y, x - y + z, y)
  else (x, y, z)

theorem g_first {x y z : ℤ} (h : x < y - z) : g (x, y, z) = (x + 2 * z, z, y - x - z) := by
  simp [g, h]

theorem g_second {x y z : ℤ} (h₁ : y - z < x) (h₂ : x < 2 * y) :
    g (x, y, z) = (2 * y - x, y, x - y + z) := by
  simp [g, h₁, h₂, h₁.not_gt]

theorem g_third {x y z : ℤ} (hy : 0 < y) (hz : 0 < z) (h : 2 * y < x) :
    g (x, y, z) = (x - 2 * y, x - y + z, y) := by
  have h₁ : ¬ x < y - z := by omega
  simp [g, h, h₁, h.not_gt]

/-- If `n` is odd and not a square, every windmill belongs to one of the three cases. -/
theorem cases_of_mem {n x y z : ℤ} (hodd : Odd n) (hsq : ¬ IsSquare n)
    (h : (x, y, z) ∈ windmills n) :
    x < y - z ∨ (y - z < x ∧ x < 2 * y) ∨ 2 * y < x := by
  obtain ⟨-, -, -, h⟩ := h
  dsimp only at h
  have h₁ : x ≠ y - z := by
    rintro rfl
    exact hsq ⟨y + z, by rw [← h]; ring⟩
  have h₂ : x ≠ 2 * y := by
    rintro rfl
    rw [← Int.not_even_iff_odd] at hodd
    exact hodd ⟨2 * (y ^ 2 + y * z), by rw [← h]; ring⟩
  omega

end Arche.Lessons.ClassicalNumbers.Shared
