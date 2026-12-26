import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.quadratic.ternary.down-and-up`, stated in the problem
"From one solution to infinitely many".
-/

/-- The claim `m6`: the set of all pairs `(x, z)` of rational numbers with `z ^ 2 = a x ^ 2 + b` is
infinite as soon as it has an element. The proof is the one of the reading. -/
theorem certificate (a b : ℤ) (_ha : a ≠ 0) (hb : b ≠ 0) (sq : ¬ IsSquare a)
    (h : ∃ x z : ℚ, z ^ 2 = a * x ^ 2 + b) :
    {s : ℚ × ℚ | s.2 ^ 2 = a * s.1 ^ 2 + b}.Infinite := by
  obtain ⟨x, z, e⟩ := h
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have sq' : ¬ IsSquare (a : ℚ) := fun k => sq (Rat.isSquare_intCast_iff.mp k)
  have den (n : ℚ) : 1 - a * n ^ 2 ≠ 0 := by
    intro k
    have hn : n ≠ 0 := by rintro rfl; norm_num at k
    exact sq' ⟨1 / n, by field_simp; linear_combination -k⟩
  -- the pairs `(s, r)` with `s ^ 2 - a r ^ 2 = 1`
  let s (n : ℚ) : ℚ := (1 + a * n ^ 2) / (1 - a * n ^ 2)
  let r (n : ℚ) : ℚ := 2 * n / (1 - a * n ^ 2)
  have one (n : ℚ) : s n ^ 2 - a * r n ^ 2 = 1 := by
    have := den n
    simp only [s, r]; field_simp; ring
  have plus (n : ℚ) : 1 + s n = 2 / (1 - a * n ^ 2) := by
    rw [eq_div_iff (den n), add_mul, div_mul_cancel₀ _ (den n)]; ring
  have back (n : ℚ) : r n = n * (1 + s n) := by
    rw [plus]; simp only [r]; ring
  have ne (n : ℚ) : 1 + s n ≠ 0 := by
    rw [plus]; exact div_ne_zero two_ne_zero (den n)
  -- the new solutions
  let f (n : ℚ) : ℚ × ℚ := (z * r n + x * s n, z * s n + a * x * r n)
  have inj : Function.Injective f := by
    intro m n k
    obtain ⟨k1, k2⟩ := Prod.mk.inj k
    have es : (b : ℚ) * s m = b * s n := by
      linear_combination z * k2 - a * x * k1 - (s m - s n) * e
    have er : (b : ℚ) * r m = b * r n := by
      linear_combination z * k1 - x * k2 - (r m - r n) * e
    have hs : s m = s n := mul_left_cancel₀ hb' es
    have hr : r m = r n := mul_left_cancel₀ hb' er
    rw [back, back n, hs] at hr
    exact mul_right_cancel₀ (ne n) hr
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨n, rfl⟩
  change (z * s n + a * x * r n) ^ 2 = a * (z * r n + x * s n) ^ 2 + b
  linear_combination (s n ^ 2 - a * r n ^ 2) * e + b * one n

end Arche.Developments.DownAndUp.Claim6
