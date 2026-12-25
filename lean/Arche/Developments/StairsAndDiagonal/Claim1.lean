import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset

namespace Arche.Developments.StairsAndDiagonal.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.exchange.derivative.stairs-and-diagonal`: the stairs of
the opening. The plane is `EuclideanSpace ℝ (Fin 2)`, with the usual distance.
-/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The corners of the stairs with `n` steps: before the step `k + 1` the way is at
`(k/n, k/n) = corner n (2k)`, and in the middle of it at `((k+1)/n, k/n) = corner n (2k+1)`. -/
noncomputable def corner (n j : ℕ) : Plane := !₂[(((j + 1) / 2 : ℕ) : ℝ) / n, ((j / 2 : ℕ) : ℝ) / n]

theorem corner_even (n k : ℕ) : corner n (2 * k) = !₂[(k : ℝ) / n, (k : ℝ) / n] := by
  rw [corner, show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]

theorem corner_odd (n k : ℕ) : corner n (2 * k + 1) = !₂[((k : ℝ) + 1) / n, (k : ℝ) / n] := by
  rw [corner, show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
  push_cast
  rfl

theorem dist_points (a b c d : ℝ) : dist (!₂[a, b] : Plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The claim `m1`. The way consists of the segments between consecutive corners. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    -- the way goes from `(0,0)` to `(1,1)`
    corner n 0 = !₂[0, 0] ∧ corner n (2 * n) = !₂[1, 1] ∧
    -- each step goes `1/n` to the right and then `1/n` upwards
    (∀ k, corner n (2 * k + 1) = corner n (2 * k) + !₂[1 / (n : ℝ), 0]) ∧
    (∀ k, corner n (2 * k + 2) = corner n (2 * k + 1) + !₂[0, 1 / (n : ℝ)]) ∧
    -- the length of the way is 2
    ∑ j ∈ range (2 * n), dist (corner n j) (corner n (j + 1)) = 2 ∧
    -- each point of the way is at most `1/n` away from some point of the diagonal
    (∀ j < 2 * n, ∀ p ∈ segment ℝ (corner n j) (corner n (j + 1)),
      ∃ q ∈ segment ℝ (!₂[0, 0] : Plane) !₂[1, 1], dist p q ≤ 1 / n) ∧
    -- the length of the diagonal is `√2`
    dist (!₂[0, 0] : Plane) !₂[1, 1] = √2 := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have right (k : ℕ) : corner n (2 * k + 1) = corner n (2 * k) + !₂[1 / (n : ℝ), 0] := by
    rw [corner_even, corner_odd]
    ext i; fin_cases i <;> simp [add_div]
  have up (k : ℕ) : corner n (2 * k + 2) = corner n (2 * k + 1) + !₂[0, 1 / (n : ℝ)] := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, corner_even, corner_odd]
    ext i; fin_cases i <;> simp [add_div]
  have step (j : ℕ) : dist (corner n j) (corner n (j + 1)) = 1 / n := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [right, dist_self_add_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    · rw [up, dist_self_add_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
  -- the point `(b, b)` of the diagonal
  have diag {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
      (!₂[b, b] : Plane) ∈ segment ℝ (!₂[0, 0] : Plane) !₂[1, 1] := by
    refine ⟨1 - b, b, by linarith, h0, by ring, ?_⟩
    ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, right, up, ?_, ?_, ?_⟩
  · simpa using corner_even n 0
  · rw [corner_even, div_self pos.ne']
  · rw [sum_congr rfl fun j _ => step j, sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp
  · rintro j hj p ⟨s, t, hs, ht, hst, rfl⟩
    -- the point `(b, b)` of the diagonal at the same height serves
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hk : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      refine ⟨!₂[(k : ℝ) / n, (k : ℝ) / n], diag (by positivity) ((div_le_one pos).2 hk), ?_⟩
      have e : s • corner n (2 * k) + t • corner n (2 * k + 1)
          = !₂[(k : ℝ) / n + t / n, (k : ℝ) / n] := by
        rw [corner_even, corner_odd, show s = 1 - t by linarith]
        ext i; fin_cases i <;> simp <;> ring
      rw [e, dist_points]
      simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [Real.sqrt_sq (by positivity)]
      gcongr
      linarith
    · have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
      have e : s • corner n (2 * k + 1) + t • corner n (2 * k + 1 + 1)
          = !₂[((k : ℝ) + t) / n + s / n, ((k : ℝ) + t) / n] := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, corner_even, corner_odd,
          show s = 1 - t by linarith]
        ext i; fin_cases i <;> simp <;> ring
      refine ⟨!₂[((k : ℝ) + t) / n, ((k : ℝ) + t) / n],
        diag (by positivity) ((div_le_one pos).2 (by linarith)), ?_⟩
      rw [e, dist_points]
      simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [Real.sqrt_sq (by positivity)]
      gcongr
      linarith
  · rw [dist_points]; norm_num

end Arche.Developments.StairsAndDiagonal.Claim1
