import Arche.Developments.NoDents.Claim1
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.near.unit-ball.no-dents`, stated in the opening: the star
that fills itself. `Within S n p` says that one can walk from `(0,0)` to `p` with at most `n` steps
from `S`.
-/

open Claim1

/-- Long steps along the streets, three corners at a time, and short ones along the diagonals. -/
def star : Set (ℤ × ℤ) :=
  {(3, 0), (-3, 0), (0, 3), (0, -3), (1, 1), (-1, -1), (1, -1), (-1, 1)}

/-- With each step `|x| + |y|` grows by at most `3`. -/
theorem sum_le {n : ℕ} {p : ℤ × ℤ} (h : Within star n p) : |p.1| + |p.2| ≤ 3 * n := by
  obtain ⟨l, hl, hS, rfl⟩ := h
  have key : |l.sum.1| + |l.sum.2| ≤ 3 * l.length := by
    clear hl
    induction l with
    | nil => simp
    | cons s l ih =>
      have h2 := ih fun t ht => hS t (by simp [ht])
      have h1 : |s.1| + |s.2| ≤ 3 := by
        rcases hS s (by simp) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [List.sum_cons, List.length_cons, Prod.fst_add, Prod.snd_add]
      push_cast
      linarith [abs_add_le s.1 l.sum.1, abs_add_le s.2 l.sum.2]
  have : (l.length : ℤ) ≤ n := by exact_mod_cast hl
  linarith

/-- Walks can be put one after the other. -/
theorem within_add {S : Set (ℤ × ℤ)} {m n : ℕ} {p q : ℤ × ℤ} (hp : Within S m p)
    (hq : Within S n q) : Within S (m + n) (p + q) := by
  obtain ⟨l, hl, hS, rfl⟩ := hp
  obtain ⟨l', hl', hS', rfl⟩ := hq
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun s hs => ?_, List.sum_append⟩
  rcases List.mem_append.mp hs with h | h
  exacts [hS s h, hS' s h]

/-- The same step `m` times. -/
theorem within_repeated {S : Set (ℤ × ℤ)} {s : ℤ × ℤ} (hs : s ∈ S) (m : ℕ) :
    Within S m (m • s) :=
  ⟨List.replicate m s, by simp, fun t ht => List.eq_of_mem_replicate ht ▸ hs, by simp⟩

/-- With `|i| + |j|` long steps one reaches `(3i, 3j)`. -/
theorem long_steps (i j : ℤ) : Within star (i.natAbs + j.natAbs) (3 * i, 3 * j) := by
  have h1 : Within star i.natAbs (3 * i, 0) := by
    rcases Int.natAbs_eq i with e | e
    · convert within_repeated (S := star) (s := (3, 0)) (by simp [star]) i.natAbs using 1
      ext <;> simp [abs_eq_max_neg]; omega
    · convert within_repeated (S := star) (s := (-3, 0)) (by simp [star]) i.natAbs using 1
      ext <;> simp [abs_eq_max_neg]; omega
  have h2 : Within star j.natAbs (0, 3 * j) := by
    rcases Int.natAbs_eq j with e | e
    · convert within_repeated (S := star) (s := (0, 3)) (by simp [star]) j.natAbs using 1
      ext <;> simp [abs_eq_max_neg]; omega
    · convert within_repeated (S := star) (s := (0, -3)) (by simp [star]) j.natAbs using 1
      ext <;> simp [abs_eq_max_neg]; omega
  simpa using within_add h1 h2

/-- Rounding towards `0`. -/
theorem round_to_zero (r : ℝ) : ∃ i : ℤ, (i.natAbs : ℝ) ≤ |r| ∧ |(i : ℝ) - r| ≤ 1 := by
  rcases le_total 0 r with h | h
  · refine ⟨⌊r⌋, ?_, ?_⟩
    · have : (0 : ℝ) ≤ ⌊r⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg this, abs_of_nonneg h]
      exact Int.floor_le r
    · rw [abs_le]
      constructor <;> linarith [Int.floor_le r, Int.lt_floor_add_one r]
  · refine ⟨⌈r⌉, ?_, ?_⟩
    · have : (⌈r⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using h)
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos this, abs_of_nonpos h]
      linarith [Int.le_ceil r]
    · rw [abs_le]
      constructor <;> linarith [Int.le_ceil r, Int.ceil_lt_add_one r]

/-- The claim `m2`. -/
theorem certificate :
    -- every place within `n` steps lies in the diamond with the tips `(±3n, 0)` and `(0, ±3n)`
    (∀ (n : ℕ) (x y : ℤ), Within star n (x, y) → |x| + |y| ≤ 3 * n) ∧
    -- drawn so that the arms look equally long, the places come as near as one likes to each point
    -- of the full diamond
    (∀ a b : ℝ, |a| + |b| ≤ 3 → ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ x y : ℤ, Within star n (x, y) ∧
      |(x : ℝ) / n - a| ≤ e ∧ |(y : ℝ) / n - b| ≤ e) := by
  refine ⟨fun n x y h => sum_le h, fun a b hab e he => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (3 / e)
  refine ⟨M + 1, fun n hn => ?_⟩
  have hn' : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have small : 3 ≤ e * n := by
    have : 3 / e ≤ n := by linarith
    rwa [div_le_iff₀ he, mul_comm] at this
  obtain ⟨i, i1, i2⟩ := round_to_zero (n * a / 3)
  obtain ⟨j, j1, j2⟩ := round_to_zero (n * b / 3)
  have near : ∀ (k : ℤ) (c : ℝ), |(k : ℝ) - n * c / 3| ≤ 1 → |((3 * k : ℤ) : ℝ) / n - c| ≤ e := by
    intro k c h
    have e1 : ((3 * k : ℤ) : ℝ) / n - c = 3 * (k - n * c / 3) / n := by
      push_cast
      field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos pos, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      div_le_iff₀ pos]
    linarith
  refine ⟨3 * i, 3 * j, ?_, near i a i2, near j b j2⟩
  obtain ⟨l, hl, hS, hsum⟩ := long_steps i j
  refine ⟨l, hl.trans ?_, hS, hsum⟩
  have abs3 : ∀ c : ℝ, |n * c / 3| = n * |c| / 3 := fun c => by
    rw [abs_div, abs_mul, abs_of_pos pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [abs3] at i1 j1
  have : ((i.natAbs + j.natAbs : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_add]
    nlinarith
  exact_mod_cast this

end Arche.Developments.NoDents.Claim2
