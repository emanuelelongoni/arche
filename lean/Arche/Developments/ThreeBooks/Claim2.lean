import Arche.Lessons.RealLine.Unique

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim2

open Arche.Lessons.RealLine.Unique (Complete)

/-!
Certificate for the claim `m2` of `dev.set.numbers.unique.three-books`, stated in the section "One
line". `Complete K` says that every nonempty set with an upper bound in `K` has a least upper bound.
The certificates of `ana.line.archimedean` and `ana.line.square-root` (`Arche.Lessons.RealLine.Bounds`)
speak of Mathlib's real numbers. Here the same proofs are given for every complete ordered field.
-/

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Otherwise the natural numbers have a least upper bound `s`, and some `n + 1` is above it. -/
theorem large (hK : Complete K) (x : K) : ∃ n : ℕ, x < n := by
  by_contra! h
  obtain ⟨s, hs⟩ := hK (Set.range fun n : ℕ => (n : K)) (Set.range_nonempty _)
    ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩
  obtain ⟨_, ⟨n, rfl⟩, hn, -⟩ := hs.exists_between (sub_lt_self s zero_lt_one)
  have h1 : ((n + 1 : ℕ) : K) ≤ s := hs.1 ⟨n + 1, rfl⟩
  push_cast at h1
  linarith

theorem small (hK : Complete K) (ε : K) (hε : 0 < ε) : ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : K) < ε := by
  obtain ⟨n, hn⟩ := large hK (1 / ε)
  have hp : (0 : K) < n := (one_div_pos.2 hε).trans hn
  exact ⟨n, Nat.cast_pos.1 hp, (one_div_lt hp hε).2 hn⟩

/-- The least upper bound of the `x ≥ 0` with `x² ≤ a` has the square `a`. -/
theorem lub_sq {a s : K} (ha : 0 ≤ a) (hs : IsLUB {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} s) :
    0 ≤ s ∧ s ^ 2 = a := by
  have s0 : 0 ≤ s := hs.1 ⟨le_rfl, by simpa using ha⟩
  refine ⟨s0, le_antisymm ?_ ?_⟩
  · -- too large: make the side shorter
    by_contra! l
    have sp : 0 < s := lt_of_le_of_ne s0 (by rintro rfl; nlinarith)
    let h := min s ((s ^ 2 - a) / (2 * s))
    have hp : 0 < h := lt_min sp (div_pos (sub_pos.2 l) (by positivity))
    have hl : h ≤ s := min_le_left _ _
    have hg : h * (2 * s) ≤ s ^ 2 - a :=
      (le_div_iff₀ (by positivity : 0 < 2 * s)).1 (min_le_right _ _)
    have ub : s - h ∈ upperBounds {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} := by
      rintro x ⟨-, hx⟩
      by_contra! bad
      nlinarith [mul_pos (sub_pos.2 bad) (show 0 < x + (s - h) by linarith), sq_pos_of_pos hp]
    linarith [hs.2 ub]
  · -- too small: make the side longer
    by_contra! l
    let h := min 1 ((a - s ^ 2) / (2 * s + 1))
    have hp : 0 < h := lt_min one_pos (div_pos (sub_pos.2 l) (by linarith))
    have hl : h ≤ 1 := min_le_left _ _
    have hg : h * (2 * s + 1) ≤ a - s ^ 2 :=
      (le_div_iff₀ (by linarith : 0 < 2 * s + 1)).1 (min_le_right _ _)
    have mem : s + h ∈ {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} := ⟨by linarith, by nlinarith⟩
    linarith [hs.1 mem]

theorem root (hK : Complete K) (a : K) (ha : 0 ≤ a) : ∃! s : K, 0 ≤ s ∧ s ^ 2 = a := by
  obtain ⟨s, hs⟩ := hK {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} ⟨0, le_rfl, by simpa using ha⟩
    ⟨a + 1, by
      rintro x ⟨-, hx⟩
      by_contra! h
      nlinarith⟩
  refine ⟨s, lub_sq ha hs, fun t ht => ?_⟩
  have h := lub_sq ha hs
  exact (pow_left_inj₀ ht.1 h.1 two_ne_zero).1 (ht.2.trans h.2.symm)

/-- The claim `m2`. -/
theorem certificate (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    -- every nonempty set with an upper bound has a least upper bound
    (hK : ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    -- no element is above all natural numbers
    (∀ x : K, ∃ n : ℕ, x < n) ∧
    (∀ ε : K, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : K) < ε) ∧
    -- unique roots
    ∀ a : K, 0 ≤ a → ∃! s : K, 0 ≤ s ∧ s ^ 2 = a :=
  ⟨large hK, small hK, root hK⟩

end Arche.Developments.ThreeBooks.Claim2
