import Arche.Lessons.Diophantine.DoubleCube

namespace Arche.Lessons.Diophantine.EightNine
open Shared DoubleCube

/-- Two cubes with the difference `2` are `-1` and `1`. -/
lemma difference {c d : ℤ} (h : d ^ 3 - c ^ 3 = 2) : c = -1 ∧ d = 1 := by
  have lt : c < d := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    (show c ^ 3 < d ^ 3 by linarith)
  -- consecutive cubes differ by `3c² + 3c + 1`
  have mono : (c + 1) ^ 3 ≤ d ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone lt
  have b : 3 * c * (c + 1) ≤ 1 := by linarith
  have c1 : -2 < c := by by_contra k; nlinarith
  have c2 : c < 1 := by by_contra k; nlinarith
  have hc : c = -1 ∨ c = 0 := by omega
  rcases hc with rfl | rfl
  · exact ⟨rfl, Odd.pow_injective (by decide : Odd 3) (show d ^ 3 = 1 ^ 3 by linarith)⟩
  · exfalso
    have : 1 < d := by by_contra k; have : d = 1 := by omega
                       subst this; norm_num at h
    nlinarith [sq_nonneg d]

/-- Step 1. -/
lemma evenCase {x y : ℤ} (h : y ^ 2 = x ^ 3 + 1) (ev : Even y) : x = -1 ∧ y = 0 := by
  have cop : IsCoprime (y - 1) (y + 1) := by
    have o : Odd (y - 1) := ev.sub_odd odd_one
    convert (two_coprime o).symm.add_mul_left_right 1 using 1; ring
  obtain ⟨⟨c, hc⟩, d, hd⟩ := cubes2 cop (show (y - 1) * (y + 1) = x ^ 3 by linear_combination h)
  obtain ⟨rfl, rfl⟩ := difference (show d ^ 3 - c ^ 3 = 2 by linarith)
  obtain rfl : y = 0 := by linarith
  exact ⟨Odd.pow_injective (by decide : Odd 3) (show x ^ 3 = (-1) ^ 3 by linarith), rfl⟩

/-- One of `k`, `k + 1` is a cube and the other one is twice a cube. -/
lemma split {k m : ℤ} (h : k * (k + 1) = 2 * m ^ 3) :
    (∃ c d, k = c ^ 3 ∧ k + 1 = 2 * d ^ 3) ∨ ∃ c d, k + 1 = c ^ 3 ∧ k = 2 * d ^ 3 := by
  have cop : IsCoprime k (k + 1) := ⟨-1, 1, by ring⟩
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · right
    have c : IsCoprime j (2 * j + 1) := cop.of_mul_left_right
    obtain ⟨⟨d, hd⟩, c, hc⟩ := cubes2 c (show j * (2 * j + 1) = m ^ 3 by linarith)
    exact ⟨c, d, hc, by rw [← hd]⟩
  · left
    have e : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [e] at cop h ⊢
    obtain ⟨⟨c, hc⟩, d, hd⟩ := cubes2 cop.of_mul_right_right
      (show (2 * j + 1) * (j + 1) = m ^ 3 by linarith)
    exact ⟨c, d, hc, by rw [← hd]⟩

/-- Step 2 for `y = 2k + 1` with `k ≥ 0`. -/
lemma oddCase {x k : ℤ} (hk : 0 ≤ k) (h : (2 * k + 1) ^ 2 = x ^ 3 + 1) :
    (x = 0 ∧ k = 0) ∨ (x = 2 ∧ k = 1) := by
  have ex : Even x := by
    have : Even (x ^ 3) := ⟨2 * k * (k + 1), by linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨m, rfl⟩ := ex.two_dvd
  have e : k * (k + 1) = 2 * m ^ 3 := by linarith
  have k01 : k = 0 ∨ k = 1 := by
    rcases split e with ⟨c, d, hc, hd⟩ | ⟨c, d, hc, hd⟩
    · rcases doubleCube c 1 d (by linarith) with rfl | rfl
      · right; rw [hc]; norm_num
      · norm_num at hc; omega
    · rcases doubleCube c (-1) d (by linarith) with rfl | rfl
      · norm_num at hc; omega
      · left; norm_num at hc; omega
  rcases k01 with rfl | rfl
  · left
    have : m ^ 3 = 0 := by linarith
    have : m = 0 := by simpa using this
    simp [this]
  · right
    have : m = 1 := Odd.pow_injective (by decide : Odd 3) (show m ^ 3 = 1 ^ 3 by linarith)
    simp [this]

/-- nt.diophantine.eight-nine.proof -/
theorem eightNine :
    (∀ x y : ℤ, y ^ 2 = x ^ 3 + 1 ↔
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3))) ∧
    ∀ x y : ℤ, 0 < x ^ 3 → 0 < y ^ 2 → y ^ 2 = x ^ 3 + 1 → x ^ 3 = 8 ∧ y ^ 2 = 9 := by
  have main (x y : ℤ) : y ^ 2 = x ^ 3 + 1 ↔
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)) := by
    constructor
    · intro h
      rcases Int.even_or_odd y with ev | ⟨k, rfl⟩
      · exact Or.inl (evenCase h ev)
      right
      rcases le_or_gt 0 k with hk | hk
      · rcases oddCase hk h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · -- replace `y` by `-y`
        rcases oddCase (k := -k - 1) (by omega) (by rw [← h]; ring) with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · left; exact ⟨rfl, by omega⟩
        · right; exact ⟨rfl, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> norm_num
  refine ⟨main, fun x y hx _ h => ?_⟩
  rcases (main x y).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> norm_num at *

end Arche.Lessons.Diophantine.EightNine
