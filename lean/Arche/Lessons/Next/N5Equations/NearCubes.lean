import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic
import Arche.Lessons.Diophantine.Three

/-! Cubes that miss by one (`nt.equations.eg-near-cubes`). -/

namespace Arche.Lessons.Next.N5Equations.NearCubes

/-- The first two terms of the identity, with `u = 9t⁴` and `w = 3t`. -/
lemma two_terms (t : ℤ) :
    (9 * t ^ 4) ^ 3 + (3 * t - 9 * t ^ 4) ^ 3 = 27 * t ^ 3 - 243 * t ^ 6 + 729 * t ^ 9 := by
  have key (u w : ℤ) : u ^ 3 + (w - u) ^ 3 = w ^ 3 - 3 * w ^ 2 * u + 3 * w * u ^ 2 := by ring
  rw [key]; ring

/-- The third term. -/
lemma third_term (t : ℤ) :
    (1 - 9 * t ^ 3) ^ 3 = 1 - 27 * t ^ 3 + 243 * t ^ 6 - 729 * t ^ 9 := by ring

lemma identity (t : ℤ) :
    (9 * t ^ 4) ^ 3 + (3 * t - 9 * t ^ 4) ^ 3 + (1 - 9 * t ^ 3) ^ 3 = 1 := by
  rw [two_terms, third_term]; ring

/-- The identity for `t ≥ 1`, with positive numbers. -/
lemma positive {t : ℤ} (ht : 1 ≤ t) :
    0 < 9 * t ^ 4 - 3 * t ∧ 0 < 9 * t ^ 3 - 1 ∧ 0 < 9 * t ^ 4 ∧
      (9 * t ^ 4 - 3 * t) ^ 3 + (9 * t ^ 3 - 1) ^ 3 = (9 * t ^ 4) ^ 3 - 1 := by
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have h4 : t ≤ t ^ 4 := le_self_pow₀ ht (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linear_combination -identity t⟩

/-- No number of the third miss is `9t⁴`. -/
lemma not_nine {t : ℤ} : 9 * t ^ 4 ≠ 172 ∧ 9 * t ^ 4 ≠ 138 ∧ 9 * t ^ 4 ≠ 135 := by
  refine ⟨by omega, by omega, fun h => ?_⟩
  have h15 : t ^ 4 = 15 := by omega
  have hs : (t ^ 2) ^ 2 = 15 := by rw [← h15]; ring
  have : t ^ 2 < 4 := by nlinarith
  have : 3 < t ^ 2 := by nlinarith [sq_nonneg t]
  omega

/-- `nt.equations.eg-near-cubes`. -/
theorem nearCubes :
    -- three misses
    ((6 : ℤ) ^ 3 + 8 ^ 3 = 728 ∧ (728 : ℤ) = 9 ^ 3 - 1 ∧
      (9 : ℤ) ^ 3 + 10 ^ 3 = 1729 ∧ (1729 : ℤ) = 12 ^ 3 + 1 ∧
      (135 : ℤ) ^ 3 + 138 ^ 3 = 172 ^ 3 - 1) ∧
    -- the identity, and its values for `t = 1` and `t = -1`
    (∀ t : ℤ, (9 * t ^ 4) ^ 3 + (3 * t - 9 * t ^ 4) ^ 3 + (1 - 9 * t ^ 3) ^ 3 = 1) ∧
    (fun t : ℤ => (9 * t ^ 4, 3 * t - 9 * t ^ 4, 1 - 9 * t ^ 3)) 1 = (9, -6, -8) ∧
    (fun t : ℤ => (9 * t ^ 4, 3 * t - 9 * t ^ 4, 1 - 9 * t ^ 3)) (-1) = (9, -12, 10) ∧
    -- infinitely many cubes
    (∀ t : ℤ, 1 ≤ t → 0 < 9 * t ^ 4 - 3 * t ∧ 0 < 9 * t ^ 3 - 1 ∧ 0 < 9 * t ^ 4 ∧
      (9 * t ^ 4 - 3 * t) ^ 3 + (9 * t ^ 3 - 1) ^ 3 = (9 * t ^ 4) ^ 3 - 1) ∧
    {c : ℤ | ∃ z : ℤ, 0 < z ∧ c = z ^ 3 ∧
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = z ^ 3 - 1}.Infinite ∧
    -- the third miss is not in the family
    (∀ t : ℤ, 9 * t ^ 4 ≠ 172 ∧ 9 * t ^ 4 ≠ 138 ∧ 9 * t ^ 4 ≠ 135) ∧
    -- the difference `0` never occurs
    (∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x ^ 3 + y ^ 3 ≠ z ^ 3) := by
  refine ⟨by norm_num, identity, by norm_num, by norm_num, fun t => positive, ?_,
    fun t => not_nine, fun x y z hx hy hz h =>
      Diophantine.Three.three ⟨x, y, z, hx.ne', hy.ne', hz.ne', h⟩⟩
  have mono : StrictMonoOn (fun t : ℤ => (9 * t ^ 4) ^ 3) (Set.Ici 1) := by
    intro s hs t _ st
    have hs : (1 : ℤ) ≤ s := hs
    have : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ st (by omega) (by norm_num)
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  refine ((Set.Ici_infinite (1 : ℤ)).image mono.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := positive ht
  exact ⟨9 * t ^ 4, h3, rfl, _, _, h1, h2, h4⟩

end Arche.Lessons.Next.N5Equations.NearCubes
