import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Arche.Lessons.Next.N5Remainders.PowerClasses

/-! Two moduli that are made for an exponent: `9` for cubes (`nt.remainders.three-cubes`), and a
prime `q = 2n + 1` for `n`-th powers (`nt.remainders.one-is-divisible`). -/

namespace Arche.Lessons.Next.N5Remainders.Cubes

/-! ### Three cubes modulo nine -/

/-- Step 1. Every cube is congruent to `0`, `1` or `-1` modulo `9`: with `x = 3k + r` the cube is
congruent to `r³ = r`. -/
lemma cube_mod_nine (x : ℤ) : ∃ r : ℤ, (r = 0 ∨ r = 1 ∨ r = -1) ∧ x ^ 3 ≡ r [ZMOD 9] := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1 ∨ r = -1) ∧ x = 3 * k + r := by
    have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases h with h | h | h
    · exact ⟨x / 3, 0, by simp, by omega⟩
    · exact ⟨x / 3, 1, by simp, by omega⟩
    · exact ⟨x / 3 + 1, -1, by simp, by omega⟩
  refine ⟨r, hr, ?_⟩
  have cube : r ^ 3 = r := by rcases hr with rfl | rfl | rfl <;> norm_num
  have e : (3 * k + r) ^ 3 = r ^ 3 + 9 * (3 * k ^ 3 + 3 * k ^ 2 * r + k * r ^ 2) := by ring
  rw [e, cube]
  exact Int.modEq_iff_dvd.mpr ⟨-(3 * k ^ 3 + 3 * k ^ 2 * r + k * r ^ 2), by ring⟩

/-- Step 2. A sum of three cubes is congruent to some `s` with `-3 ≤ s ≤ 3`, so not to `4` or `5`. -/
lemma no_sum {n : ℤ} (hn : n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) :
    ¬ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, h⟩
  obtain ⟨r, hr, hx⟩ := cube_mod_nine x
  obtain ⟨s, hs, hy⟩ := cube_mod_nine y
  obtain ⟨t, ht, hz⟩ := cube_mod_nine z
  have sum := (hx.add hy).add hz
  rw [h] at sum
  have lo : -3 ≤ r + s + t := by omega
  have hi : r + s + t ≤ 3 := by omega
  -- two of nine consecutive integers are not congruent
  have apart : ∀ c : ℤ, 4 ≤ c → c ≤ 5 → ¬ n ≡ c [ZMOD 9] := by
    intro c c4 c5 hc
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp (sum.symm.trans hc)
    omega
  rcases hn with h | h
  · exact apart 4 (by norm_num) (by norm_num) h
  · exact apart 5 (by norm_num) (by norm_num) h

/-- `nt.remainders.three-cubes.proof`, with the numbers of the statement and the remarks. -/
theorem three_cubes :
    (∀ n : ℤ, n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9] → ¬ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (∀ n ∈ ([4, 5, 13, 14, 22, 23, 31, 32] : List ℤ), ¬ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (¬ ((33 : ℤ) ≡ 4 [ZMOD 9] ∨ (33 : ℤ) ≡ 5 [ZMOD 9])) ∧
    (33 : ℤ) = 8866128975287528 ^ 3 + (-8778405442862239) ^ 3 + (-2736111468807040) ^ 3 ∧
    (∀ p : ℕ, p.Prime → ¬ 3 ∣ p - 1 → ∀ c : ZMod p, ∃ x : ZMod p, x ^ 3 = c) ∧
    (Finset.univ.image fun x : ZMod 9 => x ^ 3) = {0, 1, -1} ∧
    (Finset.univ.image fun x : ZMod 9 => x ^ 3).card = 3 := by
  refine ⟨fun n hn => no_sum hn, fun n hn => no_sum ?_, by decide, by norm_num,
    fun p hp h c => ?_, by decide, by decide⟩
  · revert n
    decide
  · have : Fact p.Prime := ⟨hp⟩
    exact (PowerClasses.power_classes p 3 (by norm_num)).2.2.2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h) c

/-! ### Three signs do not add up -/

/-- Step 1. If `q = 2n + 1` is a prime that does not divide `a`, then `aⁿ` is `1` or `-1`
modulo `q`. -/
lemma sign {n : ℕ} (hq : (2 * n + 1).Prime) {a : ℤ} (ha : ¬ ((2 * n + 1 : ℕ) : ℤ) ∣ a) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((2 * n + 1 : ℕ) : ℤ) ∣ a ^ n - s := by
  have co : IsCoprime a ((2 * n + 1 : ℕ) : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr ha).symm
  have fermat := (Int.ModEq.pow_card_sub_one_eq_one hq co).symm.dvd
  have e : a ^ (2 * n + 1 - 1) - 1 = (a ^ n - 1) * (a ^ n + 1) := by
    rw [Nat.add_sub_cancel, two_mul, pow_add]
    ring
  rw [e] at fermat
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd fermat with h | h
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, by simpa using h⟩

/-- `nt.remainders.one-is-divisible.proof`, with the examples of the statement and the remark that
solutions with a multiple of `q` remain. -/
theorem one_is_divisible :
    (∀ n : ℕ, 2 ≤ n → (2 * n + 1).Prime → ∀ x y z : ℤ, x ^ n + y ^ n = z ^ n →
      ((2 * n + 1 : ℕ) : ℤ) ∣ x ∨ ((2 * n + 1 : ℕ) : ℤ) ∣ y ∨ ((2 * n + 1 : ℕ) : ℤ) ∣ z) ∧
    (∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → 5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z) ∧
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ (8 : ℤ) ^ 2 + 15 ^ 2 = 17 ^ 2 ∧ (5 : ℤ) ∣ 15) ∧
    (2 * 3 + 1 = 7 ∧ Nat.Prime 7 ∧ 2 * 5 + 1 = 11 ∧ Nat.Prime 11 ∧ 2 * 6 + 1 = 13 ∧ Nat.Prime 13) ∧
    ∀ n : ℕ, 2 ≤ n → (0 : ℤ) ^ n + 1 ^ n = 1 ^ n ∧ ((2 * n + 1 : ℕ) : ℤ) ∣ 0 := by
  have main : ∀ n : ℕ, 2 ≤ n → (2 * n + 1).Prime → ∀ x y z : ℤ, x ^ n + y ^ n = z ^ n →
      ((2 * n + 1 : ℕ) : ℤ) ∣ x ∨ ((2 * n + 1 : ℕ) : ℤ) ∣ y ∨ ((2 * n + 1 : ℕ) : ℤ) ∣ z := by
    intro n hn hq x y z h
    -- Step 2
    by_contra hno
    obtain ⟨nx, ny, nz⟩ : _ ∧ _ ∧ _ := by simpa only [not_or] using hno
    obtain ⟨r, hr, dx⟩ := sign hq nx
    obtain ⟨s, hs, dy⟩ := sign hq ny
    obtain ⟨t, ht, dz⟩ := sign hq nz
    have d : ((2 * n + 1 : ℕ) : ℤ) ∣ r + s - t := by
      have d := (dz.sub dx).sub dy
      have e : z ^ n - t - (x ^ n - r) - (y ^ n - s) = r + s - t := by rw [← h]; ring
      rwa [e] at d
    have four : r + s - t = 3 ∨ r + s - t = 1 ∨ r + s - t = -1 ∨ r + s - t = -3 := by omega
    have le := Int.le_of_dvd (abs_pos.mpr (by omega)) ((dvd_abs _ _).mpr d)
    have : |r + s - t| ≤ 3 := abs_le.mpr (by omega)
    push_cast at le
    omega
  refine ⟨main, fun x y z h => ?_, by norm_num, by norm_num, fun n hn => ⟨?_, dvd_zero _⟩⟩
  · simpa using main 2 le_rfl (by norm_num) x y z h
  · rw [zero_pow (by omega), zero_add]

end Arche.Lessons.Next.N5Remainders.Cubes
