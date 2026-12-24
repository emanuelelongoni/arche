import Arche.Lessons.Diophantine.Factor

namespace Arche.Lessons.Diophantine.SquarePlus
open QuadraticAlgebra Factor

lemma norm_dvd {a b : ℤ} {x y : R a b} (k : x ∣ y) : x.norm ∣ y.norm :=
  map_dvd QuadraticAlgebra.norm k

/-- A norm that divides an odd number and a power of two is one. -/
lemma unit_of_norm {a b : ℤ} [Good a b] {d : R a b} {n : ℤ} {k : ℕ} (ho : Odd n)
    (h1 : d.norm ∣ n) (h2 : d.norm ∣ 2 ^ k) : IsUnit d := by
  have c : IsCoprime (2 ^ k) n := by
    obtain ⟨m, rfl⟩ := ho
    exact IsCoprime.pow_left ⟨-m, 1, by ring⟩
  rw [unit_norm]
  rcases Int.isUnit_iff.mp (c.isUnit_of_dvd' h2 h1) with e | e
  · exact e
  · have := Factor.norm_nonneg d; omega

/-- Step 1. -/
theorem partA (x y : ℤ) : y ^ 2 + 1 = x ^ 3 ↔ x = 1 ∧ y = 0 := by
  constructor
  swap
  · rintro ⟨rfl, rfl⟩; norm_num
  intro h
  have ey : Even y := by
    by_contra k
    obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp k
    rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> ring_nf at h <;> omega
  have on : Odd (y ^ 2 + 1) := (ey.pow_of_ne_zero (by norm_num)).add_one
  let u : R (-1) 0 := ⟨y, 1⟩
  have nu : u.norm = y ^ 2 + 1 := by simp [u, norm_def]; ring
  have prod : u * star u = (x : R (-1) 0) ^ 3 := by
    rw [← algebraMap_norm_eq_mul_star, nu, h, map_pow]; rfl
  have ne : (x : R (-1) 0) ^ 3 ≠ 0 := by
    apply pow_ne_zero; intro e
    have : x = 0 := by simpa using congrArg QuadraticAlgebra.re e
    subst this; nlinarith [sq_nonneg y]
  obtain ⟨ε, v, e⟩ := powers prod ne (fun d h1 h2 => by
    have k1 := norm_dvd h1
    have k2 := norm_dvd (dvd_sub h1 h2)
    rw [nu] at k1
    refine unit_of_norm (k := 2) on k1 ?_
    convert k2 using 1; simp [u, norm_def])
  -- every unit is a cube
  have cube : ∃ w : R (-1) 0, u = w ^ 3 := by
    have i4 : (ω : R (-1) 0) ^ 2 = -1 := by ext <;> simp [pow_two]
    rcases (units_gauss ε).mp ε.isUnit with k | k | k | k <;> rw [k] at e
    · exact ⟨v, by rw [e]; ring⟩
    · exact ⟨-v, by rw [e]; ring⟩
    · exact ⟨-ω * v, by rw [e]; linear_combination (ω * v ^ 3) * i4⟩
    · exact ⟨ω * v, by rw [e]; linear_combination (-ω * v ^ 3) * i4⟩
  obtain ⟨⟨a, b⟩, e⟩ := cube
  have im : 1 = b * (3 * a ^ 2 - b ^ 2) := by
    have := congrArg QuadraticAlgebra.im e
    simp [u, pow_succ] at this; linarith
  have re : y = a ^ 3 - 3 * a * b ^ 2 := by
    have := congrArg QuadraticAlgebra.re e
    simp [u, pow_succ] at this; linarith
  have y0 : y = 0 := by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ im.symm) with rfl | rfl
    · omega
    · have : a ^ 2 = 0 := by linarith
      have : a = 0 := by simpa using this
      rw [re, this]; norm_num
  subst y0
  refine ⟨?_, rfl⟩
  apply Odd.pow_injective (by decide : Odd 3)
  show x ^ 3 = 1 ^ 3
  linarith

/-- Step 2. -/
theorem partB (x y : ℤ) : y ^ 2 + 2 = x ^ 3 ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  constructor
  swap
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
  intro h
  have oy : Odd y := by
    by_contra k
    obtain ⟨m, rfl⟩ := Int.not_odd_iff_even.mp k
    rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> ring_nf at h <;> omega
  have on : Odd (y ^ 2 + 2) := oy.pow.add_even even_two
  let u : R (-2) 0 := ⟨y, 1⟩
  have nu : u.norm = y ^ 2 + 2 := by simp [u, norm_def]; ring
  have prod : u * star u = (x : R (-2) 0) ^ 3 := by
    rw [← algebraMap_norm_eq_mul_star, nu, h, map_pow]; rfl
  have ne : (x : R (-2) 0) ^ 3 ≠ 0 := by
    apply pow_ne_zero; intro e
    have : x = 0 := by simpa using congrArg QuadraticAlgebra.re e
    subst this; nlinarith [sq_nonneg y]
  obtain ⟨ε, v, e⟩ := powers prod ne (fun d h1 h2 => by
    have k1 := norm_dvd h1
    have k2 := norm_dvd (dvd_sub h1 h2)
    rw [nu] at k1
    refine unit_of_norm (k := 3) on k1 ?_
    convert k2 using 1; simp [u, norm_def])
  have cube : ∃ w : R (-2) 0, u = w ^ 3 := by
    rcases (units_small (by norm_num) (ε : R (-2) 0)).mp ε.isUnit with k | k <;> rw [k] at e
    · exact ⟨v, by rw [e]; ring⟩
    · exact ⟨-v, by rw [e]; ring⟩
  obtain ⟨⟨a, b⟩, e⟩ := cube
  have im : 1 = b * (3 * a ^ 2 - 2 * b ^ 2) := by
    have := congrArg QuadraticAlgebra.im e
    simp [u, pow_succ] at this; linarith
  have re : y = a ^ 3 - 6 * a * b ^ 2 := by
    have := congrArg QuadraticAlgebra.re e
    simp [u, pow_succ] at this; linarith
  have nx : x = a ^ 2 + 2 * b ^ 2 := by
    apply Odd.pow_injective (by decide : Odd 3)
    show x ^ 3 = (a ^ 2 + 2 * b ^ 2) ^ 3
    rw [← h, ← nu, e, map_pow, norm_def]; ring
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ im.symm) with rfl | rfl
  · have : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with k | k
    · obtain rfl : a = 1 := by omega
      exact ⟨by rw [nx]; norm_num, Or.inr (by rw [re]; norm_num)⟩
    · obtain rfl : a = -1 := by omega
      exact ⟨by rw [nx]; norm_num, Or.inl (by rw [re]; norm_num)⟩
  · omega

/-- nt.diophantine.square-plus.proof -/
theorem squarePlus :
    (∀ x y : ℤ, y ^ 2 + 1 = x ^ 3 ↔ x = 1 ∧ y = 0) ∧
    (∀ x y : ℤ, y ^ 2 + 2 = x ^ 3 ↔ x = 3 ∧ (y = 5 ∨ y = -5)) := ⟨partA, partB⟩

end Arche.Lessons.Diophantine.SquarePlus
