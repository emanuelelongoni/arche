import Arche.Lessons.Diophantine.RamanujanNagell

/-! The numbers `α = (1+√-7)/2` and `β = (1-√-7)/2` live in the ring `S = R (-2) 1`, which is
`ℤ[t]` with `t² = t - 2`; `r = α - β` is the root `√-7`. -/

namespace Arche.Lessons.Next.N5Equations.SevenSequence
open QuadraticAlgebra Diophantine.Factor Diophantine.RamanujanNagell

def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => u (m + 1) - 2 * u m

def v : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | m + 2 => v (m + 1) - 2 * v m

/-- `α` is a root of `t² = t - 2`. -/
lemma α_sq : α ^ 2 = α - 2 := by linear_combination α * sum - prod

/-- Step 1: `α ^ m = (v_m + u_m √-7) / 2`. -/
lemma step1 (m : ℕ) : 2 * α ^ m = (v m : S) + (u m : S) * r ∧
    2 * α ^ (m + 1) = (v (m + 1) : S) + (u (m + 1) : S) * r := by
  induction m with
  | zero => exact ⟨by simp [u, v], by simp only [u, v]; push_cast; linear_combination two_α⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [u, v]
    push_cast
    linear_combination 2 * α ^ m * α_sq + ih.2 - 2 * ih.1

/-- The two coordinates of `α ^ m` in the basis `1, α`. -/
lemma coords (m : ℕ) : (α ^ m).im = u m ∧ 2 * (α ^ m).re = v m - u m := by
  have h := (step1 m).1
  have h1 := congrArg QuadraticAlgebra.im h
  have h2 := congrArg QuadraticAlgebra.re h
  have e : (2 : S) = ((2 : ℤ) : S) := by norm_cast
  rw [e] at h1 h2
  simp at h1 h2
  constructor <;> omega

lemma norm_α : α.norm = 2 := by simp [norm_def]

/-- Step 2: compare the norms. -/
lemma step2 (m : ℕ) : v m ^ 2 + 7 * u m ^ 2 = 2 ^ (m + 2) := by
  have n : (α ^ m).norm = 2 ^ m := by rw [map_pow, norm_α]
  have f := four_norm (α ^ m)
  obtain ⟨h1, h2⟩ := coords m
  rw [n, h1, h2] at f
  rw [pow_add]; linear_combination -f

lemma β_prime : Prime β := by
  have h := (MulEquiv.prime_iff (starMulAut (R := S))).mpr α_prime
  exact h

/-- Step 3: `γ = (x + √-7) / 2` and its conjugate have the product `2 ^ (n-2)` and only units
as common divisors. -/
lemma step3 {x : ℤ} {n : ℕ} (hx : 0 < x) (h : x ^ 2 + 7 = 2 ^ n) :
    ∃ m : ℕ, n = m + 2 ∧ 1 ≤ m ∧ ∃ γ : S, 2 * γ = (x : S) + r ∧ γ.norm = 2 ^ m ∧
      γ * star γ = α ^ m * β ^ m ∧ ∀ d, d ∣ γ → d ∣ star γ → IsUnit d := by
  have n3 : 3 ≤ n := by
    by_contra k
    have : n ≤ 2 := by omega
    interval_cases n <;> nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have ox : Odd x := by
    by_contra k
    obtain ⟨j, rfl⟩ := Int.not_odd_iff_even.mp k
    rw [pow_add] at h; ring_nf at h; omega
  obtain ⟨j, rfl⟩ := ox
  let γ : S := ⟨j, 1⟩
  have nγ : γ.norm = 2 ^ m := by
    rw [pow_add] at h
    simp only [γ, norm_def]; linarith
  have dγ : γ - star γ = r := by ext <;> simp [γ]
  refine ⟨m, rfl, by omega, γ, ?_, nγ, ?_, fun d h1 h2 => ?_⟩
  · have e : (2 : S) = ((2 : ℤ) : S) := by norm_cast
    rw [e]
    ext <;> simp [γ]
  · rw [← algebraMap_norm_eq_mul_star, nγ, map_pow, ← mul_pow, prod]; rfl
  · have k1 := norm_dvd h1
    have k2 := norm_dvd (dvd_sub h1 h2)
    have n7 : r.norm = 7 := by simp [norm_def]
    rw [nγ] at k1
    rw [dγ, n7] at k2
    have c : IsCoprime ((2 : ℤ) ^ m) 7 := IsCoprime.pow_left (by norm_num)
    rcases Int.isUnit_iff.mp (c.isUnit_of_dvd' k1 k2) with k | k
    · exact unit_norm.mpr k
    · have := Diophantine.Factor.norm_nonneg d; omega

/-- Step 4: by unique factorisation `γ` is a power of `α` or of `β` up to the sign. -/
lemma step4 {γ : S} {m : ℕ} (nγ : γ.norm = 2 ^ m) (hγ : γ * star γ = α ^ m * β ^ m)
    (cop : ∀ d, d ∣ γ → d ∣ star γ → IsUnit d) :
    γ = α ^ m ∨ γ = -α ^ m ∨ γ = β ^ m ∨ γ = -β ^ m := by
  obtain ⟨d1, d2, h1, h2, e⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro _ hγ)
  obtain ⟨i, -, a1⟩ := (dvd_prime_pow α_prime m).mp h1
  obtain ⟨j, -, a2⟩ := (dvd_prime_pow β_prime m).mp h2
  have a : Associated (α ^ i * β ^ j) γ := by rw [e]; exact (a1.mul_mul a2).symm
  obtain ⟨c, hc⟩ := a
  -- both factors cannot occur
  have one : i = 0 ∨ j = 0 := by
    by_contra k
    have k : i ≠ 0 ∧ j ≠ 0 := not_or.mp k
    have t : (2 : S) ∣ γ := by
      rw [← hc, ← prod]
      exact (mul_dvd_mul (dvd_pow_self _ k.1) (dvd_pow_self _ k.2)).mul_right _
    have t' : (2 : S) ∣ star γ := by
      obtain ⟨g, rfl⟩ := t
      exact ⟨star g, by rw [star_mul, mul_comm]; simp⟩
    have := unit_norm.mp (cop 2 t t')
    rw [← prod, map_mul, QuadraticAlgebra.norm_star, norm_α] at this
    norm_num at this
  -- the norm gives the exponent
  have ij : i + j = m := by
    have nc := unit_norm.mp c.isUnit
    have := congrArg QuadraticAlgebra.norm hc
    rw [map_mul, map_mul, map_pow, map_pow, QuadraticAlgebra.norm_star, norm_α, nc, nγ, mul_one,
      ← pow_add] at this
    exact Int.pow_right_injective (by norm_num) this
  have uc := (units_small (by norm_num) (c : S)).mp c.isUnit
  rcases one with rfl | rfl
  · obtain rfl : j = m := by omega
    rcases uc with k | k <;> rw [k] at hc
    · right; right; left; rw [← hc]; ring
    · right; right; right; rw [← hc]; ring
  · obtain rfl : i = m := by omega
    rcases uc with k | k <;> rw [k] at hc
    · left; rw [← hc]; ring
    · right; left; rw [← hc]; ring

/-- Step 4, the end: compare the coefficients. -/
lemma compare {x : ℤ} {n : ℕ} (hx : 0 < x) (h : x ^ 2 + 7 = 2 ^ n) :
    3 ≤ n ∧ (u (n - 2) = 1 ∨ u (n - 2) = -1) ∧ x = |v (n - 2)| := by
  obtain ⟨m, rfl, hm, γ, e, nγ, hγ, cop⟩ := step3 hx h
  have t : (2 : S) = ((2 : ℤ) : S) := by norm_cast
  rw [t] at e
  have i := congrArg QuadraticAlgebra.im e
  have j := congrArg QuadraticAlgebra.re e
  simp at i j
  obtain ⟨p, q⟩ := coords m
  have k : (u m = 1 ∨ u m = -1) ∧ (x = v m ∨ x = -v m) := by
    rcases step4 nγ hγ cop with k | k | k | k
    · rw [k] at i j; omega
    · rw [k] at i j; simp only [im_neg, re_neg] at i j; omega
    · rw [k, ← star_α_pow] at i j; simp only [im_star, re_star] at i j; omega
    · rw [k, ← star_α_pow] at i j; simp only [im_neg, re_neg, im_star, re_star] at i j; omega
  refine ⟨by omega, k.1, ?_⟩
  rcases k.2 with k | k
  · rw [Nat.add_sub_cancel, ← k, abs_of_pos hx]
  · rw [Nat.add_sub_cancel, ← abs_neg, ← k, abs_of_pos hx]

/-- Step 5. -/
lemma step5 {x : ℤ} {n : ℕ} (hn : 3 ≤ n) (hu : u (n - 2) = 1 ∨ u (n - 2) = -1)
    (hx : x = |v (n - 2)|) : x ^ 2 + 7 = 2 ^ n := by
  have h := step2 (n - 2)
  rw [show n - 2 + 2 = n by omega] at h
  have : u (n - 2) ^ 2 = 1 := by rcases hu with k | k <;> rw [k] <;> norm_num
  rw [hx, sq_abs, ← h, this]; norm_num

/-- nt.equations.seven-sequence.proof -/
theorem sevenSequence :
    (∀ m, v m ^ 2 + 7 * u m ^ 2 = 2 ^ (m + 2)) ∧
    (∀ (x : ℤ) (n : ℕ), 0 < x → 0 < n →
      (x ^ 2 + 7 = 2 ^ n ↔ 3 ≤ n ∧ (u (n - 2) = 1 ∨ u (n - 2) = -1) ∧ x = |v (n - 2)|)) ∧
    (List.range 14).map (fun m => u (m + 1)) =
      [1, 1, -1, -3, -1, 5, 7, -3, -17, -11, 23, 45, -1, -91] ∧
    [1, 2, 3, 5, 13].map (fun m => |v m|) = [1, 3, 5, 11, 181] :=
  ⟨step2, fun _ _ hx _ => ⟨compare hx, fun h => step5 h.1 h.2.1 h.2.2⟩, by decide, by decide⟩

end Arche.Lessons.Next.N5Equations.SevenSequence
