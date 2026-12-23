import Arche.Lessons.TropicalGeometry.Valuations

namespace Arche.Lessons.TropicalGeometry.TwoAdic

open Polynomial Univariate Valuations

variable (K : Type*) [Field K]

/-- `F = 8X³ + 2X² + X + 4`. -/
noncomputable def F : K[X] := C 8 * X ^ 3 + C 2 * X ^ 2 + X + C 4

variable {K}

theorem coeff_F (i : ℕ) : (F K).coeff i =
    if i = 0 then 4 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 8 else 0 := by
  rcases i with _ | _ | _ | _ | i <;> simp [F, coeff_X, coeff_C, coeff_X_pow]

theorem eval_F (x : K) : (F K).eval x = 8 * x ^ 3 + 2 * x ^ 2 + x + 4 := by simp [F]

variable {v : AddValuation K (WithTop ℝ)}

theorem vals (h2 : v 2 = 1) : v ((F K).coeff 0) = ((2 : ℝ) : WithTop ℝ) ∧
    v ((F K).coeff 1) = ((0 : ℝ) : WithTop ℝ) ∧ v ((F K).coeff 2) = ((1 : ℝ) : WithTop ℝ) ∧
    v ((F K).coeff 3) = ((3 : ℝ) : WithTop ℝ) := by
  have h4 : v 4 = ((2 : ℝ) : WithTop ℝ) := by
    rw [show (4 : K) = 2 * 2 by norm_num, v.map_mul, h2]; norm_cast
  have h8 : v 8 = ((3 : ℝ) : WithTop ℝ) := by
    rw [show (8 : K) = 2 * 4 by norm_num, v.map_mul, h2, h4]; norm_cast
  simp only [coeff_F]
  exact ⟨by simpa using h4, by simp, by simpa using h2, by simpa using h8⟩

variable [CharZero K]

theorem natDegree_F : (F K).natDegree = 3 := by
  unfold F
  compute_degree!

theorem F_ne : F K ≠ 0 := fun h => by simpa [h] using natDegree_F (K := K)

/-- `trop(F)(x) = min(2, x, 1 + 2x, 3 + 3x)`: a number below these four terms is below all. -/
theorem terms (h2 : v 2 = 1) {x μ : ℝ} (e0 : μ ≤ 2) (e1 : μ ≤ x) (e2 : μ ≤ 1 + 2 * x)
    (e3 : μ ≤ 3 + 3 * x) (i : ℕ) :
    (μ : WithTop ℝ) ≤ v ((F K).coeff i) + ((i * x : ℝ) : WithTop ℝ) := by
  obtain ⟨h0, h1, h2, h3⟩ := vals h2
  rcases i with _ | _ | _ | _ | i
  · rw [h0, ← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; linarith
  · rw [zero_add, h1, ← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; linarith
  · change _ ≤ v ((F K).coeff 2) + _
    rw [h2, ← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; linarith
  · change _ ≤ v ((F K).coeff 3) + _
    rw [h3, ← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_F]; omega), v.map_zero, WithTop.top_add]
    exact le_top

/-- Step 1. The corners `2`, `-1`, `-2` give three roots, and there are no others. -/
theorem sizes [IsAlgClosed K] (h2 : v 2 = 1) : (F K).roots.map v =
    {((2 : ℝ) : WithTop ℝ), ((-1 : ℝ) : WithTop ℝ), ((-2 : ℝ) : WithTop ℝ)} := by
  obtain ⟨c0, c1, c2, c3⟩ := vals (K := K) h2
  -- at `x = 2` the terms are `2, 2, 5, 9`
  obtain ⟨α, hα, eα⟩ := exists_root_of_corner (v := v) (F_ne (K := K)) (x := 2) (μ := 2)
    (terms h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) zero_ne_one
    (by rw [c0, ← WithTop.coe_add]; norm_num) (by rw [c1, ← WithTop.coe_add]; norm_num)
  -- at `x = -1` they are `2, -1, -1, 0`
  obtain ⟨β, hβ, eβ⟩ := exists_root_of_corner (v := v) (F_ne (K := K)) (x := -1) (μ := -1)
    (terms h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (i := 1) (j := 2)
    (by norm_num)
    (by rw [c1, ← WithTop.coe_add, WithTop.coe_inj]; norm_num)
    (by rw [c2, ← WithTop.coe_add, WithTop.coe_inj]; norm_num)
  -- at `x = -2` they are `2, -2, -3, -3`
  obtain ⟨γ, hγ, eγ⟩ := exists_root_of_corner (v := v) (F_ne (K := K)) (x := -2) (μ := -3)
    (terms h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (i := 2) (j := 3)
    (by norm_num)
    (by rw [c2, ← WithTop.coe_add, WithTop.coe_inj]; norm_num)
    (by rw [c3, ← WithTop.coe_add, WithTop.coe_inj]; norm_num)
  have card : ((F K).roots.map v).card = 3 := by
    rw [Multiset.card_map, ← (IsAlgClosed.splits (F K)).natDegree_eq_card_roots, natDegree_F]
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset ?_).2 ?_) ?_).symm
  · simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, WithTop.coe_inj, Multiset.nodup_singleton]
    norm_num
  · intro s hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Multiset.mem_map.2 ⟨α, hα, eα⟩
    · exact Multiset.mem_map.2 ⟨β, hβ, eβ⟩
    · exact Multiset.mem_map.2 ⟨γ, hγ, eγ⟩
  · rw [card]; rfl

/-- Step 2, the form of a rational root. -/
theorem form [IsAlgClosed K] (h2 : v 2 = 1) (q : ℚ) (hq : (F K).eval (q : K) = 0) :
    q = 4 ∨ q = -4 ∨ q = 1 / 2 ∨ q = -(1 / 2) ∨ q = 1 / 4 ∨ q = -(1 / 4) := by
  have hv : v (q : K) = ((2 : ℝ) : WithTop ℝ) ∨ v (q : K) = ((-1 : ℝ) : WithTop ℝ) ∨
      v (q : K) = ((-2 : ℝ) : WithTop ℝ) := by
    have := Multiset.mem_map_of_mem v ((mem_roots (F_ne (K := K))).2 hq)
    rw [sizes h2] at this
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using this
  have eq : 8 * q.num ^ 3 + 2 * q.num ^ 2 * q.den + q.num * (q.den : ℤ) ^ 2 +
      4 * (q.den : ℤ) ^ 3 = 0 := by
    rw [eval_F] at hq
    have h1 : 8 * q ^ 3 + 2 * q ^ 2 + q + 4 = 0 := by exact_mod_cast hq
    have hs : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h3 : 8 * (q.num : ℚ) ^ 3 + 2 * q.num ^ 2 * q.den + q.num * (q.den : ℚ) ^ 2 +
        4 * (q.den : ℚ) ^ 3 = 0 := by
      have e : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      rw [e]; linear_combination (q.den : ℚ) ^ 3 * h1
    exact_mod_cast h3
  have cop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact q.reduced
  have hs : q.den ∣ 2 ^ 3 := by
    have : (q.den : ℤ) ∣ q.num ^ 3 * 8 :=
      ⟨-(2 * q.num ^ 2 + q.num * q.den + 4 * (q.den : ℤ) ^ 2), by linear_combination eq⟩
    exact_mod_cast (cop.symm.pow_right (n := 3)).dvd_of_dvd_mul_left this
  have hr : q.num.natAbs ∣ 2 ^ 2 := by
    have : q.num ∣ (q.den : ℤ) ^ 3 * 4 :=
      ⟨-(8 * q.num ^ 2 + 2 * q.num * q.den + (q.den : ℤ) ^ 2), by linear_combination eq⟩
    have := (cop.pow_right (n := 3)).dvd_of_dvd_mul_left this
    exact Int.natAbs_dvd_natAbs.2 this
  obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hs
  obtain ⟨i, hi, ei⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hr
  have pw : ∀ k : ℕ, v ((2 : K) ^ k) = ((k : ℝ) : WithTop ℝ) := fun k => by
    rw [v.map_pow, h2, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one]
  -- `q = ± 2^i / 2^j`, so its valuation is `i - j`
  have hq' : q = 2 ^ i / 2 ^ j ∨ q = -(2 ^ i / 2 ^ j) := by
    have e := Rat.num_div_den q
    rw [ej] at e
    rcases Int.natAbs_eq q.num with h | h <;> rw [ei] at h <;> rw [h] at e <;> push_cast at e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [← e]; ring)
  have two : (2 : K) ≠ 0 := two_ne_zero
  have hw : v ((2 : K) ^ i / 2 ^ j) + ((j : ℝ) : WithTop ℝ) = ((i : ℝ) : WithTop ℝ) := by
    rw [← pw j, ← v.map_mul, div_mul_cancel₀ _ (pow_ne_zero _ two), pw]
  have hw' : v (q : K) = (((i : ℝ) - j : ℝ) : WithTop ℝ) := by
    rcases hq' with h | h <;> rw [h] <;> push_cast
    · exact shift_eq.1 hw
    · rw [v.map_neg]; exact shift_eq.1 hw
  rw [hw'] at hv
  simp only [WithTop.coe_inj] at hv
  interval_cases i <;> interval_cases j <;>
    first
    | exfalso; norm_num at hv; done
    | norm_num at hq' ⊢; tauto

/-- x.geo.tropical.two-adic.solution. (a) The roots of `F` have the valuations `2, -1, -2`, as a
multiset. (b) A rational root is one of `±4, ±1/2, ±1/4`; and there is none. -/
theorem two_adic [IsAlgClosed K] (v : AddValuation K (WithTop ℝ)) (h2 : v 2 = 1)
    (_hodd : ∀ m : ℤ, Odd m → v (m : K) = 0) :
    (F K).roots.map v = {((2 : ℝ) : WithTop ℝ), ((-1 : ℝ) : WithTop ℝ), ((-2 : ℝ) : WithTop ℝ)} ∧
    (∀ q : ℚ, (F K).eval (q : K) = 0 →
      q = 4 ∨ q = -4 ∨ q = 1 / 2 ∨ q = -(1 / 2) ∨ q = 1 / 4 ∨ q = -(1 / 4)) ∧
    ∀ q : ℚ, (F K).eval (q : K) ≠ 0 := by
  refine ⟨sizes h2, form h2, fun q hq => ?_⟩
  have h := form h2 q hq
  rw [eval_F] at hq
  have h1 : 8 * q ^ 3 + 2 * q ^ 2 + q + 4 = 0 := by exact_mod_cast hq
  -- the values are `552`, `-480`, `6`, `3`, `9/2` and `15/4`
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h1

end Arche.Lessons.TropicalGeometry.TwoAdic
