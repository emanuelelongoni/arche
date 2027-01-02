import Arche.Lessons.Rings.WittClasses

/-! A finite division ring does not have dimension `2`, `3`, `4` or `6` over its centre. Each time
one number larger than `q - 1` divides every class with more than one element. -/

namespace Arche.Lessons.Next.N3Finite.SmallDimensions
open Polynomial

/-- The frame of all steps: a number `c > q - 1` that divides `q^n - 1` and all summands would
divide `q - 1`, which is positive. -/
lemma common_factor {q c : ℤ} {n r : ℕ} (hq : 1 < q) (hc : q - 1 < c) {d : Fin r → ℕ}
    (eq : q ^ n - 1 = (q - 1) + ∑ i, (q ^ n - 1) / (q ^ d i - 1))
    (left : c ∣ q ^ n - 1) (each : ∀ i, c ∣ (q ^ n - 1) / (q ^ d i - 1)) : False := by
  rw [eq] at left
  have := (Int.dvd_add_left (Finset.dvd_sum fun i _ => each i)).mp left
  exact absurd (Int.le_of_dvd (by omega) this) (by omega)

/-- One summand, written without the quotient. -/
lemma summand {q s : ℤ} {n d : ℕ} (hq : 1 < q) (hd : 0 < d) (h : q ^ n - 1 = s * (q ^ d - 1)) :
    (q ^ n - 1) / (q ^ d - 1) = s := by
  have pos : 0 < q ^ d - 1 := sub_pos.mpr (one_lt_pow₀ hq hd.ne')
  rw [h, Int.mul_ediv_cancel _ pos.ne']

section Numbers
variable {q : ℤ} {r : ℕ} {d : Fin r → ℕ} (hq : 1 < q)
include hq

/-- Step 1, for every prime `n`: the only possible `dᵢ` is `1`, and
`c = q^(n-1) + ⋯ + q + 1`. -/
lemma not_prime {n : ℕ} (hn : n.Prime) (bounds : ∀ i, 0 < d i ∧ d i < n ∧ d i ∣ n)
    (eq : q ^ n - 1 = (q - 1) + ∑ i, (q ^ n - 1) / (q ^ d i - 1)) : False := by
  have geom : (∑ i ∈ Finset.range n, q ^ i) * (q - 1) = q ^ n - 1 := geom_sum_mul q n
  have big : q - 1 < ∑ i ∈ Finset.range n, q ^ i := by
    have sub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
      intro i hi
      have := hn.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_range.mpr (by omega)
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => q ^ i) sub
      (fun i _ _ => pow_nonneg (by omega) i)
    rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one] at this
    omega
  refine common_factor hq big eq ⟨q - 1, geom.symm⟩ fun i => ?_
  obtain ⟨-, lt, dvd⟩ := bounds i
  have one : d i = 1 := (hn.eq_one_or_self_of_dvd _ dvd).resolve_right lt.ne
  rw [one, summand hq one_pos (by rw [pow_one]; exact geom.symm)]

/-- Step 2: `c = q² + 1`. -/
lemma not_four (bounds : ∀ i, 0 < d i ∧ d i < 4 ∧ d i ∣ 4)
    (eq : q ^ 4 - 1 = (q - 1) + ∑ i, (q ^ 4 - 1) / (q ^ d i - 1)) : False := by
  refine common_factor (c := q ^ 2 + 1) hq (by nlinarith) eq ⟨q ^ 2 - 1, by ring⟩ fun i => ?_
  obtain ⟨pos, lt, dvd⟩ := bounds i
  have cases : d i = 1 ∨ d i = 2 := by
    generalize d i = e at pos lt dvd ⊢
    interval_cases e <;> revert dvd <;> decide
  rcases cases with e | e <;> rw [e]
  · rw [summand (s := (q + 1) * (q ^ 2 + 1)) hq (by norm_num) (by ring)]
    exact dvd_mul_left _ _
  · rw [summand (s := q ^ 2 + 1) hq (by norm_num) (by ring)]

omit hq in
lemma divisors_six {e : ℕ} (h : 0 < e ∧ e < 6 ∧ e ∣ 6) : e = 1 ∨ e = 2 ∨ e = 3 := by
  obtain ⟨pos, lt, dvd⟩ := h
  interval_cases e <;> revert dvd <;> decide

/-- Step 3: `c = q² - q + 1`. -/
lemma not_six (bounds : ∀ i, 0 < d i ∧ d i < 6 ∧ d i ∣ 6)
    (eq : q ^ 6 - 1 = (q - 1) + ∑ i, (q ^ 6 - 1) / (q ^ d i - 1)) : False := by
  have big : q - 1 < q ^ 2 - q + 1 := by
    have : q ^ 2 - q + 1 - (q - 1) = (q - 1) ^ 2 + 1 := by ring
    have := sq_nonneg (q - 1)
    omega
  have f : q ^ 4 + q ^ 2 + 1 = (q ^ 2 + q + 1) * (q ^ 2 - q + 1) := by ring
  have g : q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) := by ring
  refine common_factor hq big eq
    ⟨(q ^ 3 - 1) * (q + 1), by linear_combination (q ^ 3 - 1) * g⟩ fun i => ?_
  rcases divisors_six (bounds i) with e | e | e <;> rw [e]
  · rw [summand (s := (q + 1) * (q ^ 4 + q ^ 2 + 1)) hq (by norm_num) (by ring), f]
    exact (dvd_mul_left _ _).mul_left _
  · rw [summand (s := q ^ 4 + q ^ 2 + 1) hq (by norm_num) (by ring), f]
    exact dvd_mul_left _ _
  · rw [summand (s := q ^ 3 + 1) hq (by norm_num) (by ring), g]
    exact dvd_mul_left _ _

end Numbers

/-- Step 3 for `q = 2` alone: the summands `63`, `21`, `9` and the left side `63` are divisible
by `3`. -/
lemma not_six_two {r : ℕ} {d : Fin r → ℕ} (bounds : ∀ i, 0 < d i ∧ d i < 6 ∧ d i ∣ 6)
    (eq : (2 : ℤ) ^ 6 - 1 = (2 - 1) + ∑ i, ((2 : ℤ) ^ 6 - 1) / (2 ^ d i - 1)) : False := by
  refine common_factor (c := 3) (by norm_num) (by norm_num) eq (by norm_num) fun i => ?_
  rcases divisors_six (bounds i) with e | e | e <;> rw [e] <;> norm_num

/-- The remark: the common factors are values of cyclotomic polynomials. -/
lemma cyclotomic_values (q : ℤ) : (cyclotomic 2 ℤ).eval q = q + 1 ∧
    (cyclotomic 3 ℤ).eval q = q ^ 2 + q + 1 ∧ (cyclotomic 4 ℤ).eval q = q ^ 2 + 1 ∧
    (cyclotomic 6 ℤ).eval q = q ^ 2 - q + 1 := by
  have four : cyclotomic 4 ℤ = ∑ i ∈ Finset.range 2, (X ^ 2 ^ 1) ^ i :=
    cyclotomic_prime_pow_eq_geom_sum (p := 2) (n := 1) Nat.prime_two
  rw [cyclotomic_two, cyclotomic_three, cyclotomic_six, four]
  simp [Finset.sum_range_succ, add_comm]

/-- x.fld.power.small-dimensions.solution: let `D` be a finite division ring whose centre has `q`
elements, and let `D` have `q ^ n` elements. Then `n` is not `2`, `3`, `4` or `6`. -/
theorem small_dimensions (D : Type*) [DivisionRing D] [Finite D] (q n : ℕ)
    (hq : Nat.card (Subring.center D) = q) (hD : Nat.card D = q ^ n) :
    (n ≠ 2 ∧ n ≠ 3) ∧ n ≠ 4 ∧ n ≠ 6 := by
  have two : 1 < (q : ℤ) := by
    rw [← hq]; exact_mod_cast Finite.one_lt_card (α := Subring.center D)
  -- the class equation, which the problem quotes
  obtain ⟨r, -, d, -, -, -, -, -, -, bounds, -, -, eq, dvd⟩ :=
    Arche.Witt.wittClasses (R := D) zero_ne_one (fun x hx => IsUnit.mk0 x hx) (Subring.center D)
      (fun c => Subring.mem_center_iff.trans ⟨fun h r => (h r).symm, fun h r => (h r).symm⟩)
      (n := n) (by rw [hq, hD])
  rw [hq] at eq
  have all (i : Fin r) : 0 < d i ∧ d i < n ∧ d i ∣ n := ⟨(bounds i).1, (bounds i).2, dvd i⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rintro rfl
  · exact not_prime two Nat.prime_two all eq
  · exact not_prime two Nat.prime_three all eq
  · exact not_four two all eq
  · exact not_six two all eq

end Arche.Lessons.Next.N3Finite.SmallDimensions
