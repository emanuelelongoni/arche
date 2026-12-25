import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Rational polynomials with integer values

Certificates for `x.ring.free.integer-values.solution` and `ring.free.false-integral.witness`.
A sum over `k = 0, …, n` is a sum over `Finset.range (n + 1)` or over `Fin (n + 1)`.  Mathlib's
integer-valued polynomials and its `Ring.choose` are not used.
-/

namespace Arche.Lessons.First.W6Polynomials.IntegerValues

open Polynomial Finset

/-- A rational number that is an integer. -/
def IsInt (x : ℚ) : Prop := ∃ z : ℤ, x = z

/-- The binomial polynomial `X(X - 1)⋯(X - k + 1) / k!`. -/
noncomputable def binom (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ range k, (X - C (i : ℚ))

theorem binom_zero : binom 0 = 1 := by simp [binom]

theorem binom_eval (k : ℕ) (x : ℚ) :
    (binom k).eval x = (k.factorial : ℚ)⁻¹ * ∏ i ∈ range k, (x - i) := by
  simp [binom, eval_prod]

section StepOne

/-- For `m ≥ k` the value is the number of subsets with `k` elements of a set with `m` elements. -/
theorem value_large {k m : ℕ} (h : k ≤ m) :
    (binom k).eval (m : ℚ) = ((powersetCard k (range m)).card : ℚ) := by
  have h1 : ∏ i ∈ range k, ((m : ℚ) - i) = (m.descFactorial k : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub ((mem_range.1 hi).le.trans h)]
  have h2 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [binom_eval, h1, Nat.descFactorial_eq_factorial_mul_choose, card_powersetCard, card_range]
  push_cast
  field_simp

/-- For `0 ≤ m < k` one factor is `0`. -/
theorem value_small {k m : ℕ} (h : m < k) : (binom k).eval (m : ℚ) = 0 := by
  rw [binom_eval, prod_eq_zero (mem_range.2 h) (sub_self _), mul_zero]

/-- Reversing the sign of all `k` factors. -/
theorem value_reverse (k : ℕ) (x : ℚ) :
    (binom k).eval x = (-1) ^ k * (binom k).eval (k - x - 1) := by
  have h : ∏ i ∈ range k, (x - i) = (-1) ^ k * ∏ i ∈ range k, ((k : ℚ) - x - 1 - i) := by
    rw [← prod_range_reflect (fun i : ℕ => (k : ℚ) - x - 1 - i) k]
    conv_rhs => rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [binom_eval, binom_eval, h]
  ring

/-- Step 1, part (a). -/
theorem value_int (k : ℕ) (m : ℤ) : IsInt ((binom k).eval (m : ℚ)) := by
  have nonneg : ∀ n : ℕ, IsInt ((binom k).eval (n : ℚ)) := by
    intro n
    rcases le_or_gt k n with h | h
    · exact ⟨(powersetCard k (range n)).card, by rw [value_large h]; simp⟩
    · exact ⟨0, by rw [value_small h]; simp⟩
  rcases le_or_gt 0 m with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using nonneg n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - m - 1 by omega)
    obtain ⟨z, hz⟩ := nonneg n
    refine ⟨(-1) ^ k * z, ?_⟩
    have e : (k : ℚ) - m - 1 = n := by exact_mod_cast hn
    rw [value_reverse, e, hz]
    push_cast
    ring

end StepOne

section StepTwo

theorem natDegree_binom (k : ℕ) : (binom k).natDegree = k := by
  have h2 : (k.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)
  rw [binom, natDegree_C_mul h2, natDegree_finsetProd_X_sub_C_eq_card, card_range]

theorem coeff_binom (k : ℕ) : (binom k).coeff k = (k.factorial : ℚ)⁻¹ := by
  have hm : (∏ i ∈ range k, (X - C (i : ℚ))).Monic := monic_prod_X_sub_C _ _
  have hd : (∏ i ∈ range k, (X - C (i : ℚ))).natDegree = k := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have h := hm.coeff_natDegree
  rw [hd] at h
  rw [binom, coeff_C_mul, h, mul_one]

/-- The sum of the multiples of the first `n` binomial polynomials. -/
noncomputable def comb (c : ℕ → ℚ) (n : ℕ) : ℚ[X] := ∑ k ∈ range n, C (c k) * binom k

/-- The coefficient of `X ^ n` comes from the last term alone. -/
theorem coeff_comb (c : ℕ → ℚ) (n : ℕ) :
    (comb c (n + 1)).coeff n = c n * (n.factorial : ℚ)⁻¹ := by
  rw [comb, sum_range_succ, coeff_add, coeff_C_mul, coeff_binom, finsetSum_coeff,
    sum_eq_zero, zero_add]
  intro k hk
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
  rw [natDegree_binom]
  exact mem_range.1 hk

/-- Step 2, existence: take `n!` times the coefficient of `X ^ n`, subtract and continue. -/
theorem exists_comb (n : ℕ) (f : ℚ[X]) (hf : f.degree ≤ n) : ∃ c, f = comb c (n + 1) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [comb, sum_range_one, binom_zero, mul_one]
    exact eq_C_of_degree_le_zero (by simpa using hf)
  | succ n ih =>
    have h2 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
    set a : ℚ := (n + 1).factorial * f.coeff (n + 1) with ha
    have hd : (f - C a * binom (n + 1)).degree ≤ n := by
      rw [degree_le_iff_coeff_zero]
      intro m hm
      have hm : n < m := by exact_mod_cast hm
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (n + 1) m with h | h
      · rw [coeff_eq_zero_of_degree_lt (hf.trans_lt (by exact_mod_cast h)),
          coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_binom]), mul_zero, sub_zero]
      · obtain rfl : m = n + 1 := by omega
        rw [coeff_binom, ha]
        field_simp
        ring
    obtain ⟨c, hc⟩ := ih _ hd
    refine ⟨fun k => if k = n + 1 then a else c k, ?_⟩
    rw [comb, sum_range_succ, ite_eq_left rfl, ← sub_eq_iff_eq_add, hc, comb]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (mem_range.1 hk).ne]

/-- Step 2, uniqueness: `c n` is read off the coefficient of `X ^ n`, then continue. -/
theorem comb_unique (n : ℕ) {c d : ℕ → ℚ} (h : comb c n = comb d n) :
    ∀ k < n, c k = d k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h2 : (n.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)
    have hn : c n = d n := by
      have := congrArg (fun p : ℚ[X] => p.coeff n) h
      simp only [coeff_comb] at this
      exact mul_right_cancel₀ h2 this
    have h' : comb c n = comb d n := by
      rw [comb, comb, sum_range_succ, sum_range_succ, hn] at h
      exact add_right_cancel h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact ih h' k h
    · exact hn

end StepTwo

section StepThree

/-- The value at `j ≤ n`: the terms after `j` vanish, and the term `j` is `c j`. -/
theorem eval_comb (c : ℕ → ℚ) {n j : ℕ} (hj : j ≤ n) :
    (comb c (n + 1)).eval (j : ℚ) = c j + ∑ k ∈ range j, c k * (binom k).eval (j : ℚ) := by
  have h1 : (binom j).eval (j : ℚ) = 1 := by
    rw [value_large le_rfl, card_powersetCard, card_range, Nat.choose_self, Nat.cast_one]
  have h2 : ∑ k ∈ range (j + 1), c k * (binom k).eval (j : ℚ)
      = ∑ k ∈ range (n + 1), c k * (binom k).eval (j : ℚ) := by
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [value_small (by simpa using hk), mul_zero]
  rw [comb, eval_finsetSum]
  simp only [eval_mul, eval_C]
  rw [← h2, sum_range_succ, h1, mul_one, add_comm]

theorem IsInt.sum {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ k ∈ s, IsInt (f k)) :
    IsInt (∑ k ∈ s, f k) := by
  choose! z hz using h
  exact ⟨∑ k ∈ s, z k, by push_cast; exact sum_congr rfl hz⟩

theorem IsInt.mul {x y : ℚ} : IsInt x → IsInt y → IsInt (x * y) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a * b, by push_cast; rfl⟩

/-- Step 3. The coefficients are integers, one after the other. -/
theorem coeff_int {c : ℕ → ℚ} {n : ℕ}
    (h : ∀ j ≤ n, IsInt ((comb c (n + 1)).eval (j : ℚ))) : ∀ j ≤ n, IsInt (c j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    obtain ⟨a, ha⟩ := h j hj
    obtain ⟨b, hb⟩ : IsInt (∑ k ∈ range j, c k * (binom k).eval (j : ℚ)) :=
      IsInt.sum fun k hk => (ih k (mem_range.1 hk) (by have := mem_range.1 hk; omega)).mul
        (by simpa using value_int k j)
    rw [eval_comb c hj, hb] at ha
    exact ⟨a - b, by push_cast; linarith⟩

/-- Part (b). -/
theorem integer_combination (n : ℕ) (f : ℚ[X]) (hf : f.degree ≤ n)
    (h : ∀ j : ℕ, j ≤ n → IsInt (f.eval (j : ℚ))) :
    ∃! c : Fin (n + 1) → ℤ, f = ∑ k, C (c k : ℚ) * binom k := by
  have key : ∀ d : Fin (n + 1) → ℤ, ∑ k, C (d k : ℚ) * binom k
      = comb (fun k => if hk : k < n + 1 then (d ⟨k, hk⟩ : ℚ) else 0) (n + 1) := by
    intro d
    rw [comb, ← Fin.sum_univ_eq_sum_range
      (fun k => C (if hk : k < n + 1 then (d ⟨k, hk⟩ : ℚ) else 0) * binom k)]
    exact Fintype.sum_congr _ _ fun k => by rw [dite_eq_left k.2]
  obtain ⟨c, rfl⟩ := exists_comb n f hf
  have hc := coeff_int h
  choose! z hz using hc
  refine ⟨fun k => z k, ?_, ?_⟩
  · beta_reduce
    rw [comb, ← Fin.sum_univ_eq_sum_range (fun k => C (c k) * binom k)]
    exact Fintype.sum_congr _ _ fun k => by rw [hz k (by omega)]
  · intro d hd
    rw [key] at hd
    funext k
    have := comb_unique (n + 1) hd k k.2
    simp only [k.2, dite_eq_left, Fin.eta] at this
    rw [hz k (by omega)] at this
    exact_mod_cast this.symm

/-- Integer multiples of the binomial polynomials have integer values, by Step 1. -/
theorem value_of_combination {n : ℕ} {f : ℚ[X]} (c : Fin (n + 1) → ℤ)
    (hf : f = ∑ k, C (c k : ℚ) * binom k) (m : ℤ) : IsInt (f.eval (m : ℚ)) := by
  choose z hz using fun k => value_int k m
  refine ⟨∑ k, c k * z k, ?_⟩
  rw [hf, eval_finsetSum]
  push_cast
  exact Fintype.sum_congr _ _ fun k => by rw [eval_mul, eval_C, hz]

/-- Step 4, part (c): shift the polynomial to the points `0, …, n`. -/
theorem consecutive (n : ℕ) (f : ℚ[X]) (hf : f.degree ≤ n) (a : ℤ)
    (h : ∀ j : ℕ, j ≤ n → IsInt (f.eval ((a + j : ℤ) : ℚ))) (m : ℤ) :
    IsInt (f.eval (m : ℚ)) := by
  have hg : (f.comp (X + C (a : ℚ))).degree ≤ n := by
    rw [← natDegree_le_iff_degree_le] at hf ⊢
    rwa [natDegree_comp, natDegree_X_add_C, mul_one]
  obtain ⟨c, hc, -⟩ := integer_combination n _ hg fun j hj => by
    have := h j hj
    push_cast at this
    simpa [add_comm] using this
  have := value_of_combination c hc (m - a)
  simpa using this

/-- `x.ring.free.integer-values.solution`. Parts (a), (b) and (c). -/
theorem integer_values :
    (∀ (k : ℕ) (m : ℤ), IsInt ((binom k).eval (m : ℚ))) ∧
    (∀ (n : ℕ) (f : ℚ[X]), f.degree ≤ n → (∀ j : ℕ, j ≤ n → IsInt (f.eval (j : ℚ))) →
      ∃! c : Fin (n + 1) → ℤ, f = ∑ k, C (c k : ℚ) * binom k) ∧
    ∀ (n : ℕ) (f : ℚ[X]), f.degree ≤ n → ∀ a : ℤ,
      (∀ j : ℕ, j ≤ n → IsInt (f.eval ((a + j : ℤ) : ℚ))) → ∀ m : ℤ, IsInt (f.eval (m : ℚ)) :=
  ⟨value_int, integer_combination, consecutive⟩

end StepThree

section FalseIntegral

/-- The polynomial `½X(X - 1)`. -/
noncomputable def half : ℚ[X] := C (1 / 2) * X * (X - 1)

theorem half_eq : half = C (1 / 2) * X ^ 2 - C (1 / 2) * X := by rw [half]; ring

theorem half_eval (x : ℚ) : half.eval x = x * (x - 1) / 2 := by
  simp [half]; ring

/-- One of `m` and `m - 1` is even. -/
theorem half_int (m : ℤ) : IsInt (half.eval (m : ℚ)) := by
  rw [half_eval]
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨k * (2 * k - 1), by push_cast; ring⟩
  · exact ⟨(2 * k + 1) * k, by push_cast; ring⟩

theorem not_int_half : ¬ IsInt (1 / 2) := by
  rintro ⟨z, hz⟩
  have : (1 : ℚ) = 2 * z := by linarith
  have : (1 : ℤ) = 2 * z := by exact_mod_cast this
  omega

theorem half_coeff : half.coeff 2 = 1 / 2 ∧ half.coeff 1 = -(1 / 2) := by
  rw [half_eq]
  constructor <;> simp [coeff_X_pow]

/-- Pairs in a set with `m` elements. -/
theorem half_pairs {α : Type*} (s : Finset α) :
    half.eval (s.card : ℚ) = ((powersetCard 2 s).card : ℚ) := by
  rw [half_eval, card_powersetCard, Nat.cast_choose_two]

/-- The refuted claim. -/
def Claim : Prop :=
  ∀ f : ℚ[X], (∀ m : ℤ, IsInt (f.eval (m : ℚ))) → ∀ i, IsInt (f.coeff i)

/-- `ring.free.false-integral.witness`. The polynomial, its values, its coefficients and the failure
of the claim; the values at more points than the degree fix a polynomial, and the formula of Lagrange
computes it by dividing by the differences `a - b`; the polynomials with integer values are the sums of
integer multiples of the binomial polynomials. -/
theorem false_integral :
    (half = C (1 / 2) * X ^ 2 - C (1 / 2) * X ∧
      (∀ m : ℤ, half.eval (m : ℚ) = m * (m - 1) / 2 ∧ IsInt (half.eval (m : ℚ))) ∧
      (∀ s : Finset ℕ, half.eval (s.card : ℚ) = ((powersetCard 2 s).card : ℚ)) ∧
      ¬ IsInt (half.coeff 2) ∧ ¬ IsInt (half.coeff 1) ∧ ¬ Claim) ∧
    ((∀ (s : Finset ℚ) (f g : ℚ[X]), f.degree < s.card → g.degree < s.card →
        (∀ a ∈ s, f.eval a = g.eval a) → f = g) ∧
      ∀ (s : Finset ℚ) (f : ℚ[X]), f.degree < s.card →
        f = ∑ a ∈ s, C (f.eval a) * ∏ b ∈ s.erase a, (C (a - b)⁻¹ * (X - C b))) ∧
    ∀ f : ℚ[X], (∀ m : ℤ, IsInt (f.eval (m : ℚ))) ↔
      ∃ (n : ℕ) (c : Fin (n + 1) → ℤ), f = ∑ k, C (c k : ℚ) * binom k := by
  have h2 : ¬ IsInt (half.coeff 2) := by rw [half_coeff.1]; exact not_int_half
  have h1 : ¬ IsInt (half.coeff 1) := by
    rw [half_coeff.2]
    rintro ⟨z, hz⟩
    exact not_int_half ⟨-z, by push_cast; linarith⟩
  refine ⟨⟨half_eq, fun m => ⟨half_eval _, half_int m⟩, half_pairs, h2, h1,
    fun H => h2 (H half half_int 2)⟩, ⟨fun s f g hf hg h => ?_, fun s f hf => ?_⟩, fun f => ?_⟩
  · exact eq_of_degrees_lt_of_eval_finset_eq s hf hg h
  · have := Lagrange.eq_interpolate (v := id) (s := s) Function.injective_id.injOn hf
    rw [Lagrange.interpolate_apply] at this
    simpa only [Lagrange.basis, Lagrange.basisDivisor, id] using this
  · constructor
    · intro h
      obtain ⟨c, hc, -⟩ := integer_combination f.natDegree f degree_le_natDegree
        fun j _ => by simpa using h j
      exact ⟨_, c, hc⟩
    · rintro ⟨n, c, hc⟩ m
      exact value_of_combination c hc m

end FalseIntegral

end Arche.Lessons.First.W6Polynomials.IntegerValues
