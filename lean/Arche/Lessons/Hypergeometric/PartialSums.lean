import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Gosper

namespace Arche.Lessons.Hypergeometric.PartialSums
open Finset Polynomial Filter Defs Gosper
noncomputable section

/-! ### Step 1: the central binomial coefficients -/

/-- The term `4^(-k) C(2k,k)`. -/
def t (k : ℕ) : ℚ := (2 * k).choose k / 4 ^ k

/-- The quotient of neighbouring terms is `(k + 1/2)/(k + 1)`. -/
lemma t_step (k : ℕ) : ((k : ℚ) + 1) * t (k + 1) = (k + 1 / 2) * t k := by
  have h := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at h
  have h' : ((k : ℚ) + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    exact_mod_cast h
  rw [t, t, pow_succ]
  field_simp
  linear_combination 2 * h'

/-- With `a = x + 1/2`, `b = x + 1`, `c = 1` the constant `f = 2` solves Gosper's equation, and
`b(x-1) f / c = 2x`. -/
lemma equation_a : (X + C (1 / 2 : ℚ)) * taylor 1 (C 2) - taylor (-1) (X + 1) * C 2 = 1 ∧
    taylor (-1) (X + 1 : ℚ[X]) * C 2 = 2 * X := by
  have b : taylor (-1) (X + 1 : ℚ[X]) = X := by simp [taylor_apply]
  have h : (C (1 / 2 : ℚ)) * C 2 = 1 := by rw [← C_mul]; norm_num
  rw [b, taylor_C]
  exact ⟨by linear_combination h, by rw [show (C 2 : ℚ[X]) = 2 from rfl]; ring⟩

/-- `s(k) = 2k t(k)` has the difference `t(k)`, for all `k ≥ 0`. -/
lemma difference_a (k : ℕ) :
    2 * ((k + 1 : ℕ) : ℚ) * t (k + 1) - 2 * (k : ℚ) * t k = t k := by
  push_cast; linear_combination 2 * t_step k

theorem formula (n : ℕ) :
    ∑ k ∈ range (n + 1), t k = (2 * n + 1) / 4 ^ n * (2 * n).choose n := by
  have h := sum_range_sub (fun k : ℕ => 2 * (k : ℚ) * t k) (n + 1)
  rw [sum_congr rfl fun k _ => difference_a k] at h
  rw [h]
  have : 2 * ((n + 1 : ℕ) : ℚ) * t (n + 1) = (2 * n + 1) * t n := by
    push_cast; linear_combination 2 * t_step n
  rw [this, t]; simp; ring

/-! ### The negative results -/

variable {K : Type*} [Field K] [CharZero K]

/-- With `t` also `k ↦ t(k-1)` is a hypergeometric term. -/
lemma back {t : ℕ → K} (h : IsTerm t) : IsTerm fun k => t (k - 1) := by
  obtain ⟨h0, r, hr⟩ := h
  obtain ⟨p, q, hq, rfl⟩ := exists_quot r
  set r' : RatFunc K := Defs.em (taylor (-1) p) / Defs.em (taylor (-1) q) with hr'
  have s : shift r' = Defs.em p / Defs.em q := by
    rw [hr', map_div₀, shift_em, shift_em, taylor_taylor, taylor_taylor, add_neg_cancel,
      taylor_zero, taylor_zero]
  refine ⟨(tendsto_sub_atTop_nat 1).eventually h0, r', ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (hr.and (val_shift r')),
    eventually_ge_atTop 1] with k h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h3⟩ := h1
  simp only [Nat.add_sub_cancel] at *
  rw [h1, ← s, h3]

omit [CharZero K] in
lemma b_back : taylor (-1) (X + 1 : K[X]) = X := by simp [taylor_apply]

omit [CharZero K] in
/-- `a` and `x + 1 + h` are coprime if `x + 1 + h ± a` is a constant other than 0. -/
lemma coprime_of {a : K[X]} {e : K} (he : e ≠ 0) (σ : K[X]) (h : ℕ)
    (eq : (X + 1 + C (h : K)) + σ * a = C e) : IsCoprime a (taylor (h : K) (X + 1)) := by
  have b : taylor (h : K) (X + 1 : K[X]) = X + 1 + C (h : K) := by simp [taylor_apply]; ring
  have u : (C e⁻¹ : K[X]) * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ he, C_1]
  rw [b]
  exact ⟨C e⁻¹ * σ, C e⁻¹, by linear_combination C e⁻¹ * eq + u⟩

/-- Gosper's theorem for a term with the quotient `a(k)/(k+1)`. -/
lemma gosper_equation {a : K[X]} (a0 : a ≠ 0) (cop : ∀ h : ℕ, IsCoprime a (taylor (h : K) (X + 1)))
    {t s : ℕ → K} (ht : ∀ᶠ k in atTop, t k ≠ 0)
    (hr : ∀ᶠ k : ℕ in atTop, t (k + 1) = a.eval (k : K) / (k + 1) * t k)
    (hs : IsTerm s) (hd : ∀ᶠ k in atTop, s (k + 1) - s k = t k) :
    ∃ f : K[X], a * taylor 1 f - X * f = 1 := by
  have b0 : (X + 1 : K[X]) ≠ 0 := by simpa using X_add_C_ne_zero (1 : K)
  have F : Form (Defs.em a / Defs.em (X + 1)) a (X + 1) 1 := ⟨a0, b0, one_ne_zero, by simp, cop⟩
  have hr' : ∀ᶠ k : ℕ in atTop, t (k + 1) = Defs.val (Defs.em a / Defs.em (X + 1)) (k : K) * t k := by
    filter_upwards [hr, val_quot a b0] with k h1 h2
    rw [h1, h2]; simp
  obtain ⟨R, hR, _⟩ := solution_of_term ht hr' hs hd
  obtain ⟨f, hf, _⟩ := (solutions F R).mp hR
  exact ⟨f, by rwa [b_back] at hf⟩

/-- Step 2. The harmonic numbers. -/
theorem harmonic : ¬IsTerm fun n : ℕ => ∑ i ∈ range n, 1 / ((i : K) + 1) := by
  intro h
  obtain ⟨f, hf⟩ := gosper_equation (a := (X : K[X])) (t := fun k => 1 / (k : K)) X_ne_zero
    (fun h => coprime_of (e := (h : K) + 1) (by exact_mod_cast h.succ_ne_zero) (-1) h
      (by simp; ring))
    (by filter_upwards [eventually_gt_atTop 0] with k hk
        exact one_div_ne_zero (by exact_mod_cast hk.ne'))
    (by filter_upwards [eventually_gt_atTop 0] with k hk
        have h1 : (k : K) ≠ 0 := by exact_mod_cast hk.ne'
        push_cast; simp; field_simp)
    (back h)
    (by filter_upwards [eventually_gt_atTop 0] with k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ]; push_cast; ring)
  -- the value at 0
  have := congrArg (Polynomial.eval 0) hf
  simp at this

/-- `C(ν,k) = ν(ν-1)⋯(ν-k+1)/k!`. -/
def binom (ν : K) (k : ℕ) : K := (∏ i ∈ range k, (ν - i)) / k.factorial

/-- Step 3. The binomial coefficients with a fixed upper number that is not an integer. -/
theorem fixed_upper {ν : K} (hν : ∀ m : ℤ, ν ≠ m) :
    ¬IsTerm fun n : ℕ => ∑ k ∈ range (n + 1), binom ν k := by
  intro h
  have a1 : (C ν - X : K[X]) = -(X - C ν) := by ring
  have a0 : (C ν - X : K[X]) ≠ 0 := by rw [a1]; exact neg_ne_zero.mpr (X_sub_C_ne_zero ν)
  obtain ⟨f, hf⟩ := gosper_equation (a := C ν - X) (t := binom ν) a0
    (fun h => coprime_of (e := ν + 1 + h) (by
        intro e
        refine hν (-(1 + h)) ?_
        push_cast; linear_combination e) 1 h (by simp; ring))
    (Eventually.of_forall fun k => by
      refine div_ne_zero (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_)
        (by exact_mod_cast k.factorial_ne_zero)
      exact_mod_cast hν i)
    (Eventually.of_forall fun k => by
      have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h2 : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      rw [binom, binom, prod_range_succ, Nat.factorial_succ]
      push_cast; simp only [eval_sub, eval_C, eval_X]; field_simp)
    (back h)
    (by filter_upwards [eventually_gt_atTop 0] with k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ _ (j + 1)]; ring)
  -- the leading coefficients are -1 and 1, so the degree of `f` would be `0 - 1`
  have lead : (C ν - X : K[X]).leadingCoeff = -1 := by
    rw [a1, leadingCoeff_neg, leadingCoeff_X_sub_C]
  have two : (-1 : K) ≠ 1 := by
    intro e
    have : (2 : K) = 0 := by linear_combination -e
    exact two_ne_zero this
  have deg := (degrees a0 X_ne_zero one_ne_zero hf).1 (Or.inr (by rw [lead, leadingCoeff_X]; exact two))
  rw [natDegree_one, natDegree_X] at deg
  have : (1 : ℤ) ≤ (max (C ν - X : K[X]).natDegree 1 : ℕ) := by exact_mod_cast le_max_right _ _
  omega

/-- x.comb.hypergeometric.partial-sums.solution: (a), and (b), (c) over every field of
characteristic 0; for `ℂ` this is the statement of the problem. -/
theorem certificate (K : Type*) [Field K] [CharZero K] :
    (∀ n : ℕ, ∑ k ∈ range (n + 1), 1 / 4 ^ k * ((2 * k).choose k : ℚ) =
      (2 * n + 1) / 4 ^ n * (2 * n).choose n) ∧
    (¬IsTerm fun n : ℕ => ∑ i ∈ range n, 1 / ((i : K) + 1)) ∧
    ∀ ν : K, (∀ m : ℤ, ν ≠ m) →
      ¬IsTerm fun n : ℕ => ∑ k ∈ range (n + 1), (∏ i ∈ range k, (ν - i)) / (k.factorial : K) := by
  refine ⟨fun n => ?_, harmonic, fun ν hν => fixed_upper hν⟩
  rw [← formula n]
  exact sum_congr rfl fun k _ => by rw [t]; ring

end
end Arche.Lessons.Hypergeometric.PartialSums
