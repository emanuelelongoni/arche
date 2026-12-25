import Arche.Developments.OneProof.Room
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim14

/-!
Certificate for the claim `m14` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
problem "Who is important?".
-/

open Finset

variable {n : ℕ}

/-- The step. `t i` is the set of the pages to which page `i` points, so `d_i` is the number of its
elements. The text has `c = 0.85` and `b = 0.15`. -/
noncomputable def step (b c : ℝ) (t : Fin n → Finset (Fin n)) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  b / n + c * ∑ i with j ∈ t i, x i / #(t i)

/-- In the sum over all `j` each page `i` occurs `d_i` times. -/
theorem share {t : Fin n → Finset (Fin n)} (ht : ∀ i, (t i).Nonempty) (x : Fin n → ℝ) :
    ∑ j, ∑ i with j ∈ t i, x i / #(t i) = ∑ i, x i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have : (#(t i) : ℝ) ≠ 0 := by exact_mod_cast (ht i).card_pos.ne'
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- The factor of the step, for the sum of the differences as distance. -/
theorem factor {b c : ℝ} (hc : 0 ≤ c) {t : Fin n → Finset (Fin n)} (ht : ∀ i, (t i).Nonempty)
    (x x' : Fin n → ℝ) :
    ∑ j, |step b c t x j - step b c t x' j| ≤ c * ∑ j, |x j - x' j| := by
  rw [← share ht fun j => |x j - x' j|, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e : step b c t x j - step b c t x' j = c * ∑ i with j ∈ t i, (x i - x' i) / #(t i) := by
    simp only [step, sub_div, sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) hc
  rw [abs_div, Nat.abs_cast]

/-- The places of the walk from `x_j = 1/n` have the sum 1 and no negative entry. -/
theorem places (hn : 1 ≤ n) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (bc : b + c = 1)
    {t : Fin n → Finset (Fin n)} (ht : ∀ i, (t i).Nonempty) (k : ℕ) :
    ∑ j, (step b c t)^[k] (fun _ => 1 / n) j = 1 ∧
      ∀ j, 0 ≤ (step b c t)^[k] (fun _ => 1 / n) j := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  induction k with
  | zero =>
    refine ⟨?_, fun j => by simp⟩
    simp [n0]
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, fun j => ?_⟩
    · simp only [step]
      rw [sum_add_distrib, ← mul_sum, share ht, ih.1]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      linarith
    · have : 0 ≤ ∑ i with j ∈ t i, (step b c t)^[k] (fun _ => 1 / n) i / #(t i) :=
        sum_nonneg fun i _ => div_nonneg (ih.2 i) (by positivity)
      unfold step at this ⊢
      positivity

/-- Banach's theorem for the distance `∑ |x_j - x'_j|` on `ℝⁿ`. -/
theorem banach {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (T : (Fin n → ℝ) → Fin n → ℝ)
    (h : ∀ x x', ∑ j, |T x j - T x' j| ≤ q * ∑ j, |x j - x' j|) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧
      ∀ x k, ∑ j, |T^[k] x j - p j| ≤ (∑ j, |x j - T x j|) * q ^ k / (1 - q) := by
  let S (x : PiLp 1 fun _ : Fin n => ℝ) : PiLp 1 fun _ : Fin n => ℝ := WithLp.toLp 1 (T x.ofLp)
  obtain ⟨p, fix, uniq, err, -⟩ := Room.banach q0 q1 S fun x y => by
    simpa only [PiLp.dist_eq_of_L1, Real.dist_eq] using h x.ofLp y.ofLp
  refine ⟨p.ofLp, congrArg WithLp.ofLp fix, fun y hy =>
    congrArg WithLp.ofLp (uniq (WithLp.toLp 1 y) (congrArg (WithLp.toLp 1) hy)), fun x k => ?_⟩
  have it : S^[k] (WithLp.toLp 1 x) = WithLp.toLp 1 (T^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have := err (WithLp.toLp 1 x) k
  rw [it] at this
  simpa only [PiLp.dist_eq_of_L1, Real.dist_eq] using this

/-- The claim `m14`, for every number `n ≥ 1` of pages. -/
theorem certificate :
    (∀ (n : ℕ) (t : Fin n → Finset (Fin n)), 1 ≤ n → (∀ i, (t i).Nonempty) →
      -- the factor of the step
      (∀ x x' : Fin n → ℝ, ∑ j, |step 0.15 0.85 t x j - step 0.15 0.85 t x' j| ≤
        0.85 * ∑ j, |x j - x' j|) ∧
      -- the places of the walk from `x_j = 1/n`
      (∀ k, ∑ j, (step 0.15 0.85 t)^[k] (fun _ => 1 / n) j = 1 ∧
        ∀ j, 0 ≤ (step 0.15 0.85 t)^[k] (fun _ => 1 / n) j) ∧
      -- exactly one solution
      ∃ p : Fin n → ℝ, step 0.15 0.85 t p = p ∧ (∀ y, step 0.15 0.85 t y = y → y = p) ∧
        -- and from 59 steps on the error is less than 1/1000
        ∀ k ≥ 59, ∑ j, |(step 0.15 0.85 t)^[k] (fun _ => 1 / n) j - p j| < 1 / 1000) ∧
    -- two pages that point only to each other, with 1 and 0 in place of 0.85 and 0.15
    ((∀ x : Fin 2 → ℝ, step 0 1 ![{1}, {0}] x = x ↔ x 0 = x 1) ∧
      step 0 1 ![{1}, {0}] ![1, 0] = ![0, 1] ∧ step 0 1 ![{1}, {0}] ![0, 1] = ![1, 0]) := by
  constructor
  · intro n t hn ht
    have f := factor (b := 0.15) (c := 0.85) (by norm_num) ht
    have pl := places (b := 0.15) (c := 0.85) hn (by norm_num) (by norm_num) (by norm_num) ht
    refine ⟨f, pl, ?_⟩
    obtain ⟨p, fix, uniq, err⟩ := banach (by norm_num) (by norm_num) _ f
    refine ⟨p, fix, uniq, fun k hk => (err _ k).trans_lt ?_⟩
    -- the first step is at most 2 long
    have two : ∑ j, |(fun _ => 1 / n : Fin n → ℝ) j -
        step 0.15 0.85 t (fun _ => 1 / n) j| ≤ 2 := by
      have a := pl 0
      have b := pl 1
      simp only [Function.iterate_zero_apply, Function.iterate_one] at a b
      calc _ ≤ ∑ j, ((fun _ => 1 / n : Fin n → ℝ) j + step 0.15 0.85 t (fun _ => 1 / n) j) :=
            sum_le_sum fun j _ => abs_le.2 ⟨by linarith [a.2 j, b.2 j], by linarith [a.2 j, b.2 j]⟩
        _ = 2 := by rw [sum_add_distrib, a.1, b.1]; norm_num
    have pow : (0.85 : ℝ) ^ k ≤ 0.85 ^ 59 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have num : 2 * (0.85 : ℝ) ^ 59 / (1 - 0.85) < 1 / 1000 := by norm_num
    refine lt_of_le_of_lt ?_ num
    exact div_le_div_of_nonneg_right (mul_le_mul two pow (by positivity) (by norm_num))
      (by norm_num)
  · have e (x : Fin 2 → ℝ) : step 0 1 ![{1}, {0}] x = ![x 1, x 0] := by
      ext j
      fin_cases j <;> simp [step, sum_filter, Fin.sum_univ_two]
    refine ⟨fun x => ?_, by rw [e]; simp, by rw [e]; simp⟩
    rw [e]
    constructor
    · intro h
      simpa using (congrFun h 0).symm
    · intro h
      ext j
      fin_cases j <;> simp [h]

end Arche.Developments.OneProof.Claim14
