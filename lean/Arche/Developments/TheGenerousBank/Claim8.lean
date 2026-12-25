import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Finset Nat

namespace Arche.Developments.TheGenerousBank.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.series.e.the-generous-bank`, stated in the problem
"The way back".
-/

/-- The inequality `1 + x ≤ e^x` with its case of equality. -/
def Tangent : Prop := ∀ x : ℝ, 1 + x ≤ Real.exp x ∧ (1 + x = Real.exp x → x = 0)

/-- What the first two questions of the problem say, for all positive numbers `a 0, ..., a (n-1)`
with the mean `A`. -/
def WayBack : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → ∀ A : ℝ, A = (∑ i, a i) / n →
    -- the inequality for each number, and the sum of the exponents
    (∀ i, a i / A ≤ Real.exp (a i / A - 1)) ∧ ∑ i, (a i / A - 1) = 0 ∧
    -- both sides after the multiplication
    ∏ i, a i / A = (∏ i, a i) / A ^ n ∧ ∏ i, Real.exp (a i / A - 1) = 1 ∧
    -- the inequality of the means and its case of equality
    ∏ i, a i ≤ A ^ n ∧ (∏ i, a i = A ^ n ↔ ∀ i, a i = A)

/-- The argument of the text: the inequality of the means from `1 + x ≤ e^x`, and from nothing else
about the means. -/
lemma wayBack_of_tangent (h : Tangent) : WayBack := by
  intro n hn a ha A hA
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have A0 : 0 < A := hA ▸ div_pos (sum_pos (fun i _ => ha i) univ_nonempty) n0
  have each (i) : a i / A ≤ Real.exp (a i / A - 1) := by simpa using (h (a i / A - 1)).1
  have sum : ∑ i, (a i / A - 1) = 0 := by
    have e : ∑ i, a i = A * n := by rw [hA]; field_simp
    rw [sum_sub_distrib, ← sum_div, e]
    simp
    field_simp
    simp
  have left : ∏ i, a i / A = (∏ i, a i) / A ^ n := by simp [prod_div_distrib]
  have right : ∏ i, Real.exp (a i / A - 1) = 1 := by rw [← Real.exp_sum, sum, Real.exp_zero]
  have pos (i) : 0 < a i / A := div_pos (ha i) A0
  refine ⟨each, sum, left, right, ?_, ?_, ?_⟩
  · have := prod_le_prod₀ (s := univ) (fun i _ => (pos i).le) fun i _ => each i
    rwa [left, right, div_le_one (by positivity)] at this
  · intro eq i
    by_contra hi
    have lt : a i / A < Real.exp (a i / A - 1) := by
      refine lt_of_le_of_ne (each i) fun e => hi ?_
      have := (h (a i / A - 1)).2 (by rw [← e]; ring)
      rwa [sub_eq_zero, div_eq_one_iff_eq A0.ne'] at this
    have := prod_lt_prod₀ (s := univ) (fun i _ => pos i) (fun i _ => each i) ⟨i, mem_univ i, lt⟩
    rw [left, right, eq, div_self (by positivity)] at this
    exact lt_irrefl _ this
  · intro eq
    simp [eq]

/-- The series of `e^x`. -/
lemma hasSum_exp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k !) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

/-- No term of the series of `e^t` is larger than the term of the geometric series. -/
lemma term_le {t : ℝ} (h0 : 0 < t) (k : ℕ) : t ^ k / k ! ≤ t ^ k :=
  div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero)

/-- The comparison of the text: term by term with the geometric series, and strictly in the term
with `k = 2`. -/
lemma exp_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : Real.exp t < 1 / (1 - t) := by
  rw [one_div]
  refine hasSum_lt (i := 2) (term_le h0) ?_ (hasSum_exp t) (hasSum_geometric_of_lt_one h0.le h1)
  exact div_lt_self (by positivity) (by norm_num [Nat.factorial])

/-- The inequality of `exp_lt`, turned over. -/
lemma one_sub_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 1 - t < Real.exp (-t) := by
  have h := one_div_lt_one_div_of_lt (Real.exp_pos t) (exp_lt h0 h1)
  rwa [one_div_one_div, one_div, ← Real.exp_neg] at h

/-- The claim `m8`. -/
theorem certificate :
    -- the inequality of the means follows from `1 + x ≤ e^x`; both hold
    (Tangent → WayBack) ∧ Tangent ∧ WayBack ∧
    -- for `x ≥ 0` the first two terms of the series are `1 + x` and the others are not negative,
    -- so `1 + x ≤ e^x`
    (∀ x : ℝ, 0 ≤ x → HasSum (fun k : ℕ => x ^ k / k !) (Real.exp x) ∧
      ∑ k ∈ range 2, x ^ k / k ! = 1 + x ∧ (∀ k : ℕ, 0 ≤ x ^ k / k !) ∧
      1 + x ≤ Real.exp x) ∧
    -- for `0 < t < 1` the series of `e^t` is compared term by term with the geometric one, so
    -- `e^t < 1/(1 - t)`, and turned over `1 - t < e^(-t)`
    (∀ t : ℝ, 0 < t → t < 1 → HasSum (fun k : ℕ => t ^ k / k !) (Real.exp t) ∧
      HasSum (fun k : ℕ => t ^ k) (1 / (1 - t)) ∧ (∀ k : ℕ, t ^ k / k ! ≤ t ^ k) ∧
      Real.exp t < 1 / (1 - t) ∧ 1 - t < Real.exp (-t)) := by
  have t : Tangent := fun x => ⟨by linarith [Real.add_one_le_exp x], fun h => by
    by_contra hx
    linarith [Real.add_one_lt_exp hx]⟩
  refine ⟨wayBack_of_tangent, t, wayBack_of_tangent t, fun x hx => ?_, fun t h0 h1 =>
    ⟨hasSum_exp t, one_div (1 - t) ▸ hasSum_geometric_of_lt_one h0.le h1, term_le h0,
      exp_lt h0 h1, one_sub_lt h0 h1⟩⟩
  have two : ∑ k ∈ range 2, x ^ k / (k ! : ℝ) = 1 + x := by simp [sum_range_succ]
  have nn (k : ℕ) : 0 ≤ x ^ k / (k ! : ℝ) := by positivity
  exact ⟨hasSum_exp x, two, nn, two ▸ sum_le_hasSum _ (fun k _ => nn k) (hasSum_exp x)⟩

end Arche.Developments.TheGenerousBank.Claim8
