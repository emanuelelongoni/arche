import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Notation for the files on the large sieve: the exponential `e`, the trigonometric sum over an
interval of `N` integers, and points whose differences have distance at least `δ` from the
integers. -/

namespace Arche.Lessons.SieveMethods.Shared
open Finset

/-- `e x = exp (2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- `S(t) = ∑ a n * e (n t)` over the integers `M < n ≤ M + N`. -/
noncomputable def trig (M : ℤ) (N : ℕ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc M (M + N), a n * e (n * t)

/-- The distance of `α r - α t` from the nearest integer is at least `δ` for `r ≠ t`. -/
def Separated {ι : Type*} (s : Finset ι) (α : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |α r - α t - round (α r - α t)|

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e k = 1 := by
  rw [e, Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  rw [e, e, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  rw [e, e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma hasDerivAt_e (c t : ℝ) :
    HasDerivAt (fun t : ℝ => e (c * t)) ((2 * Real.pi * c : ℝ) * Complex.I * e (c * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * (c * t) : ℝ) : ℂ) * Complex.I)
      ((2 * Real.pi * c : ℝ) * Complex.I) t := by
    have : HasDerivAt (fun t : ℝ => 2 * Real.pi * (c * t)) (2 * Real.pi * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_mul (2 * Real.pi)
    exact this.ofReal_comp.mul_const _
  exact h1.cexp.congr_deriv (mul_comm _ _)

@[fun_prop] lemma continuous_e : Continuous e := by unfold e; fun_prop

@[fun_prop] lemma continuous_trig (M : ℤ) (N : ℕ) (a : ℤ → ℂ) : Continuous (trig M N a) := by
  unfold trig; fun_prop

/-- The mean of `e (k t)` over a period. -/
lemma integral_e (k : ℤ) : ∫ t in (0:ℝ)..1, e (k * t) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · have hc : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have : (k:ℝ) ≠ 0 := by exact_mod_cast h
      exact_mod_cast (by positivity : 2 * Real.pi * (k:ℝ) ≠ 0)
    have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
        (fun t : ℝ => e (k * t) / (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)) (e (k * t)) t := by
      intro t _
      have := (hasDerivAt_e k t).div_const (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I)
      rwa [mul_div_cancel_left₀ _ hc] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_one, mul_zero, e_int, e_zero, sub_self]

/-- Expand the square of a finite sum of exponentials. -/
lemma norm_sq_sum {ι : Type*} (s : Finset ι) (b : ι → ℂ) (x : ι → ℝ) :
    ((‖∑ i ∈ s, b i * e (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, b i * (starRingEnd ℂ) (b j) * e (x i - x j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_e, sub_eq_add_neg, e_add]; ring

end Arche.Lessons.SieveMethods.Shared
