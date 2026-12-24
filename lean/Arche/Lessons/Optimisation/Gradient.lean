import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.Gradient
open Arche.Lessons.Optimisation.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {G : E → E} {L m : ℝ}

variable {x : ℕ → E} {a : E}

lemma distance (h : COne f G) (hs : Smooth G L) (hc : Conv f)
    (step : ∀ i, x (i+1) = x i - (1/L) • G (x i)) (i : ℕ) (u : E) :
    f (x (i+1)) - f u ≤ L/2*(‖x i-u‖^2 - ‖x (i+1)-u‖^2) := by
  have hl := hs.1
  have b := support h hc (x i) u
  rw [← neg_sub (x i) u, inner_neg_right] at b
  have d := descent h hs (x i)
  rw [← step] at d
  calc
    _ ≤ ⟪G (x i), x i-u⟫ - 1/(2*L)*‖G (x i)‖^2 := by linarith
    _ = _ := by
      rw [step, sub_right_comm (x i) _ u, norm_sub_sq_real (x i-u),
        real_inner_smul_right, real_inner_comm _ (G (x i)), norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
      ring

/-- ana.optimisation.gradient.proof (a), summing the distance decreases. -/
theorem slow (h : COne f G) (hs : Smooth G L) (hc : Conv f)
    (step : ∀ i, x (i+1) = x i - (1/L) • G (x i)) (a : E) (k : ℕ) (hk : 1 ≤ k) :
    f (x k)-f a ≤ L*‖x 0-a‖^2/(2*k) := by
  have hl := hs.1
  have dec : Antitone (fun i => f (x i)) := by
    apply antitone_nat_of_succ_le
    intro i
    change f (x (i+1)) ≤ f (x i)
    rw [step]
    exact (descent h hs _).trans (sub_le_self _ (by positivity))
  have total : ∀ n : ℕ, (∑ i ∈ Finset.range n, (f (x (i+1))-f a)) ≤
      L/2*(‖x 0-a‖^2 - ‖x n-a‖^2) := by
    intro n
    induction n with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      linarith [distance h hs hc step i a]
  have low : (k : ℝ)*(f (x k)-f a) ≤ ∑ i ∈ Finset.range k, (f (x (i+1))-f a) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range k) (fun i hi =>
      sub_le_sub (show f (x k) ≤ f (x (i+1)) from dec (Finset.mem_range.mp hi)) (le_refl (f a)))
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [le_div_iff₀ (by positivity)]
  linarith [total k, show 0 ≤ L*‖x k-a‖^2 by positivity]

/-- ana.optimisation.gradient.proof (b), iterating the gap inequality. -/
theorem fast (h : COne f G) (hs : Smooth G L) (hm : 0 < m) (hc : Strong f m)
    (ha : ∀ y, f a ≤ f y) (step : ∀ i, x (i+1) = x i - (1/L) • G (x i)) (k : ℕ) :
    f (x k)-f a ≤ (1-m/L)^k*(f (x 0)-f a) := by
  have hl := hs.1
  have contract (i : ℕ) : f (x (i+1))-f a ≤ (1-m/L)*(f (x i)-f a) := by
    have d := descent h hs (x i)
    rw [← step] at d
    field_simp at d ⊢
    linarith [gap h hc hm (x i) a]
  rcases le_or_gt 0 (1-m/L) with hp|hn
  · induction k with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (contract i).trans (mul_le_mul_of_nonneg_left ih hp)
  · have eq (i : ℕ) : f (x i)-f a = 0 := by
      apply le_antisymm _ (sub_nonneg.mpr (ha _))
      by_contra! hpos
      linarith [mul_neg_of_neg_of_pos hn hpos, contract i, ha (x (i+1))]
    rw [eq k, eq 0, mul_zero]

/-- ana.optimisation.gradient.proof, all conclusions. -/
theorem rates (h : COne f G) (hs : Smooth G L) (hc : Conv f) (ha : ∀ y, f a ≤ f y)
    (step : ∀ i, x (i+1) = x i - (1/L) • G (x i)) :
    (∀ k : ℕ, 1 ≤ k → f (x k)-f a ≤ L*‖x 0-a‖^2/(2*k)) ∧
    (∀ m > (0 : ℝ), Strong f m → ∀ k : ℕ,
      f (x k)-f a ≤ (1-m/L)^k*(f (x 0)-f a)) :=
  ⟨slow h hs hc step a,fun _ hm sc => fast h hs hm sc ha step⟩

end
end Arche.Lessons.Optimisation.Gradient
