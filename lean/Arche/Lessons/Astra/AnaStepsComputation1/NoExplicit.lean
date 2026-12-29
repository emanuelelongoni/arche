import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation1.NoExplicit
open Polynomial Filter Bornology
open scoped Topology

/-- Use the two conclusions of the stages lemma for order one. -/
theorem certificate (R : ℂ[X]) (orderOne : X^2 ∣ R - 1 - X) :
    IsBounded {z : ℂ | ‖R.eval z‖ ≤ 1} ∧
    ∃ r : ℝ, 0 ≤ r ∧ ∀ l h : ℝ, l < 0 → r / |l| < h →
      (∀ y : ℕ → ℂ, y 0 = 1 → (∀ k, y (k+1) = R.eval ((h : ℂ) * (l : ℂ)) * y k) →
        Tendsto (fun k => ‖y k‖) atTop atTop) ∧
      Tendsto (fun t : ℝ => Real.exp (l*t)) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := orderOne
  have hc := congrArg (fun p : ℂ[X] => p.coeff 1) hq
  change (R - (1:ℂ[X]) - X).coeff 1 = (X ^ 2 * q).coeff 1 at hc
  rw [coeff_sub, coeff_sub, coeff_one, coeff_X, coeff_X_pow_mul'] at hc
  norm_num [sub_eq_zero] at hc
  have hd : 0 < R.degree := lt_of_lt_of_le (by simp : (0 : WithBot ℕ) < ↑(1:ℕ))
    (le_degree_of_ne_zero (show R.coeff 1 ≠ 0 by simp [hc]))
  have grow := R.tendsto_norm_atTop hd (z := fun z : ℂ => z) tendsto_norm_cobounded_atTop
  have bd : IsBounded {z : ℂ | ‖R.eval z‖ ≤ 1} := by
    change {z : ℂ | ‖R.eval z‖ ≤ 1}ᶜ ∈ cobounded ℂ
    exact (grow.eventually (eventually_gt_atTop 1)).mono fun _ hz => not_le.mpr hz
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp bd
  refine ⟨bd,max r 0,le_max_right _ _,?_⟩
  intro l h hl hh
  have big := (div_lt_iff₀ (abs_pos.mpr hl.ne)).mp hh
  have hp : 0 < h := pos_of_mul_pos_left (lt_of_le_of_lt (le_max_right _ _) big) (abs_nonneg _)
  have amp : 1 < ‖R.eval ((h : ℂ) * (l : ℂ))‖ := by
    by_contra! hle
    have le := hr ((h : ℂ) * (l : ℂ)) hle
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hp] at le
    exact (not_lt.mpr (le.trans (le_max_left _ _))) big
  refine ⟨?_, Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hl)⟩
  intro y start next
  have power (k : ℕ) : y k = (R.eval ((h : ℂ) * (l : ℂ)))^k := by
    induction k with
    | zero => simp [start]
    | succ k ih => rw [next,ih,pow_succ']
  simp_rw [power,norm_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt amp

end Arche.Lessons.Astra.AnaStepsComputation1.NoExplicit
