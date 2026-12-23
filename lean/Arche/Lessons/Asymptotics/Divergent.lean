import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.Divergent
noncomputable section
variable {x : ℝ}

def moment (x : ℝ) (k : ℕ) (t : ℝ) := t^k * exp (-(x*t))

lemma mint (hx : 0 < x) (k : ℕ) : IntegrableOn (moment x k) (Ioi 0) := by
  unfold moment
  simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (k : ℝ)) (by linarith) (p := 1) (by norm_num) hx

lemma mval (hx : 0 < x) (k : ℕ) :
    ∫ t in Ioi 0, moment x k t = k.factorial / x^(k+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ)+1) (by positivity) hx
  rw [Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  simpa [moment, div_eq_mul_inv, mul_comm] using h

def B (x : ℝ) (k : ℕ) := (k.factorial : ℝ) / x^(k+1)
def remF (x : ℝ) (k : ℕ) (t : ℝ) := moment x k t / (1+t)

lemma bounds (hx : 0 < x) (k : ℕ) :
    IntegrableOn (remF x k) (Ioi 0) ∧ |∫ t in Ioi 0, remF x k t| ≤ B x k := by
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖remF x k t‖ ≤ moment x k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    unfold remF moment
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  refine ⟨(mint hx k).mono' (by apply Measurable.aestronglyMeasurable; unfold remF moment; fun_prop) hb, ?_⟩
  rw [← Real.norm_eq_abs, B, ← mval hx]
  exact norm_integral_le_of_norm_le (mint hx k) hb

/-- ana.asymptotics.eg-divergent, finite geometric decomposition and integrated error. -/
theorem expansion (hx : 0 < x) (N : ℕ) :
    ∃ R : ℝ, (∫ t in Ioi 0, exp (-(x*t))/(1+t)) =
      (∑ k ∈ Finset.range N, (-1 : ℝ)^k * B x k) + R ∧ |R| ≤ B x N := by
  refine ⟨(-1)^N * ∫ t in Ioi 0, remF x N t, ?_, by simpa using (bounds hx N).2⟩
  induction N with
  | zero => simp [remF, moment]
  | succ n ih =>
    have step : (∫ t in Ioi 0, remF x n t) = B x n - ∫ t in Ioi 0, remF x (n+1) t := by
      rw [B, ← mval hx, ← integral_sub (mint hx n) (bounds hx (n+1)).1]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change 0 < t at ht
      unfold remF moment
      simp only [pow_succ]
      field_simp
      ring
    rw [ih, step, Finset.sum_range_succ, pow_succ]
    ring

/-- ana.asymptotics.eg-divergent, growth of absolute terms and failure of summability. -/
theorem divergent (hx : 0 < x) :
    Tendsto (B x) atTop atTop ∧ ¬ Summable (fun k : ℕ => (-1 : ℝ)^k * B x k) := by
  have h : Tendsto (fun n : ℕ => x^(n+1) / n.factorial) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    simpa [pow_succ, mul_div_right_comm] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop x).mul_const x
  have g : Tendsto (B x) atTop atTop := by
    unfold B
    simpa [Function.comp_def, B] using tendsto_inv_nhdsGT_zero.comp h
  refine ⟨g, fun hs => ?_⟩
  have hz : Tendsto (B x) atTop (𝓝 0) := by
    unfold B
    simpa [Real.norm_eq_abs, abs_mul, B, abs_div, abs_of_pos hx] using hs.tendsto_atTop_zero.norm
  exact not_tendsto_atTop_of_tendsto_nhds hz g

/-- ana.asymptotics.eg-divergent, least term and numerical bound. -/
theorem ten : B 10 10 < 0.00004 ∧ B 10 9 = B 10 10 ∧
    ∀ k, (k < 9 → B 10 (k+1) < B 10 k) ∧ (10 ≤ k → B 10 k < B 10 (k+1)) := by
  refine ⟨by norm_num [B, Nat.factorial], by norm_num [B, Nat.factorial], fun k => ?_⟩
  have h : B 10 (k+1) = B 10 k * ((k:ℝ)+1) / 10 := by
    simp only [B, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have hp : 0 < B 10 k := by unfold B; positivity
  rw [h]
  constructor
  · intro hk
    nlinarith [show (k : ℝ) < 9 by exact_mod_cast hk]
  · intro hk
    nlinarith [show (10 : ℝ) ≤ k by exact_mod_cast hk]
end
end Arche.Lessons.Asymptotics.Divergent
