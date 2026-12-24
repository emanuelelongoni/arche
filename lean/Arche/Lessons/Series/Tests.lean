import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Series.Tests
variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]

def converges (a : ℕ → E) := ∃ L, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L)

omit [CompleteSpace E] in
/-- ana.series.telescoping.proof, including the reciprocal example. -/
theorem telescoping (b : ℕ → E) (l : E) (h : Tendsto b atTop (𝓝 l)) :
    Tendsto (fun n => ∑ i ∈ range n, (b i - b (i+1))) atTop (𝓝 (b 0 - l)) ∧
    Tendsto (fun n => ∑ i ∈ range n, 1 / (((i:ℝ)+1)*(i+2))) atTop (𝓝 1) := by
  have ends {F : Type} [NormedAddCommGroup F] (u : ℕ → F) (x : F)
      (hx : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n => ∑ i ∈ range n, (u i - u (i+1))) atTop (𝓝 (u 0 - x)) := by
    have e (n : ℕ) : ∑ i ∈ range n, (u i - u (i+1)) = u 0 - u n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; abel
    simp_rw [e]
    exact tendsto_const_nhds.sub hx
  refine ⟨ends b l h, ?_⟩
  have ex := ends (fun i => 1 / ((i:ℝ)+1)) 0 tendsto_one_div_add_atTop_nhds_zero_nat
  norm_num at ex
  apply ex.congr
  intro n
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show (i:ℝ)+1+1 = i+2 by ring]
  field_simp
  ring

private lemma dominated (a : ℕ → E) (b : ℕ → ℝ) (hb : Summable b)
    (h : ∀ᶠ n in atTop, ‖a n‖ ≤ b n) : converges a := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.1 hb.hasSum.tendsto_sum_nat.cauchySeq ε he
  let m := max K L
  refine ⟨m, fun n hn => ?_⟩
  have hm : L ≤ m := le_max_right _ _
  have small := hL n (hm.trans hn) m hm
  rw [Real.dist_eq, ← sum_range_add_sum_Ico b hn, add_sub_cancel_left] at small
  rw [dist_eq_norm, ← sum_range_add_sum_Ico a hn, add_sub_cancel_left]
  exact lt_of_le_of_lt ((norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
    hK i ((le_max_left K L).trans (mem_Ico.mp hi).1)).trans (le_abs_self _))) small

/-- ana.series.comparison-test.proof. -/
theorem comparison (a : ℕ → E) (b : ℕ → ℝ) (hb : Summable b) (_hp : ∀ n, 0 ≤ b n)
    (h : ∀ᶠ n in atTop, ‖a n‖ ≤ b n) :
    (Summable (fun n => ‖a n‖) ∧ converges a) ∧
    (Summable (fun n => ‖a n‖) → converges a) := by
  obtain ⟨x,hx⟩ := dominated (fun n => ‖a n‖) b hb (by simpa using h)
  have absSum := ((hasSum_iff_tendsto_nat_of_nonneg (fun n => norm_nonneg (a n)) x).2 hx)
  exact ⟨⟨absSum.summable, dominated a b hb h⟩,
    fun ha => dominated a _ ha (Eventually.of_forall fun _ => le_rfl)⟩

/-- ana.series.ratio-root.proof. The index zero is immaterial to eventual tests. -/
theorem ratioRoot (a : ℕ → E) (q : ℝ) (hq : 0 ≤ q) (hl : q < 1) :
    ((∀ᶠ n in atTop, ‖a (n+1)‖ ≤ q * ‖a n‖) → Summable (fun n => ‖a n‖)) ∧
    ((∀ᶠ n in atTop, ‖a n‖ ^ (n:ℝ)⁻¹ ≤ q) → Summable (fun n => ‖a n‖)) ∧
    ((∃ᶠ n in atTop, 1 ≤ ‖a n‖ ^ (n:ℝ)⁻¹) → ¬ converges a) := by
  have geom : Summable (fun n : ℕ => q^n) := by
    apply HasSum.summable (a := (0-1)/(q-1))
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => pow_nonneg hq n) _).2
    simp_rw [geom_sum_eq hl.ne]
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).sub tendsto_const_nhds).div_const _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    have bound (k : ℕ) : ‖a (k+N)‖ ≤ q^k * ‖a N‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_add, pow_succ', mul_assoc]
        exact (hN _ (by omega)).trans (mul_le_mul_of_nonneg_left ih hq)
    apply (summable_nat_add_iff N).mp
    exact (comparison (fun k => a (k+N)) _ (geom.mul_right ‖a N‖)
      (fun k => mul_nonneg (pow_nonneg hq k) (norm_nonneg _)) (Eventually.of_forall bound)).1.1
  · intro h
    refine (comparison a _ geom (pow_nonneg hq) ?_).1.1
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
    simpa [Real.rpow_inv_natCast_pow (norm_nonneg (a n)) hn'.ne'] using
      pow_le_pow_left₀ (by positivity) hn n
  · rintro h ⟨l,ht⟩
    have hz := ((tendsto_add_atTop_iff_nat 1).2 ht).sub ht
    simp only [sum_range_succ, add_sub_cancel_left, sub_self] at hz
    obtain ⟨n,hn,hs,hp⟩ := (h.and_eventually ((hz.norm.eventually
      (gt_mem_nhds (show ‖(0:E)‖ < 1 by simp))).and (eventually_gt_atTop 0))).exists
    have large := pow_le_pow_left₀ zero_le_one hn n
    rw [one_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hp.ne'] at large
    exact hs.not_ge large

end Arche.Lessons.Series.Tests
