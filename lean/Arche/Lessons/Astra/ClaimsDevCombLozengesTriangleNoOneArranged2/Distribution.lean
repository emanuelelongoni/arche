import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distribution

open Filter Real Polynomial
open scoped Topology

noncomputable section

variable {I : Type} {L : Filter I} {N : I → ℕ} {a q : (i : I) → Fin (N i) → ℝ}

private theorem polynomials {w : ℝ → ℝ} (hw : Continuous w)
    (hm : ∀ m : ℕ, Tendsto (fun i => ∑ k, (a i k) ^ m * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..π, (w θ) ^ m) / π))) (p : ℝ[X]) :
    Tendsto (fun i => ∑ k, p.eval (a i k) * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..π, p.eval (w θ)) / π)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    rw [intervalIntegral.integral_add (f := fun θ => p.eval (w θ))
      (g := fun θ => r.eval (w θ)) ((p.continuous.comp hw).intervalIntegrable _ _)
      ((r.continuous.comp hw).intervalIntegrable _ _), add_div]
    exact hp.add hr
  | monomial m c =>
    simp only [eval_monomial, mul_assoc, ← Finset.mul_sum]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    exact (hm m).const_mul c

private theorem sum_error {n : ℕ} (a q : Fin n → ℝ) {f g : ℝ → ℝ}
    (hn : ∀ k, 0 ≤ q k) (ht : ∑ k, q k = 1)
    {δ : ℝ} (h : ∀ k, |f (a k) - g (a k)| ≤ δ) :
    dist (∑ k, f (a k) * q k) (∑ k, g (a k) * q k) ≤ δ := by
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, δ * q k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (hn k)]
      exact mul_le_mul_of_nonneg_right (h k) (hn k)
    _ = _ := by rw [← Finset.mul_sum, ht, mul_one]

private theorem mean_error {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (h : ∀ θ, |f θ - g θ| ≤ δ) :
    dist ((∫ θ in (0 : ℝ)..π, f θ) / π) ((∫ θ in (0 : ℝ)..π, g θ) / π) ≤ δ := by
  rw [Real.dist_eq, ← sub_div, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), abs_div, abs_of_pos pi_pos,
    div_le_iff₀ pi_pos]
  simpa [Real.norm_eq_abs, abs_of_pos pi_pos] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := π) (f := fun θ => f θ - g θ)
      (C := δ) (fun θ _ => by simpa using h θ))

/-- Polynomial approximation on one interval containing both the eventual
finite supports and the whole range of the limiting wave. -/
private theorem continuous_tests {w : ℝ → ℝ} (hw : Continuous w)
    (hb : ∃ B, ∀ θ, |w θ| ≤ B)
    (hn : ∀ᶠ i in L, ∀ k, 0 ≤ q i k) (ht : ∀ᶠ i in L, ∑ k, q i k = 1)
    (ha : ∃ M : ℝ, ∀ᶠ i in L, ∀ k, |a i k| ≤ M)
    (hm : ∀ m : ℕ, Tendsto (fun i => ∑ k, (a i k) ^ m * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..π, (w θ) ^ m) / π)))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun i => ∑ k, f (a i k) * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..π, f (w θ)) / π)) := by
  obtain ⟨M, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(max M B)) (max M B)
    f hf.continuousOn (ε / 3) he
  have hwerr := mean_error (f := fun θ => p.eval (w θ)) (g := fun θ => f (w θ))
    (p.continuous.comp hw) (hf.comp hw)
    (fun θ => (hp _ (abs_le.mp ((hb θ).trans (le_max_right M B)))).le)
  filter_upwards [hn, ht, ha, Metric.tendsto_nhds.mp (polynomials hw hm p) _ he]
    with i hi hi' hA hP
  have hierr := sum_error (a i) (q i) (f := fun x => p.eval x) (g := f) hi hi'
    (fun k => (hp _ (abs_le.mp ((hA k).trans (le_max_left M B)))).le)
  rw [dist_comm] at hierr
  refine lt_of_le_of_lt (dist_triangle4 _ (∑ k, p.eval (a i k) * q i k)
    ((∫ θ in (0 : ℝ)..π, p.eval (w θ)) / π) _) ?_
  linarith

/-- A continuous cutoff, one through `u` and zero from `v` onwards. -/
private def ramp (u v t : ℝ) : ℝ := max 0 (min 1 ((v - t) / (v - u)))

private theorem ramp_continuous (u v : ℝ) : Continuous (ramp u v) := by
  unfold ramp
  fun_prop

private theorem ramp_nonneg (u v t : ℝ) : 0 ≤ ramp u v t := le_max_left _ _

private theorem ramp_le_one (u v t : ℝ) : ramp u v t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem ramp_left {u v t : ℝ} (huv : u < v) (ht : t ≤ u) : ramp u v t = 1 := by
  have h : 1 ≤ (v - t) / (v - u) :=
    (one_le_div (sub_pos.mpr huv)).mpr (sub_le_sub_left ht v)
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

private theorem ramp_right {u v t : ℝ} (huv : u < v) (ht : v ≤ t) : ramp u v t = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_nonneg.mpr huv.le))

private theorem ramp_integral {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ π) :
    u ≤ (∫ θ in (0 : ℝ)..π, ramp u v θ) ∧ (∫ θ in (0 : ℝ)..π, ramp u v θ) ≤ v := by
  have hc := ramp_continuous u v
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ u) (hc.intervalIntegrable _ _)]
    have he : (∫ θ in (0 : ℝ)..u, ramp u v θ) = ∫ _ in (0 : ℝ)..u, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hu]
      exact fun _ ht => ramp_left huv ht.2
    rw [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (huv.le.trans hv)
      (fun t _ => ramp_nonneg u v t))
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ v) (hc.intervalIntegrable _ _)]
    have he : (∫ θ in v..π, ramp u v θ) = ∫ _ in v..π, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hv]
      exact fun _ ht => ramp_right huv ht.1
    rw [he, intervalIntegral.integral_zero, add_zero]
    calc
      _ ≤ ∫ _ in (0 : ℝ)..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (hu.trans huv.le) (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => ramp_le_one u v t)
      _ = v := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Squeeze a moving threshold between tests in the angle variable. Monotonicity
alone is enough, even when the angle is constant off the limiting band. -/
private theorem moving_cut (T : ℝ → ℝ) (hT : Monotone T) (lev : I → ℝ)
    (b : ℝ) (h₀ : 0 ≤ T b) (hπ : T b ≤ π)
    (hl : Tendsto (fun i => T (lev i)) L (𝓝 (T b)))
    (hn : ∀ᶠ i in L, ∀ k, 0 ≤ q i k) (ht : ∀ᶠ i in L, ∑ k, q i k = 1)
    (hr : ∀ u v : ℝ, Tendsto (fun i => ∑ k, ramp u v (T (a i k)) * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..π, ramp u v θ) / π))) :
    Tendsto (fun i => ∑ k, if a i k ≤ lev i then q i k else 0) L (𝓝 (T b / π)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases h : y < 0
    · filter_upwards [hn] with i hi
      exact h.trans_le (Finset.sum_nonneg fun k _ => by split <;> simp [hi])
    have h' := (lt_div_iff₀ pi_pos).mp hy
    obtain ⟨u, hyu, hu⟩ := exists_between h'
    obtain ⟨v, huv, hv⟩ := exists_between hu
    have hu₀ := (mul_nonneg (le_of_not_gt h) pi_pos.le).trans hyu.le
    have hi := (ramp_integral hu₀ huv (hv.le.trans hπ)).1
    have hy' := (lt_div_iff₀ pi_pos).mpr (hyu.trans_le hi)
    filter_upwards [hn, hl.eventually_const_lt hv, (hr u v).eventually_const_lt hy']
      with i hn' hl' hr'
    refine hr'.trans_le (Finset.sum_le_sum fun k _ => ?_)
    split
    · exact mul_le_of_le_one_left (hn' k) (ramp_le_one _ _ _)
    · rename_i hne
      rw [ramp_right huv (hl'.le.trans (hT (le_of_not_ge hne))), zero_mul]
  · intro y hy
    by_cases h : 1 < y
    · filter_upwards [hn, ht] with i hi hi'
      refine lt_of_le_of_lt ?_ h
      rw [← hi']
      exact Finset.sum_le_sum fun k _ => by split <;> simp [hi]
    have h' := (div_lt_iff₀ pi_pos).mp hy
    obtain ⟨v, hv, hvy⟩ := exists_between h'
    obtain ⟨u, hu, huv⟩ := exists_between hv
    have hvπ : v ≤ π := hvy.le.trans (mul_le_of_le_one_left pi_pos.le (le_of_not_gt h))
    have hi := (ramp_integral (h₀.trans hu.le) huv hvπ).2
    have hy' := (div_lt_iff₀ pi_pos).mpr (hi.trans_lt hvy)
    filter_upwards [hn, hl.eventually_lt_const hu, (hr u v).eventually_lt_const hy']
      with i hn' hl' hr'
    refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => ?_) hr'
    split
    · rename_i he
      rw [ramp_left huv ((hT he).trans hl'.le), one_mul]
    · exact mul_nonneg (ramp_nonneg _ _ _) (hn' k)

/-- A distribution of bounded support with the prescribed limiting moments
has the cosine law at every moving cut. `Real.arccos` already clips its argument
to the interval from −1 to 1. -/
theorem cut {I : Type} {L : Filter I} [L.NeBot] (N : I → ℕ)
    (a q : (i : I) → Fin (N i) → ℝ) (d h : ℝ) (hh : 0 < h)
    (lev : I → ℝ) (b : ℝ) (hl : Tendsto lev L (𝓝 b))
    (hn : ∀ᶠ i in L, ∀ k, 0 ≤ q i k) (ht : ∀ᶠ i in L, ∑ k, q i k = 1)
    (ha : ∃ M : ℝ, ∀ᶠ i in L, ∀ k, |a i k| ≤ M)
    (hm : ∀ m : ℕ, Tendsto (fun i => ∑ k, (a i k) ^ m * q i k) L
      (𝓝 ((∫ θ in (0 : ℝ)..Real.pi, (d - 2 * h * Real.cos θ) ^ m) / Real.pi))) :
    Tendsto (fun i => ∑ k, if a i k ≤ lev i then q i k else 0) L
      (𝓝 (Real.arccos ((d - b) / (2 * h)) / Real.pi)) := by
  let w : ℝ → ℝ := fun θ => d - 2 * h * cos θ
  let T : ℝ → ℝ := fun x => arccos ((d - x) / (2 * h))
  have hw : Continuous w := by unfold w; fun_prop
  have hb : ∃ B, ∀ θ, |w θ| ≤ B := by
    refine ⟨|d| + |2 * h|, fun θ => (abs_sub _ _).trans ?_⟩
    rw [abs_mul (2 * h)]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)) _
  have hT : Monotone T := by
    intro x y hxy
    exact antitone_arccos (div_le_div_of_nonneg_right
      (sub_le_sub_left hxy d) (by positivity))
  have hTc : Continuous T := by unfold T; fun_prop
  apply moving_cut T hT lev b (arccos_nonneg _) (arccos_le_pi _)
    ((hTc.tendsto b).comp hl) hn ht
  intro u v
  have he : (∫ θ in (0 : ℝ)..π, ramp u v (T (w θ))) =
      ∫ θ in (0 : ℝ)..π, ramp u v θ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le pi_pos.le]
    intro θ hθ
    have inv : T (w θ) = θ := by
      apply arccos_eq_of_eq_cos hθ.1 hθ.2
      unfold w
      field_simp
      ring
    exact congrArg (ramp u v) inv
  rw [← he]
  exact continuous_tests hw hb hn ht ha hm (fun x => ramp u v (T x))
    ((ramp_continuous u v).comp hTc)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distribution
