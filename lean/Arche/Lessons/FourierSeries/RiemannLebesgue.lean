import Mathlib

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierSeries.RiemannLebesgue
open intervalIntegral

def far := comap (abs : ℝ → ℝ) atTop
def wave (t x : ℝ) := Complex.exp (2 * π * Complex.I * t * x)
def J (f : ℝ → ℂ) (a b t : ℝ) := ∫ x in a..b, f x * wave t x

lemma unit (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma nz : ∀ᶠ t in far, t ≠ 0 := by
  filter_upwards [(tendsto_comap (f := (abs : ℝ → ℝ))).eventually
    (eventually_gt_atTop 0)] with t ht
  exact abs_pos.mp ht

lemma oscillate (u v : ℝ) :
    Tendsto (fun t => ∫ x in u..v, wave t x) far (𝓝 0) := by
  have limit : Tendsto (fun t : ℝ => (1/π) / |t|) far (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_comap
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ limit
  filter_upwards [nz] with t ht
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero (mul_ne_zero
    (by exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)), norm_div]
  have h := norm_sub_le (wave t v) (wave t u)
  rw [unit, unit] at h
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*π*|t|)).trans
  exact le_of_eq (by ring)

variable {a b : ℝ} {f : ℝ → ℂ}

lemma intOn (hf : ContinuousOn f (Set.Icc a b)) (t : ℝ) {u v : ℝ}
    (ha : a ≤ u) (hu : u ≤ v) (hb : v ≤ b) :
    IntervalIntegrable (fun x => f x * wave t x) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hu]
  exact (hf.mono (Set.Icc_subset_Icc ha hb)).mul (by unfold wave; fun_prop)

lemma bound {g : ℝ → ℂ} {u v C : ℝ} (h : u ≤ v) (hg : ∀ x ∈ Set.Icc u v, ‖g x‖ ≤ C) :
    ‖∫ x in u..v, g x‖ ≤ C * (v-u) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr h)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le h]
  exact fun x hx => hg x (Set.Ioc_subset_Icc_self hx)

/-- ana.fourier.riemann-lebesgue.proof-by-steps. Use left endpoint values on a fine mesh. -/
theorem steps (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (J f a b) far (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := ε/2/(b-a)
  have length := sub_pos.mpr hab
  have scale : η*(b-a) = ε/2 := div_mul_cancel₀ _ length.ne'
  obtain ⟨δ, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η (by unfold η; positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hn' : 0 < (N : ℝ) := lt_trans (by positivity) hn
  let r := (b-a)/N
  have hr : 0 < r := by unfold r; positivity
  have small : r < δ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hd).mp hn])
  let x := fun k : ℕ => a + k*r
  have first : x 0 = a := by simp [x]
  have last : x N = b := by unfold x r; field_simp; ring
  have mono : Monotone x := by intro i j hij; unfold x; gcongr
  let G := fun k t => f (x k) * ∫ y in x k..x (k+1), wave t y
  have hg : Tendsto (fun t => ∑ k ∈ Finset.range N, G k t) far (𝓝 0) := by
    simpa using tendsto_finsetSum (f := G) (a := fun _ => (0 : ℂ)) (Finset.range N)
      (fun k _ => by simpa [G] using (oscillate (x k) (x (k+1))).const_mul (f (x k)))
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (half_pos he)] with t ht
  rw [dist_zero_right] at ht ⊢
  have hint (k : ℕ) (hk : k < N) := intOn hf t
    (show a ≤ x k from first ▸ mono (Nat.zero_le k)) (mono (Nat.le_succ k))
    (show x (k+1) ≤ b from last ▸ mono hk)
  have total := sum_integral_adjacent_intervals (a := x) (n := N) hint
  rw [first, last] at total
  have diff : ‖J f a b t - ∑ k ∈ Finset.range N, G k t‖ ≤ ε/2 := by
    rw [J, ← total, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have size : (∑ _k ∈ Finset.range N, η*r) = ε/2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← scale]
      unfold r
      field_simp
    rw [← size]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have dx : x (k+1) - x k = r := by simp [x]; ring
    have ha : a ≤ x k := first ▸ mono (Nat.zero_le k)
    have hb : x (k+1) ≤ b := last ▸ mono hk'
    have h := mono (Nat.le_succ k)
    rw [show G k t = ∫ y in x k..x (k+1), f (x k) * wave t y from
      (intervalIntegral.integral_const_mul _ _).symm,
      ← intervalIntegral.integral_sub (hint k hk')
        ((by unfold wave; fun_prop : Continuous (fun y => f (x k) * wave t y)).intervalIntegrable _ _)]
    refine (bound (C := η) h ?_).trans (by rw [dx])
    intro y hy
    rw [← sub_mul, norm_mul, unit, mul_one]
    rw [← dist_eq_norm]
    exact (hc y ⟨ha.trans hy.1, hy.2.trans hb⟩ (x k) ⟨ha, h.trans hb⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])).le
  linarith [norm_le_norm_sub_add (J f a b t) (∑ k ∈ Finset.range N, G k t)]


lemma flip {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    wave t (x + (1/2)/|t|) = - wave t x := by
  have hh : wave t ((1/2)/|t|) = -1 := by
    unfold wave
    rcases lt_or_gt_of_ne ht with h|h
    · rw [abs_of_neg h, ← Complex.exp_neg_pi_mul_I]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht]
    · rw [abs_of_pos h, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht]
  unfold wave at *
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, hh, mul_neg_one]

/-- ana.fourier.riemann-lebesgue.proof-by-a-shift. Cancel on the overlap by a half wavelength. -/
theorem shift (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (J f a b) far (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  let H := fun t : ℝ => (1/2)/|t|
  have hlim : Tendsto H far (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_comap
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := ε/(b-a)
  have length := sub_pos.mpr hab
  have scale : η*(b-a) = ε := div_mul_cancel₀ _ length.ne'
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨δ, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hp
  have endLimit : Tendsto (fun t => 2 * M * H t) far (𝓝 0) := by
    simpa using hlim.const_mul (2*M)
  filter_upwards [nz, hlim.eventually (gt_mem_nhds hd), hlim.eventually (gt_mem_nhds length),
    endLimit.eventually (gt_mem_nhds he)] with t ht small short ends
  let h := H t
  change h < δ at small
  change h < b-a at short
  change 2*M*h < ε at ends
  have hh : 0 < h := by unfold h H; positivity
  let u := fun x => f x * wave t x
  have left : ‖J f a (a+h) t‖ ≤ M*h := by
    refine (bound (C := M) (show a ≤ a+h by linarith) ?_).trans (by simp)
    intro x hx
    rw [norm_mul, unit, mul_one]
    exact hM x ⟨hx.1, by linarith [hx.2]⟩
  have right : ‖J f (b-h) b t‖ ≤ M*h := by
    refine (bound (C := M) (show b-h ≤ b by linarith) ?_).trans (by simp)
    intro x hx
    rw [norm_mul, unit, mul_one]
    exact hM x ⟨by linarith [hx.1], hx.2⟩
  have le : a ≤ b-h := by linarith
  have iu : IntervalIntegrable u volume a (b-h) := intOn hf t le_rfl le (by linarith)
  have iv : IntervalIntegrable (fun x => u (x+h)) volume a (b-h) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le le]
    apply ContinuousOn.comp (f := fun x => x+h)
      (show ContinuousOn u (Set.Icc a b) from hf.mul (by unfold wave; fun_prop))
      (by fun_prop)
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have middle : ‖J f a (b-h) t + J f (a+h) b t‖ ≤ ε := by
    have sub : J f (a+h) b t = ∫ x in a..b-h, u (x+h) := by
      rw [integral_comp_add_right, sub_add_cancel]; rfl
    rw [sub]
    change ‖(∫ x in a..b-h, u x) + _‖ ≤ _
    rw [← intervalIntegral.integral_add iu iv]
    refine (bound (C := η) le ?_).trans (by nlinarith)
    intro x hx
    have hx' : x ∈ Set.Icc a b := ⟨hx.1, by linarith [hx.2]⟩
    have hy : x+h ∈ Set.Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    unfold u
    rw [show wave t (x+h) = -wave t x from flip ht x, mul_neg, ← sub_eq_add_neg,
      ← sub_mul, norm_mul, unit, mul_one, ← dist_eq_norm]
    exact (hc x hx' (x+h) hy (by simpa [Real.dist_eq, abs_of_pos hh] using small)).le
  have cut₁ : J f a (b-h) t + J f (b-h) b t = J f a b t :=
    integral_add_adjacent_intervals iu (intOn hf t le (by linarith) le_rfl)
  have cut₂ : J f a (a+h) t + J f (a+h) b t = J f a b t :=
    integral_add_adjacent_intervals (intOn hf t le_rfl (by linarith) (by linarith))
      (intOn hf t (by linarith) (by linarith) le_rfl)
  have total : (2 : ℂ) * J f a b t = (J f a (b-h) t + J f (a+h) b t) +
      (J f a (a+h) t + J f (b-h) b t) := by linear_combination -cut₁ - cut₂
  have htotal := norm_add_le (J f a (b-h) t + J f (a+h) b t)
    (J f a (a+h) t + J f (b-h) b t)
  rw [← total, norm_mul, Complex.norm_ofNat] at htotal
  rw [dist_zero_right]
  linarith [norm_add_le (J f a (a+h) t) (J f (b-h) b t)]

end Arche.Lessons.FourierSeries.RiemannLebesgue
