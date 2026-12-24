import Arche.Lessons.FourierPointwise.Dini
import Arche.Lessons.LebesgueMeasure.Differentiation

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.FejerLebesgue
open Shared Kernel

/-! Step 1: the kernel of the averages and its two bounds. -/

/-- The geometric sum `∑_{k<N} e^{2πikt}`. -/
def A (N : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range N, wave k t

/-- Fejér's kernel. -/
def F (N : ℕ) (t : ℝ) : ℝ := ‖A N t‖ ^ 2 / N

@[fun_prop] lemma F_cont (N : ℕ) : Continuous (F N) := by unfold F A; fun_prop

/-- Expand the square: it is the sum of the kernels of the partial sums. -/
lemma square (N : ℕ) (t : ℝ) : ∑ k ∈ Finset.range N, D k t = ‖A N t‖ ^ 2 := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    have cross : (A N t * (starRingEnd ℂ) (wave N t)).re =
        ∑ k ∈ Finset.range N, Real.cos (2 * π * (k + 1) * t) := by
      rw [A, Finset.sum_mul, Complex.re_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      have c : (starRingEnd ℂ) (wave N t) = wave (-N) t := by
        rw [wave, wave, ← Complex.exp_conj]
        have two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
        congr 1
        simp [two]
      rw [c, wave_mul, show (((N - 1 - k : ℕ):ℤ) + -(N:ℤ)) = -((k:ℤ)+1) by omega, wave_trig]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [Finset.sum_range_succ, ih, show A (N+1) t = A N t + wave N t from Finset.sum_range_succ _ _,
      ← Complex.normSq_eq_norm_sq (_ + _), Complex.normSq_add, cross, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, wave_norm, D]
    ring

lemma F_nonneg (N : ℕ) (t : ℝ) : 0 ≤ F N t := by unfold F; positivity

lemma F_le (N : ℕ) (t : ℝ) : F N t ≤ N := by
  have h : ‖A N t‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simp [wave_norm]
  rcases N.eq_zero_or_pos with rfl | hn
  · simp [F]
  · have : (0:ℝ) < N := by exact_mod_cast hn
    rw [F, div_le_iff₀ this, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma F_far (N : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) : F N t ≤ 1 / (4 * N * t ^ 2) := by
  have geom : A N t * (wave 1 t - 1) = wave N t - 1 := by
    unfold A
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, wave_mul]; push_cast; ring
  have size : ‖wave 1 t - 1‖ = 2 * Real.sin (π * t) := by
    rw [wave, show (2 * π * Complex.I * ((1:ℤ):ℂ) * t : ℂ) = Complex.I * ((2*π*t : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, show 2*π*t/2 = π*t by ring,
      Real.norm_eq_abs, abs_of_pos (by linarith [sin_pos h0 h1])]
  have up := norm_sub_le (wave N t) 1
  rw [wave_norm, norm_one, ← geom, norm_mul, size] at up
  have b : ‖A N t‖ ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [two_t_le h0.le h1, norm_nonneg (A N t)]
  calc F N t ≤ (1 / (2 * t)) ^ 2 / N := by unfold F; gcongr
    _ = _ := by rw [div_pow, one_pow, div_div]; congr 1; ring

/-- The difference is the average of the differences for the partial sums. -/
lemma difference {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ) {N : ℕ} (hN : 0 < N) :
    sigma f N x - s = ∫ t in (0:ℝ)..(1/2), phi f x s t * F N t := by
  have n0 : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : sigma f N x - s = (∑ k ∈ Finset.range N, (S f k x - s)) / N := by
    rw [sigma, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [h]
  simp only [Dini.difference hf]
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
    (hf.phi_int x s _ _).mul_continuousOn (by fun_prop), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← Finset.mul_sum, F, ← square]
  push_cast
  ring

/-! Step 2: the limit at one point. -/

section
variable {ψ : ℝ → ℝ} (hψ : ∀ a b, IntervalIntegrable ψ volume a b) (pos : ∀ t, 0 ≤ ψ t)
include hψ

lemma prod_int (N : ℕ) (a b : ℝ) : IntervalIntegrable (fun t => ψ t * F N t) volume a b :=
  (hψ a b).mul_continuousOn (by fun_prop)

include pos

lemma part (N : ℕ) {a b c : ℝ} (h : a ≤ b) (hc : ∀ t ∈ Ioo a b, F N t ≤ c) :
    (∫ t in a..b, ψ t * F N t) ≤ c * ∫ t in a..b, ψ t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo h (prod_int hψ N a b)
    ((hψ a b).const_mul c) fun t ht => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hc t ht) (pos t)

lemma mass_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : (∫ t in a..b, ψ t) ≤ ∫ t in (0:ℝ)..b, ψ t :=
  intervalIntegral.integral_mono_interval h0 h le_rfl (Eventually.of_forall pos) (hψ 0 b)

/-- The rings of doubling size, cut off at `δ`. -/
lemma rings {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (small : ∀ r, 0 < r → r ≤ δ → (∫ t in (0:ℝ)..r, ψ t) ≤ ε * r) {N : ℕ} (hN : 1 / δ < N) (m : ℕ) :
    (∫ t in (1/N:ℝ)..(min (2^m/N) δ), ψ t * F N t) ≤ ∑ k ∈ Finset.range m, ε / (2 * 2 ^ k) := by
  have n0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have first : 1 / (N:ℝ) < δ := by
    rw [div_lt_iff₀ hd] at hN; rw [div_lt_iff₀ n0]; linarith
  induction m with
  | zero => simp [min_eq_left (by simpa using first.le : (N:ℝ)⁻¹ ≤ δ)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (prod_int hψ N _ (min (2^m/N) δ)) (prod_int hψ N _ _)]
    refine add_le_add ih ?_
    have grow : (2:ℝ)^m/N ≤ 2^(m+1)/N := by
      gcongr <;> norm_num
    rcases le_total δ ((2:ℝ)^m/N) with h | h
    · rw [min_eq_right h, min_eq_right (h.trans grow), intervalIntegral.integral_same]
      positivity
    · rw [min_eq_left h]
      set a : ℝ := 2^m/N with ha
      set b : ℝ := min (2^(m+1)/N) δ with hb
      have a0 : 0 < a := by positivity
      have ab : a ≤ b := le_min grow h
      have bd : b ≤ δ := min_le_right _ _
      refine (part hψ pos N ab (c := 1 / (4 * N * a^2)) fun t ht => ?_).trans ?_
      · refine (F_far N (a0.trans ht.1) (by linarith [ht.2])).trans ?_
        have := ht.1.le
        gcongr
      · calc _ ≤ 1 / (4 * N * a^2) * (ε * b) := by
              gcongr
              exact (mass_mono hψ pos a0.le ab).trans (small b (a0.trans_le ab) bd)
          _ ≤ 1 / (4 * N * a^2) * (ε * (2^(m+1)/N)) := by
              gcongr; exact min_le_left _ _
          _ = _ := by rw [ha]; field_simp; ring

lemma total {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (small : ∀ r, 0 < r → r ≤ δ → (∫ t in (0:ℝ)..r, ψ t) ≤ ε * r) {N : ℕ} (hN : 1 / δ < N) :
    (∫ t in (0:ℝ)..(1/2), ψ t * F N t) ≤
      2 * ε + 1 / (4 * N * δ^2) * ∫ t in (0:ℝ)..(1/2), ψ t := by
  have n0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have first : 1 / (N:ℝ) < δ := by
    rw [div_lt_iff₀ hd] at hN; rw [div_lt_iff₀ n0]; linarith
  have i := prod_int hψ N
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 δ) (i δ _),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (1/N)) (i (1/N) δ)]
  have p1 : (∫ t in (0:ℝ)..(1/N), ψ t * F N t) ≤ ε := by
    refine (part hψ pos N (by positivity) fun t _ => F_le N t).trans ?_
    calc _ ≤ (N:ℝ) * (ε * (1/N)) := by gcongr; exact small _ (by positivity) first.le
      _ = ε := by field_simp
  have p2 : (∫ t in (1/N:ℝ)..δ, ψ t * F N t) ≤ ε := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (δ * N) (one_lt_two (α := ℝ))
    have h := rings hψ pos he hd hd' small hN m
    rw [min_eq_right (by rw [le_div_iff₀ n0]; exact hm.le)] at h
    refine h.trans ?_
    have g : ∑ k ∈ Finset.range m, ε / (2 * 2 ^ k) = ε * (1 - (1/2)^m) := by
      clear h hm
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; simp only [one_div, inv_pow]; field_simp; ring
    rw [g]
    exact mul_le_of_le_one_right he (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m])
  have p3 : (∫ t in δ..(1/2), ψ t * F N t) ≤ 1 / (4 * N * δ^2) * ∫ t in (0:ℝ)..(1/2), ψ t := by
    refine (part hψ pos N hd' (c := 1 / (4 * N * δ^2)) fun t ht => ?_).trans ?_
    · refine (F_far N (hd.trans ht.1) ht.2.le).trans ?_
      have := ht.1.le
      gcongr
    · gcongr
      exact mass_mono hψ pos hd.le hd'
  linarith
end

lemma limit {f : ℝ → ℂ} (hf : Per f) (x : ℝ) (s : ℂ)
    (h : Tendsto (fun r : ℝ => 1 / r * ∫ t in (0:ℝ)..r, ‖phi f x s t‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun N => sigma f N x) atTop (𝓝 s) := by
  have hψ (a b : ℝ) : IntervalIntegrable (fun t => ‖phi f x s t‖) volume a b := (hf.phi_int x s a b).norm
  have pos (t : ℝ) : 0 ≤ ‖phi f x s t‖ := norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε he
  have ev := h.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let δ := min u (1/2)
  have hd : 0 < δ := lt_min hu (by norm_num)
  have small : ∀ r, 0 < r → r ≤ δ → (∫ t in (0:ℝ)..r, ‖phi f x s t‖) ≤ ε/4 * r := by
    intro r h0 h1
    have := sub ⟨h0, h1.trans (min_le_left _ _)⟩
    simp only [mem_ofPred_eq] at this
    rw [one_div, inv_mul_lt_iff₀ h0] at this
    linarith
  have rest : Tendsto (fun N : ℕ => 1 / (4 * N * δ^2) * ∫ t in (0:ℝ)..(1/2), ‖phi f x s t‖) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => 1 / (4 * N * δ^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num)).atTop_mul_const (by positivity))
    simpa using this.mul_const (∫ t in (0:ℝ)..(1/2), ‖phi f x s t‖)
  filter_upwards [rest.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/δ)), eventually_gt_atTop 0] with N h1 h2 h3
  rw [dist_eq_norm, difference hf x s h3]
  refine lt_of_le_of_lt ((intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
    (le_of_eq_of_le ?_ (total hψ pos (by positivity) hd (min_le_right _ _) small h2))) (by linarith)
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (F_nonneg N t)]

/-! Step 3: Lebesgue points and uniqueness. -/

/-- A Lebesgue point of `f`, as in the statement. -/
def Leb (f : ℝ → ℂ) (x : ℝ) : Prop :=
  Tendsto (fun r : ℝ => 1 / (2 * r) * ∫ t in (-r)..r, ‖f (x + t) - f x‖) (𝓝[>] 0) (𝓝 0)

lemma atLeb {f : ℝ → ℂ} (hf : Per f) {x : ℝ} (h : Leb f x) :
    Tendsto (fun N => sigma f N x) atTop (𝓝 (f x)) := by
  refine limit hf x _ ?_
  have twice := h.const_mul 2
  rw [mul_zero] at twice
  refine squeeze_zero' ?_ ?_ twice
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have : 0 < r := hr
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg this.le fun _ _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have r0 : 0 < r := hr
    have i (a b : ℝ) : IntervalIntegrable (fun t => ‖f (x + t) - f x‖) volume a b :=
      ((hf.right x a b).sub intervalIntegrable_const).norm
    have j (a b : ℝ) : IntervalIntegrable (fun t => ‖f (x - t) - f x‖) volume a b :=
      ((hf.left x a b).sub intervalIntegrable_const).norm
    have flip : (∫ t in (-r)..0, ‖f (x + t) - f x‖) = ∫ t in (0:ℝ)..r, ‖f (x - t) - f x‖ := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun t => ‖f (x + t) - f x‖)
      simpa [sub_eq_add_neg] using this.symm
    have le : (∫ t in (0:ℝ)..r, ‖phi f x (f x) t‖) ≤ ∫ t in (-r)..r, ‖f (x + t) - f x‖ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (i (-r) 0) (i 0 r), flip,
        ← intervalIntegral.integral_add (j 0 r) (i 0 r)]
      refine intervalIntegral.integral_mono_on r0.le (hf.phi_int x _ 0 r).norm ((j 0 r).add (i 0 r))
        fun t _ => ?_
      rw [show phi f x (f x) t = (f (x - t) - f x) + (f (x + t) - f x) by unfold phi; ring]
      exact norm_add_le _ _
    calc _ ≤ 1 / r * ∫ t in (-r)..r, ‖f (x + t) - f x‖ := by gcongr
      _ = _ := by field_simp

lemma almost {f : ℝ → ℂ} (hf : Per f) : ∀ᵐ x, Leb f x := by
  have loc (x r : ℝ) : IntegrableOn f (Metric.ball x r) := by
    rw [Real.ball_eq_Ioo]
    exact (hf.int (x - r) (x + r)).1.mono_set Ioo_subset_Ioc_self
  filter_upwards [LebesgueMeasure.Differentiation.differentiation volume loc] with x hx
  refine hx.1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have r0 : 0 < r := hr
  rw [setAverage_eq, Real.volume_real_ball r0.le, Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), smul_eq_mul, one_div]
  congr 1
  rw [intervalIntegral.integral_comp_add_left (fun y => ‖f y - f x‖)]
  rfl

/-- ana.fourier-pointwise.fejer-lebesgue.proof. (a) the symmetric condition at one point;
(b) every Lebesgue point, and almost every point; (c) vanishing coefficients. -/
theorem fejerLebesgue {f : ℝ → ℂ} (hf : Per f) :
    (∀ (x : ℝ) (s : ℂ), Tendsto (fun r : ℝ => 1 / r * ∫ t in (0:ℝ)..r, ‖f (x + t) + f (x - t) - 2 * s‖)
      (𝓝[>] 0) (𝓝 0) → Tendsto (fun N => sigma f N x) atTop (𝓝 s)) ∧
    (∀ x : ℝ, Tendsto (fun r : ℝ => 1 / (2 * r) * ∫ t in (-r)..r, ‖f (x + t) - f x‖) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun N => sigma f N x) atTop (𝓝 (f x))) ∧
    (∀ᵐ x, Tendsto (fun N => sigma f N x) atTop (𝓝 (f x))) ∧
    ((∀ n, coeff f n = 0) → ∀ᵐ x, f x = 0) := by
  have ae : ∀ᵐ x, Tendsto (fun N => sigma f N x) atTop (𝓝 (f x)) :=
    (almost hf).mono fun x hx => atLeb hf hx
  refine ⟨fun x s h => limit hf x s h, fun x h => atLeb hf h, ae, fun h => ae.mono fun x hx => ?_⟩
  have z (N : ℕ) : sigma f N x = 0 := by simp [sigma, S, h]
  simp only [z] at hx
  exact (tendsto_nhds_unique hx tendsto_const_nhds)

end Arche.Lessons.FourierPointwise.FejerLebesgue
