import Arche.Lessons.Astra.GeoEight1.Estimates

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Filter Complex
namespace Arche.Lessons.Astra.GeoEight1.Holomorphic
open Shared Paths

variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

/-- On bounded path segments the exponential series can be integrated term by term.
Its integrated series converges uniformly on compact sets of parameters. -/
lemma entire {s : Set ℝ} (hs : MeasurableSet s) {w a : ℝ → ℂ}
    (hw : IntegrableOn w s) (ha : Continuous a) {M : ℝ} (hm : ∀ t ∈ s, ‖a t‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in s, exp (z * a t) * w t) univ := by
  let f (n : ℕ) (z : ℂ) (t : ℝ) := (z * a t)^n / (n.factorial : ℂ) * w t
  let u (n : ℕ) (z : ℂ) := ∫ t in s, f n z t
  let c (R : ℝ) (n : ℕ) := (R*M)^n / (n.factorial : ℝ)
  have bd (n : ℕ) (z : ℂ) (R : ℝ) (hR : ‖z‖ ≤ R) :
      ∀ᵐ t ∂volume.restrict s, ‖(z * a t)^n / (n.factorial : ℂ)‖ ≤ c R n := by
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div,norm_pow,norm_mul,Complex.norm_natCast]
    unfold c
    have := hm t ht
    have hp := (norm_nonneg _).trans hR
    gcongr
  have hi (n : ℕ) (z : ℂ) : IntegrableOn (f n z) s :=
    Integrable.bdd_mul hw
      (show Continuous (fun t => (z * a t)^n / (n.factorial : ℂ)) by fun_prop).aestronglyMeasurable
      (bd n z ‖z‖ le_rfl)
  let B := ∫ t in s, ‖w t‖
  have ub (n : ℕ) (z : ℂ) (R : ℝ) (hR : ‖z‖ ≤ R) :
      (∫ t in s, ‖f n z t‖) ≤ c R n * B := by
    unfold B
    rw [← integral_const_mul]
    apply integral_mono_ae (hi n z).norm (hw.norm.const_mul _)
    filter_upwards [bd n z R hR] with t ht
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have summ (R : ℝ) : Summable (fun n => c R n * B) :=
    (Real.summable_pow_div_factorial (R*M)).mul_right B
  have eq (z : ℂ) : (∫ t in s, exp (z * a t) * w t) = ∑' n, u n z := by
    have ss : Summable (fun n => ∫ t in s, ‖f n z t‖) :=
      (summ ‖z‖).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun n => ub n z _ le_rfl)
    rw [show (∑' n, u n z) = ∫ t in s, ∑' n, f n z t from
      (hasSum_integral_of_summable_integral_norm (fun n => hi n z) ss).tsum_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [f, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, tsum_mul_right]
  have du (n : ℕ) : Differentiable ℂ (u n) := by
    have e : u n = fun z => z^n * u n 1 := by
      funext z
      unfold u f
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only; rw [mul_pow,one_mul]; ring
    rw [e]
    fun_prop
  have lu : TendstoLocallyUniformlyOn (fun l : Finset ℕ => fun z => ∑ n ∈ l, u n z)
      (fun z => ∑' n, u n z) atTop univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
    intro K _ hk
    obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuousOn_id
    apply tendstoUniformlyOn_tsum (summ R)
    intro n z hz
    exact (norm_integral_le_integral_norm _).trans (ub n z R (hR z hz))
  rw [funext eq]
  apply lu.differentiableOn _ isOpen_univ
  exact Eventually.of_forall fun l => by fun_prop

def D := {s : ℂ | -1 < s.re}

def part (s : Set ℝ) (n : ℕ) :=
  s ∩ Icc ((n:ℝ)+1)⁻¹ ((n:ℝ)+1)

lemma exhaust {s : Set ℝ} (h : ∀ t ∈ s, 0 < t) : (⋃ n, part s n) = s := by
  apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
  intro t ht
  have hp := h t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max t t⁻¹)
  have h1 := (le_max_left t t⁻¹).trans_lt hn
  have h2 := (le_max_right t t⁻¹).trans_lt hn
  refine mem_iUnion.mpr ⟨n,ht,?_,by linarith⟩
  exact (inv_le_comm₀ (by positivity) hp).mpr (by linarith)

lemma exhaustion {s : Set ℝ} (hs : MeasurableSet s) (hpos : ∀ t ∈ s, 0 < t)
    {w z : ℝ → ℂ} (hw : IntegrableOn w s) (hz : Continuous z)
    (dom : ∀ x ∈ D, ∃ K ∈ 𝓝 x, ∃ b : ℝ → ℝ, IntegrableOn b s ∧
      ∀ y ∈ K, ∀ t ∈ s, ‖w t * Paths.ker y (z t)‖ ≤ b t) :
    DifferentiableOn ℂ (fun y => ∫ t in s, w t * Paths.ker y (z t)) D := by
  let f (y : ℂ) (t : ℝ) := w t * Paths.ker y (z t)
  let F (n : ℕ) (y : ℂ) := ∫ t in part s n, f y t
  have hm (n) : MeasurableSet (part s n) := hs.inter measurableSet_Icc
  have hmono : Monotone (part s) := by
    intro m n h
    apply inter_subset_inter_right
    apply Icc_subset_Icc _ (by gcongr)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) D := by
    let a (t : ℝ) := Real.pi * I * z t
    have hc : Continuous a := by unfold a; fun_prop
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := ((n:ℝ)+1)⁻¹) (b := (n:ℝ)+1)).exists_bound_of_continuousOn
      hc.continuousOn
    have he : f = fun y t => exp (y * a t) * w t := by
      funext y t
      unfold f Paths.ker a
      rw [mul_comm (w t)]
      congr 2
      ring
    unfold F
    rw [he]
    exact (entire (hm n) (hw.mono_set inter_subset_left) hc
      (M := M) (fun t ht => hM t ht.2)).mono (subset_univ _)
  have lu : TendstoLocallyUniformlyOn F (fun y => ∫ t in s, f y t) atTop D := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro δ hδ x hx
    obtain ⟨K,hK,b,hb,hb'⟩ := dom x hx
    refine ⟨K,mem_nhdsWithin_of_mem_nhds hK,?_⟩
    have ht := tendsto_setIntegral_of_monotone hm hmono
      (show IntegrableOn b (⋃ n, part s n) by rw [exhaust hpos]; exact hb)
    rw [exhaust hpos] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with n hn
    intro y hy
    have hfy : IntegrableOn (f y) s := by
      have hc : Continuous (fun t => Paths.ker y (z t)) := by unfold Paths.ker; fun_prop
      apply Integrable.mono' hb (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem hs] with t ht'
      exact hb' y hy t ht'
    unfold F
    rw [dist_eq_norm, ← setIntegral_sdiff (hm n) hfy inter_subset_left]
    apply lt_of_le_of_lt (norm_integral_le_of_norm_le
      (hb.mono_set (sdiff_subset (s := s) (t := part s n))) ?_)
    · rw [setIntegral_sdiff (hm n) hb inter_subset_left]
      linarith
    · filter_upwards [ae_restrict_mem (hs.diff (hm n))] with t ht'
      exact hb' y hy t ht'.1
  exact lu.differentiableOn (Eventually.of_forall hF) (isOpen_lt continuous_const continuous_re)

lemma analytic_piece (d : Data ε ρ C) (b : ℝ) (hb : |b| ≤ 1) :
    DifferentiableOn ℂ (piece ε ρ b) D := by
  apply exhaustion (s := U) (z := seg b) measurableSet_Ioc (fun t ht => ht.1)
    (Estimates.bare d b hb) (by unfold seg; fun_prop)
  intro x _
  have hc : Continuous (fun p : ℂ × ℝ => Paths.ker p.1 (seg b p.2)) := by
    unfold Paths.ker seg
    fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, _,
    (Estimates.bare d b hb).norm.mul_const B, ?_⟩
  intro y hy t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB (y,t) ⟨hy,ht.1.le,ht.2⟩) (norm_nonneg _)

lemma analytic_last (d : Data ε ρ C) : DifferentiableOn ℂ (last ρ) D := by
  apply exhaustion (s := T) (z := ray) measurableSet_Ioi (fun t ht => zero_lt_one.trans ht)
    (Estimates.bare_tail d) (by unfold ray; fun_prop)
  intro x hx
  obtain ⟨r,hr,hrx⟩ := exists_between (show -1 < x.re from hx)
  have hn : -Real.pi * (1+r) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by linarith)
  refine ⟨{y : ℂ | r < y.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hrx, _,
    (integrableOn_exp_mul_Ioi hn 1).const_mul C, ?_⟩
  intro y hy t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have he : ‖Paths.ker y (ray t)‖ = Real.exp (-Real.pi*y.re*t) := by
    rw [Paths.ker,ray,norm_exp]
    congr 1
    simp [mul_re,mul_im]
  rw [norm_mul,he]
  apply (mul_le_mul_of_nonneg_right (Estimates.tail_est d t ht) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ d.nonneg
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (show r ≤ y.re from le_of_lt hy)
    (show 0 ≤ Real.pi*t by positivity)]

theorem analytic (d : Data ε ρ C) : DifferentiableOn ℂ (h ε ρ) {s | -1 < s.re} :=
  (differentiableOn_const I).mul ((((analytic_piece d (-1) (by norm_num)).add
    (analytic_piece d 1 (by norm_num))).sub
      ((differentiableOn_const (2:ℂ)).mul (analytic_piece d 0 (by norm_num)))).add
        ((differentiableOn_const (2:ℂ)).mul (analytic_last d)))

end Arche.Lessons.Astra.GeoEight1.Holomorphic
