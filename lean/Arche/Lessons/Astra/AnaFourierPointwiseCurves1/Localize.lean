import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

/-! # Uniform localization by approximating the remote part with finite waves -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Localize

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

abbrev Circle := AddCircle (1:ℝ)
abbrev F := C(Circle,ℂ)
def read (g : F) : Fn := fun t ↦ g (t : Circle)
def polys := Submodule.span ℂ (range (@AddCircle.fourier 1))

lemma readPer (g : F) : Per (read g) :=
  per_cont (fun x ↦ by simp [read])
    (g.continuous.comp (by fun_prop : Continuous (fun t : ℝ ↦ (t : Circle))))

/-- Transfer the wave density statement to a full period, without
assuming that f has a continuous or measurable representative everywhere. -/
lemma approximate {f : Fn} (hf : Per f) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ polys, (∫ t in (0:ℝ)..1, ‖f t - read g t‖) ≤ ε := by
  have v : (volume : Measure Circle) = @AddCircle.haarAddCircle 1 (Fact.mk one_pos) := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)
  have i : MemLp f 1 (volume.restrict (Ioc 0 (0+1))) :=
    memLp_one_iff_integrable.mpr (by rw [zero_add]; exact hf.integrable.1)
  have t := i.memLp_liftIoc
  rw [v] at t
  obtain ⟨g,hg,e⟩ := Arche.Lessons.MeasureTheory.ContinuousDense.waves ENNReal.one_ne_top le_rfl
    t (ENNReal.ofReal_pos.mpr p)
  rw [← v] at t e
  have m := t.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm m] at e
  refine ⟨g,hg,le_trans (le_of_eq ?_) (ENNReal.toReal_le_of_le_ofReal p.le e.le)⟩
  rw [← integral_norm_eq_lintegral_eNorm m,← UnitAddCircle.integral_preimage 0,
    intervalIntegral.integral_of_le zero_le_one]
  rw [show (Ioc 0 (0+1) : Set ℝ) = Ioc 0 1 by rw [zero_add]]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  simp only [Pi.sub_apply,read,AddCircle.liftIoc_coe_apply
    (show t ∈ Ioc (0:ℝ) (0+1) by simpa using ht)]


/-- Fold the truncated kernel over its two equal halves. -/
def R (η : ℝ) (f : Fn) (n : ℕ) (x : ℝ) :=
  ∫ t in η..(1/2), (f (x+t)+f (x-t)) * (D n t : ℂ)

variable {η : ℝ} {f g : Fn}

lemma ri (h : Per f) (n : ℕ) (x a b : ℝ) :
    IntervalIntegrable (fun t ↦ (f (x+t)+f (x-t)) * (D n t : ℂ)) volume a b :=
  ((h.right x _ _).add (h.left x _ _)).mul_continuousOn (by fun_prop)

lemma R_add (h : Per f) (k : Per g) (n : ℕ) (x : ℝ) :
    R η (f+g) n x = R η f n x + R η g n x := by
  unfold R
  rw [← intervalIntegral.integral_add (ri h _ _ _ _) (ri k _ _ _ _)]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.add_apply]; ring

lemma R_mul (a : ℂ) (f : Fn) (n : ℕ) (x : ℝ) :
    R η (a • f) n x = a * R η f n x := by
  unfold R
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.smul_apply,smul_eq_mul]; ring

def Decay (η : ℝ) (f : Fn) : Prop :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n x, ‖R η f n x‖ ≤ b n

lemma one_wave (p : 0 < η) (q : η < 1/2) (m : ℤ) : Decay η (wave m) := by
  let φ : Fn := fun t ↦ wave m t + wave (-m) t
  have ci : ContinuousOn (fun t ↦ φ t / (Real.sin (π*t) : ℂ)) (Icc η (1/2)) := by
    have num : Continuous φ := (wave_cont m).add (wave_cont (-m))
    have den : Continuous (fun t : ℝ ↦ (Real.sin (π*t) : ℂ)) := by fun_prop
    refine num.continuousOn.div den.continuousOn ?_
    exact fun _ ht ↦ Complex.ofReal_ne_zero.mpr (Kernel.sin_pos (p.trans_le ht.1) ht.2).ne'
  let b := fun n ↦ ∫ t in η..(1/2), φ t * D n t
  have t : Tendsto b atTop (𝓝 0) :=
    Dini.sineLimit p.le q (ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine ⟨fun n ↦ ‖b n‖,by simpa using t.norm,fun n x ↦ ?_⟩
  have e : R η (wave m) n x = wave m x * b n := by
    unfold R b
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    have plus : wave m (x+u) = wave m x * wave m u := by
      rw [wave,wave,wave,← Complex.exp_add,Complex.ofReal_add,mul_add]
    simp only [φ,plus,wave_sub]
    ring
  rw [e,norm_mul,wave_norm,one_mul]

lemma finite_waves (p : 0 < η) (q : η < 1/2) (g : F) (e : g ∈ polys) : Decay η (read g) := by
  unfold polys at e
  induction e using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m,rfl⟩ := hw
    rw [show read (AddCircle.fourier m) = wave m from funext (wave_fourier m)]
    exact one_wave p q m
  | zero =>
    exact ⟨fun _ ↦ 0,tendsto_const_nhds,fun _ _ ↦ by simp [R,read]⟩
  | add v w _ _ a b =>
    obtain ⟨l,t,h⟩ := a
    obtain ⟨r,u,k⟩ := b
    refine ⟨fun n ↦ l n + r n,by simpa using t.add u,fun n x ↦ ?_⟩
    change ‖R η (read v + read w) n x‖ ≤ _
    rw [R_add (readPer v) (readPer w)]
    exact (norm_add_le _ _).trans (add_le_add (h n x) (k n x))
  | smul a v _ d =>
    obtain ⟨l,t,h⟩ := d
    refine ⟨fun n ↦ ‖a‖ * l n,by simpa using t.const_mul ‖a‖,fun n x ↦ ?_⟩
    change ‖R η (a • read v) n x‖ ≤ _
    rw [R_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (h n x) (norm_nonneg _)


lemma sine_mono {y : ℝ} (p : 0 < η) (h : y ∈ Icc η (1/2)) :
    Real.sin (π*η) ≤ Real.sin (π*y) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
    (by nlinarith [h.2,Real.pi_pos]) (mul_le_mul_of_nonneg_left h.1 Real.pi_pos.le)

lemma boundD (p : 0 < η) (n : ℕ) {y : ℝ} (h : y ∈ Icc η (1/2)) :
    ‖(D n y : ℂ)‖ ≤ 1 / Real.sin (π*η) := by
  have t := p.trans_le h.1
  have q := Kernel.sin_pos t h.2
  rw [Complex.norm_real,Real.norm_eq_abs, Kernel.D_quot n t h.2,abs_div,abs_of_pos q]
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _)
    (Kernel.sin_pos p (h.1.trans h.2)) (sine_mono p h)

lemma full (hf : Per f) (x : ℝ) :
    (∫ t in (0:ℝ)..1/2, ‖f (x+t)‖+‖f (x-t)‖) = ∫ t in (0:ℝ)..1, ‖f t‖ := by
  have u : Function.Periodic (fun t ↦ ‖f t‖) 1 := fun t ↦ congrArg (‖·‖) (hf.periodic t)
  rw [intervalIntegral.integral_add (hf.right x _ _).norm (hf.left x _ _).norm,
    intervalIntegral.integral_comp_add_left (fun t ↦ ‖f t‖),
    intervalIntegral.integral_comp_sub_left (fun t ↦ ‖f t‖),add_zero,sub_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.int _ _).norm (hf.int _ _).norm,
    show x + 1/2 = x-1/2+1 by ring,u.intervalIntegral_add_eq _ 0,zero_add]

lemma boundR (hf : Per f) (p : 0 < η) (q : η < 1/2) (n : ℕ) (x : ℝ) :
    ‖R η f n x‖ ≤ (∫ t in (0:ℝ)..1, ‖f t‖) * (1 / Real.sin (π*η)) := by
  let v (t : ℝ) := ‖f (x+t)‖ + ‖f (x-t)‖
  let a := 1 / Real.sin (π*η)
  have i (b : ℝ) : IntervalIntegrable v volume b (1/2) :=
    (hf.right x _ _).norm.add (hf.left x _ _).norm
  have u : (∫ t in η..1/2, v t) ≤ ∫ t in (0:ℝ)..1, ‖f t‖ := by
    rw [← full hf x]
    exact intervalIntegral.integral_mono_interval p.le q.le le_rfl
      (ae_of_all _ fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (i 0)
  refine (intervalIntegral.norm_integral_le_integral_norm q.le).trans ?_
  refine le_trans (intervalIntegral.integral_mono_on q.le (ri hf n x _ _).norm
    ((i η).mul_const a) ?_) ?_
  · intro t ht
    rw [norm_mul]
    exact mul_le_mul (norm_add_le _ _) (boundD p n ht) (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right u (one_div_nonneg.mpr (Kernel.sin_pos p q.le).le)


lemma minus (hf : Per f) (hg : Per g) : Per (f-g) :=
  ⟨hf.periodic.sub hg.periodic,hf.integrable.sub hg.integrable⟩

lemma tail_zero (hf : Per f) (p : 0 < η) (q : η < 1/2) :
    TendstoUniformly (R η f) 0 atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε e ↦ ?_
  have s := Kernel.sin_pos p q.le
  obtain ⟨v,hv,close⟩ := approximate hf (mul_pos (half_pos e) s)
  obtain ⟨b,t,B⟩ := finite_waves p q v hv
  filter_upwards [t.eventually (gt_mem_nhds (half_pos e))] with n hn x
  rw [Pi.zero_apply,dist_zero_left]
  have i := minus hf (readPer v)
  have d := R_add (η := η) i (readPer v) n x
  rw [sub_add_cancel] at d
  rw [d]
  have small : ‖R η (f-read v) n x‖ ≤ ε/2 := by
    refine (boundR i p q n x).trans ?_
    refine (mul_le_mul_of_nonneg_right close (one_div_nonneg.mpr s.le)).trans ?_
    exact le_of_eq (by field_simp)
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt small
    ((B n x).trans_lt hn)).trans_eq (add_halves ε))

lemma negligible (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a :=
  ae_iff.mpr (by simp)

theorem remote (hf : Per f) {c δ : ℝ} (z : ∀ x, 0 < |x-c| → |x-c| < δ → f x = 0)
    (p : 0 < η) (q : η < δ) (d : δ ≤ 1/2) :
    TendstoUniformlyOn (S f) 0 atTop (core c δ η) := by
  have e (x : ℝ) (hx : x ∈ core c δ η) (n : ℕ) : S f n x = R η f n x := by
    rw [Kernel.formula hf,← intervalIntegral.integral_add_adjacent_intervals
      (ri hf n x 0 η) (ri hf n x η (1/2)),R,add_eq_right,
      intervalIntegral.integral_of_le p.le,integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (negligible (c-x)),
      ae_restrict_of_ae (negligible (x-c))] with t ht a b
    have l := hx.1
    have r := hx.2
    have v := ht.1
    have w := ht.2
    have h1 := z (x+t) (abs_pos.mpr (by intro h; apply a; linarith))
      (abs_lt.mpr ⟨by linarith,by linarith⟩)
    have h2 := z (x-t) (abs_pos.mpr (by intro h; apply b; linarith))
      (abs_lt.mpr ⟨by linarith,by linarith⟩)
    simp [h1,h2]
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε u ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (tail_zero hf p (q.trans_le d)) ε u] with n hn x hx
  rw [e x hx]
  exact hn x

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Localize
