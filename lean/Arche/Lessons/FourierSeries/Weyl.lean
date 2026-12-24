import Mathlib
import Arche.Lessons.FourierSeries.Smooth
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Weyl
open Arche.Lessons.FourierSeries.Smooth

open Finset
-- Index zero represents the first observation.
def avg (u : ℕ → ℂ)  := fun N : ℕ => (∑ k ∈ range N, u k) / N
def hit (a b t : ℝ) : ℝ := if a ≤ t ∧ t < b then 1 else 0
def share (x : ℕ → ℝ) (a b : ℝ) (N : ℕ) :=
  (∑ k ∈ range N, hit a b (Int.fract (x k))) / (N : ℝ)
def A (x : ℕ → ℝ) := ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Tendsto (share x a b) atTop (𝓝 (b-a))
def pull (f : F) (t : ℝ) := f t
abbrev I := Set.Ico (0 : ℝ) 1
def Good (x : ℕ → ℝ) (f : ℝ → ℂ) :=
  IntegrableOn f I ∧ Tendsto (avg (fun k => f (Int.fract (x k)))) atTop (𝓝 (∫ t in I, f t))
def B (x : ℕ → ℝ) := ∀ f : F, Good x (pull f)
def Criter (x : ℕ → ℝ) := ∀ n : ℤ, n ≠ 0 →
  Tendsto (avg (fun k => e n (x k))) atTop (𝓝 0)

variable {x : ℕ → ℝ}

lemma integ (f : F) : IntegrableOn (pull f) I :=
  (Continuous.integrableOn_Icc (by unfold pull; fun_prop)).mono_set Set.Ico_subset_Icc_self

lemma mean (f : F) : (∫ t in I, pull f t) = a f 0 := by
  rw [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div, inv_one, one_smul, zero_add, neg_zero, AddCircle.fourier_zero,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, I,
    ← integral_Icc_eq_integral_Ico, pull]

lemma good_iff (f : F) : Good x (pull f) ↔
    Tendsto (avg (fun k => f (x k))) atTop (𝓝 (a f 0)) := by
  rw [Good, and_iff_right (integ f), mean]
  simp [pull]

lemma approx (f : F) (h : ∀ δ : ℝ, 0 < δ → ∃ g, Good x g ∧
    ∀ t ∈ I, ‖pull f t - g t‖ ≤ δ) : Good x (pull f) := by
  refine ⟨integ f, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨g,⟨ig,tg⟩,hg⟩ := h (ε/4) (by positivity)
  have bound : dist (∫ t in I, pull f t) (∫ t in I, g t) ≤ ε/4 := by
    rw [dist_eq_norm, ← integral_sub (integ f) ig]
    simpa [I, Real.volume_real_Ico] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ico_lt_top hg
  filter_upwards [Metric.tendsto_nhds.mp tg (ε/4) (by positivity), eventually_gt_atTop 0] with N hn hn'
  have av : dist (avg (fun k => pull f (Int.fract (x k))) N)
      (avg (fun k => g (Int.fract (x k))) N) ≤ ε/4 := by
    rw [dist_eq_norm, avg, avg, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    simpa [mul_comm] using sum_le_sum (s := range N) (fun k _ =>
      hg (Int.fract (x k)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
  exact lt_of_le_of_lt (dist_triangle4 _ (avg (fun k => g (Int.fract (x k))) N) (∫ t in I, g t) _) (by rw [dist_comm (∫ t in I, g t)]; linarith)

lemma addGood {f g : ℝ → ℂ} (hf : Good x f) (hg : Good x g) : Good x (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  unfold avg
  simpa [avg, sum_add_distrib, add_div] using hf.2.add hg.2

lemma step (hx : A x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (c : ℂ) :
    Good x ((Set.Ico a b).indicator (fun _ => c)) := by
  refine ⟨(integrableOn_const measure_Ico_lt_top.ne).indicator measurableSet_Ico, ?_⟩
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right
    (Set.Ico_subset_Ico ha hb), setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab.le)]
  have t := ((hx a b ha hab hb).ofReal).mul_const c
  unfold avg
  simpa [share, hit, Set.indicator, Set.mem_Ico, Complex.real_smul, div_mul_eq_mul_div,
    ← sum_filter] using t

lemma fromIntervals (hx : A x) : B x := by
  intro f
  apply approx
  intro δ hd
  have hc : Continuous (pull f) := by unfold pull; fun_prop
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hc.continuousOn) δ hd
  obtain ⟨m, hm⟩ := exists_nat_gt (1/r)
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  let p (i : ℕ) := (i : ℝ) / m
  let g (i : ℕ) := (Set.Ico (p i) (p (i+1))).indicator (fun _ => pull f (p i))
  have hg (s : Finset ℕ) (hs : s ⊆ range m) : Good x (fun t => ∑ i ∈ s, g i t) := by
    induction s using Finset.induction_on with
    | empty => simp [Good]; unfold avg; simp
    | @insert i s hi ih =>
      have hi' := mem_range.mp (hs (mem_insert_self i s))
      simp only [sum_insert hi]
      apply addGood _ (ih (subset_trans (subset_insert _ _) hs))
      exact step hx (by unfold p; positivity) (by unfold p; gcongr; omega)
        (by unfold p; rw [div_le_iff₀ hm', one_mul]; exact_mod_cast hi') _
  refine ⟨_,hg (range m) (by rfl),?_⟩
  intro t ht
  let j := ⌊t * m⌋₊
  have hj : j < m := Nat.floor_lt (mul_nonneg ht.1 hm'.le) |>.mpr (by nlinarith [ht.2])
  have cell (i : ℕ) : t ∈ Set.Ico (p i) (p (i+1)) ↔ i = j := by
    simp only [Set.mem_Ico, p, div_le_iff₀ hm', lt_div_iff₀ hm', Nat.cast_add, Nat.cast_one]
    exact (Nat.floor_eq_iff (mul_nonneg ht.1 hm'.le)).symm.trans eq_comm
  rw [sum_eq_single_of_mem j (mem_range.mpr hj) (fun i _ hij => Set.indicator_of_notMem
    (mt (cell i).mp hij) _), Set.indicator_of_mem ((cell j).mpr rfl) _]
  have hj' := (cell j).mpr rfl
  apply le_of_lt
  rw [← dist_eq_norm]
  apply hu t (Set.Ico_subset_Icc_self ht) (p j) ⟨by unfold p; positivity, hj'.1.trans ht.2.le⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj'.1)]
  have h1 := (div_lt_iff₀ hr).mp hm
  have h2 := (lt_div_iff₀ hm').mp hj'.2
  unfold p
  push_cast at h2
  rw [sub_lt_comm, lt_div_iff₀ hm']
  nlinarith

lemma waveMean (n : ℤ) : a (e n) 0 = if n = 0 then 1 else 0 := by
  rw [a,e,AddCircle.fourierCoeff_fourier]
  simp [Pi.single_apply,eq_comm]

lemma toWaves (hx : B x) : Criter x := by
  intro n hn
  simpa only [waveMean,ite_eq_right hn] using (good_iff _).mp (hx (e n))

lemma fromWaves (hx : Criter x) : B x := by
  intro f
  apply approx
  intro δ hd
  have cl : f ∈ closure (↑(Submodule.span ℂ (Set.range e)) : Set F) := by
    change f ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure
    unfold e
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp cl δ hd
  refine ⟨pull g, ?_, fun t _ => (ContinuousMap.norm_coe_le_norm (f-g) (t : T)).trans
    (by simpa [dist_eq_norm] using hfg.le)⟩
  change g ∈ Submodule.span ℂ (Set.range e) at hg
  clear hfg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨n,rfl⟩ := h
    rw [good_iff,waveMean]
    by_cases hn : n = 0
    · subst n
      simp only [e, AddCircle.fourier_zero, ite_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with N hN
      simp [avg, hN.ne']
    simpa [hn] using hx n hn
  | zero => rw [good_iff]; simp [a,AddCircle.fourierCoeff]; unfold avg; simp
  | add g h _ _ ih jh => exact addGood ih jh
  | smul c g _ ih =>
    refine ⟨integ _, ?_⟩
    change Tendsto (avg (fun k => c * pull g (Int.fract (x k)))) atTop (𝓝 (∫ t in I, c * pull g t))
    rw [integral_const_mul]
    unfold avg
    simpa [avg,mul_sum,← mul_div_assoc] using ih.2.const_mul c

lemma lower (hx : B x) {a b c : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1)
    (hc : c < b-a) : ∀ᶠ N in atTop, c < share x a b N := by
  let d := (b-a-c)/4
  have hd : 0 < d := by unfold d; linarith
  let r (t : ℝ) := max 0 (min 1 (min ((t-a)/d) ((b-t)/d)))
  have cont : Continuous r := by unfold r; fun_prop
  have ends : r 0 = 0 ∧ r 1 = 0 := by
    constructor
    · exact max_eq_left ((min_le_of_right_le (min_le_of_left_le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))))
    · exact max_eq_left (min_le_of_right_le (min_le_of_right_le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)))
  let f : F := ⟨AddCircle.liftIco 1 0 (fun t => (r t : ℂ)),
    AddCircle.liftIco_zero_continuous (by simp [ends.1,ends.2]) (by fun_prop)⟩
  have val (t : ℝ) (ht : t ∈ I) : (pull f t).re = r t := by
    change (AddCircle.liftIco 1 0 (fun t => (r t : ℂ)) ↑t).re = _
    rw [AddCircle.liftIco_zero_coe_apply ht, Complex.ofReal_re]
  have low : c < (∫ t in I, pull f t).re := by
    have rr : (∫ t in I, pull f t).re = ∫ t in I, r t := by
      have hh : (∫ t in I, (pull f t).re) = (∫ t in I, pull f t).re := integral_re (integ f)
      rw [← hh]
      exact setIntegral_congr_fun measurableSet_Ico val
    rw [rr]
    have ir : IntegrableOn r I := cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have sub : Set.Ico (a+d) (b-d) ⊆ I := Set.Ico_subset_Ico (by linarith) (by linarith)
    apply lt_of_lt_of_le _ (setIntegral_mono_set ir (Eventually.of_forall fun _ => le_max_left _ _)
      (Eventually.of_forall sub))
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (1 : ℝ)) (by
      intro t ht
      have h1 : 1 ≤ (t-a)/d := (le_div_iff₀ hd).mpr (by linarith [ht.1])
      have h2 : 1 ≤ (b-t)/d := (le_div_iff₀ hd).mpr (by linarith [ht.2])
      simp [r,min_eq_left (le_min h1 h2)]), setIntegral_const, Real.volume_real_Ico, smul_eq_mul, mul_one]
    exact lt_max_of_lt_left (by unfold d; linarith)
  have lim := (Complex.continuous_re.tendsto _).comp (hx f).2
  filter_upwards [lim.eventually (lt_mem_nhds low)] with N hN
  apply lt_of_lt_of_le hN
  simp only [Function.comp_apply, avg, Complex.div_natCast_re,
    Complex.re_sum, share]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k _
  rw [val _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩]
  unfold hit r
  split_ifs with h
  · exact max_le zero_le_one (min_le_left _ _)
  push Not at h
  apply max_le le_rfl
  apply min_le_of_right_le
  rcases le_total a (Int.fract (x k)) with ht|ht
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h ht)) hd.le)
  exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)

lemma toIntervals (hx : B x) : A x := by
  intro a b ha hab hb
  refine tendsto_order.mpr ⟨fun _ h => lower hx ha hab.le hb h, ?_⟩
  intro c hc
  let d := (c-(b-a))/3
  have hd : 0 < d := by unfold d; linarith
  filter_upwards [lower hx le_rfl ha (hab.le.trans hb) (show a-d < a-0 by linarith),
    lower hx (ha.trans hab.le) hb le_rfl (show 1-b-d < 1-b by linarith),
    eventually_gt_atTop 0] with N h1 h2 hn
  have total : share x 0 a N + share x a b N + share x b 1 N = 1 := by
    unfold share
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib, div_eq_iff (by positivity), one_mul]
    trans ∑ _k ∈ range N, (1 : ℝ)
    · apply sum_congr rfl
      intro k _
      have h0 := Int.fract_nonneg (x k)
      have h3 := Int.fract_lt_one (x k)
      unfold hit
      split_ifs <;> first | norm_num1; done | grind
    simp
  unfold d at h1 h2
  linarith

/-- ana.fourier.weyl.proof. Interval frequencies, continuous tests and nonconstant waves. -/
theorem weyl (x : ℕ → ℝ) : (A x ↔ B x) ∧ (B x ↔ Criter x) :=
  ⟨⟨fromIntervals, toIntervals⟩, ⟨toWaves, fromWaves⟩⟩
