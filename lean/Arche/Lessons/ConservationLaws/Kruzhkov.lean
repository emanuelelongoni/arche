import Arche.Lessons.ConservationLaws.Shrinking

/-!
# Entropy solutions do not move apart

The certificate of `ana.conservation.kruzhkov.proof`. The first step is in Doubling.lean, the second one in
Shrinking.lean. Here `t → 0`, and the cut-off functions decrease to the characteristic function.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.Kruzhkov
noncomputable section

open Shrinking

/-! ### Step 3 -/

section Initial
variable {M L : ℝ} {w Q : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ} {R T : ℝ}

/-- For `t → 0` outside a null set `a(t) → ∫ |u₀-v₀| γ(|x|-R-LT) dx`. -/
lemma amount_initial {γ : ℝ → ℝ} {r₀ C : ℝ} (hw : Measurable w) (bw : ∀ p, |w p| ≤ M) (hw₀ : Measurable w₀)
    (bw₀ : ∀ x, |w₀ x| ≤ C) {N : Set ℝ}
    (hN : ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |w (x, t) - w₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0))
    (hL : 0 ≤ L) (hγ : Cut γ r₀) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (amount w γ R L T) (𝓝[Ioi 0 \ N] 0) (𝓝 (∫ x, w₀ x * γ (|x| - R - L * T))) := by
  let b : ContDiffBump (0:ℝ) := ⟨T/4, T/2, by positivity, by linarith⟩
  have hφ : Test univ (phi γ b R L T) := phi_test hγ b.contDiff b.hasCompactSupport (fun t ht => by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc] at ht
    have : t ≤ 0 + T/2 := ht.2
    linarith) hR hL fun _ _ _ => trivial
  have := slice_tendsto hw (fun p _ => bw p) hw₀ bw₀ hN hφ
  have b1 : ∀ t ∈ Metric.closedBall (0:ℝ) (T/4), b t = 1 := fun t ht => b.one_of_mem_closedBall ht
  have e0 : ∫ x, w₀ x * phi γ b R L T (x, 0) = ∫ x, w₀ x * γ (|x| - R - L * T) := by
    simp only [phi, b1 0 (Metric.mem_closedBall_self (by positivity)), one_mul, sub_zero]
  rw [e0] at this
  refine this.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) (by positivity : 0 < T/4))]
    with t ht
  simp only [phi, b1 t ht, one_mul, amount]

/-- A sequence of cut-off functions that decreases to the function that is `1` for `r ≤ 0` and `0` for
`r > 0`. -/
def cut (n : ℕ) (r : ℝ) : ℝ := 1 - Real.smoothTransition (((n:ℝ) + 1) * r)

lemma cut_cut (n : ℕ) : Cut (cut n) (1 / ((n:ℝ) + 1)) where
  smooth := contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  anti := fun r r' h => sub_le_sub_left
    (Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by positivity))) _
  one := fun r hr => by
    rw [cut, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr), sub_zero]
  zero := fun r hr => by
    rw [cut, Real.smoothTransition.one_of_one_le, sub_self]
    rwa [div_le_iff₀' (by positivity)] at hr
  pos := by positivity

/-- For fixed `R` and `T`, for almost all `t ∈ (0,T)`:
`∫_{-R}^R |u-v| dx ≤ ∫_{-R-LT}^{R+LT} |u₀-v₀| dx`. -/
lemma fixed {C : ℝ} (hw : Measurable w) (w0 : ∀ p, 0 ≤ w p) (bw : ∀ p, |w p| ≤ M) (hQ : Measurable Q)
    (bQ : ∀ p, |Q p| ≤ L * w p) (hL : 0 ≤ L)
    (hS : ∀ φ, Test Upper φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper w Q φ) (hw₀ : Measurable w₀)
    (bw₀ : ∀ x, |w₀ x| ≤ C) {N : Set ℝ} (N0 : volume N = 0)
    (hN : ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |w (x, t) - w₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0))
    (hR : 0 < R) (hT : 0 < T) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∫ x in -R..R, w (x, t) ≤ ∫ x in -(R + L * T)..(R + L * T), w₀ x := by
  have S0 : 0 < R + L * T := by positivity
  -- `t₁ → 0` in the second step
  have one : ∀ n, ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      amount w (cut n) R L T t ≤ ∫ x, w₀ x * cut n (|x| - R - L * T) := by
    intro n
    obtain ⟨N', N0', h⟩ := step2 hw w0 bw hQ bQ hL hS (cut_cut n) hR hT
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp N0'] with t ht htT
    have lim := (amount_initial hw bw hw₀ bw₀ hN hL (cut_cut n) hR hT).mono_left
      (nhdsWithin_mono 0 (sdiff_subset_sdiff_right (subset_union_left (t := N')) :
        Ioi 0 \ (N ∪ N') ⊆ Ioi 0 \ N))
    have ne : (𝓝[Ioi 0 \ (N ∪ N')] (0:ℝ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun η hη => ?_)
      by_contra! hc
      have sub : Ioo 0 η ⊆ N ∪ N' := fun s hs => by
        by_contra hs'
        have := hc s ⟨hs.1, hs'⟩
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs.1] at this
        exact this.not_gt hs.2
      have := measure_mono_null sub (measure_union_null N0 N0')
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
      linarith
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT.1)] with s hs hst
    have hst' : s < t := hst
    exact h s ⟨⟨hs.1, hst'.trans htT.2⟩, fun h' => hs.2 (.inr h')⟩ t ⟨htT, ht⟩ hst'
  -- the sequence of cut-off functions
  have lim : Tendsto (fun n => ∫ x, w₀ x * cut n (|x| - R - L * T)) atTop
      (𝓝 (∫ x in -(R + L * T)..(R + L * T), w₀ x)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine tendsto_integral_of_dominated_convergence
      ((Icc (-(R + L * T + 1)) (R + L * T + 1)).indicator fun _ => C)
      (fun n => (hw₀.mul ((cut_cut n).smooth.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ Icc (-(R + L * T + 1)) (R + L * T + 1)
      · rw [indicator_of_mem hx, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (bw₀ x)
        rw [Real.norm_of_nonneg ((cut_cut n).nonneg _)]; exact (cut_cut n).le_one _
      · have h1 : R + L * T + 1 < |x| := not_le.mp fun h => hx (abs_le.mp h)
        have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := by
          simpa using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
        rw [indicator_of_notMem hx, (cut_cut n).zero _ (by linarith), mul_zero, norm_zero]
    · by_cases hx : x ∈ Icc (-(R + L * T)) (R + L * T)
      · have := abs_le.mpr hx
        simp only [indicator_of_mem hx, (cut_cut _).one (|x| - R - L * T) (by linarith), mul_one]
        exact tendsto_const_nhds
      · have h1 : R + L * T < |x| := not_le.mp fun h => hx (abs_le.mp h)
        rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (show 0 < |x| - R - L * T by linarith))] with n hn
        rw [(cut_cut n).zero _ hn.le, mul_zero]
  filter_upwards [ae_all_iff.mpr one] with t ht htT
  refine ge_of_tendsto' lim fun n => le_trans ?_ (ht n htT)
  -- the cut-off function is `1` on `[-R,R]`
  have ii : Integrable fun x => w (x, t) * cut n (|x| - R - L * (T - t)) := by
    have cc : Continuous fun x : ℝ => cut n (|x| - R - L * (T - t)) :=
      (cut_cut n).smooth.continuous.comp (by fun_prop)
    refine (cc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc
      (a := -(R + L * (T - t) + 1 / ((n:ℝ) + 1))) (b := R + L * (T - t) + 1 / ((n:ℝ) + 1)))
      fun x hx => (cut_cut n).zero _ ?_)).bdd_mul (c := M)
      (hw.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => bw _)
    have h1 := not_le.mp fun h => hx (abs_le.mp h)
    linarith
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc ∫ x in Ioc (-R) R, w (x, t) = ∫ x in Ioc (-R) R, w (x, t) * cut n (|x| - R - L * (T - t)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have h1 : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2⟩
        have h2 := mul_nonneg hL (sub_nonneg.mpr htT.2.le)
        rw [(cut_cut n).one _ (by linarith), mul_one]
    _ ≤ amount w (cut n) R L T t :=
        setIntegral_le_integral ii (Eventually.of_forall fun x => mul_nonneg (w0 _) ((cut_cut n).nonneg _))

lemma symmetric_primitive {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ B) :
    Continuous fun R : ℝ => ∫ x in -R..R, g x := by
  have ig : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable
      (Eventually.of_forall fun x => (bg x).trans (le_abs_self B))
  have c := intervalIntegral.continuous_primitive ig 0
  have : (fun R : ℝ => ∫ x in -R..R, g x) = fun R => (∫ x in 0..R, g x) - ∫ x in 0..(-R), g x :=
    funext fun R => (intervalIntegral.integral_interval_sub_left (ig _ _) (ig _ _)).symm
  rw [this]
  exact c.sub (c.comp continuous_neg)

/-- Rational numbers `r` and `s` that decrease to `R` and `t`. -/
lemma rational_limit {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) {R t : ℝ}
    (h : ∀ r s : ℚ, R < r → t < s → A r ≤ B (r + L * s)) : A R ≤ B (R + L * t) := by
  by_contra! hlt
  have o : IsOpen {p : ℝ × ℝ | B (p.1 + L * p.2) < A p.1} :=
    isOpen_lt (hB.comp (by fun_prop)) (hA.comp continuous_fst)
  obtain ⟨η, η0, hη⟩ := Metric.isOpen_iff.mp o (R, t) hlt
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (lt_add_of_pos_right R η0)
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (lt_add_of_pos_right t η0)
  have : ((r:ℝ), (s:ℝ)) ∈ Metric.ball (R, t) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr r1),
      abs_of_pos (sub_pos.mpr s1)]
    exact ⟨sub_lt_iff_lt_add'.mpr r2, sub_lt_iff_lt_add'.mpr s2⟩
  exact (h r s r1 s1).not_gt (hη this)

/-- One null set serves all rational `R` and `T`; then `T` decreases to `t`, and all real `R` follow by
continuity. -/
lemma all_radii {C : ℝ} (hw : Measurable w) (bw : ∀ p, |w p| ≤ M) (hw₀ : Measurable w₀)
    (bw₀ : ∀ x, |w₀ x| ≤ C)
    (h : ∀ R > 0, ∀ T > 0, ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      ∫ x in -R..R, w (x, t) ≤ ∫ x in -(R + L * T)..(R + L * T), w₀ x) :
    ∀ᵐ t : ℝ, 0 < t → ∀ R > 0,
      ∫ x in -R..R, w (x, t) ≤ ∫ x in -(R + L * t)..(R + L * t), w₀ x := by
  have rat : ∀ᵐ t : ℝ, ∀ r s : ℚ, 0 < (r:ℝ) → 0 < (s:ℝ) → t ∈ Ioo 0 (s:ℝ) →
      ∫ x in -(r:ℝ)..r, w (x, t) ≤ ∫ x in -(r + L * s)..(r + L * s), w₀ x := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ?_
    by_cases hr : 0 < (r:ℝ)
    · by_cases hs : 0 < (s:ℝ)
      · filter_upwards [h r hr s hs] with t ht _ _ using ht
      · exact Eventually.of_forall fun t _ h => absurd h hs
    · exact Eventually.of_forall fun t h => absurd h hr
  filter_upwards [rat] with t ht t0 R hR
  exact rational_limit (symmetric_primitive (g := fun x => w (x, t)) (B := M)
    (hw.comp (measurable_id.prodMk measurable_const)) fun x => bw (x, t)) (symmetric_primitive hw₀ bw₀)
    fun r s hr hs => ht r s (hR.trans hr) (t0.trans hs) ⟨t0, hs⟩

end Initial

/-! ### The theorem -/

variable {f : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {M L : ℝ}

/-- The inequality of the theorem. `L` is the maximum of `|f'|` on `[-M,M]`. -/
theorem contraction (hf : ContDiff ℝ 1 f) (hu₀ : Measurable u₀) (bu₀ : ∃ C, ∀ x, |u₀ x| ≤ C)
    (hv₀ : Measurable v₀) (bv₀ : ∃ C, ∀ x, |v₀ x| ≤ C) (hu : IsEntropySolution f u₀ u)
    (hv : IsEntropySolution f v₀ v) (bu : ∀ p ∈ Upper, |u p| ≤ M) (bv : ∀ p ∈ Upper, |v p| ≤ M)
    (hL : IsGreatest ((fun r => |deriv f r|) '' Icc (-M) M) L) :
    ∀ᵐ t : ℝ, 0 < t → ∀ R > 0,
      ∫ x in -R..R, |u (x, t) - v (x, t)| ≤ ∫ x in -(R + L * t)..(R + L * t), |u₀ x - v₀ x| := by
  have mU : MeasurableSet Upper := measurableSet_lt measurable_const measurable_snd
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bu (0, 1) (show (0:ℝ) < 1 from one_pos))
  have hL' : ∀ r ∈ Icc (-M) M, |deriv f r| ≤ L := fun r hr => hL.2 ⟨r, hr, rfl⟩
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL' 0 ⟨by linarith, M0⟩)
  obtain ⟨C, bu₀⟩ := bu₀
  obtain ⟨D, bv₀⟩ := bv₀
  -- only the values for `t > 0` matter
  let U := Upper.indicator u
  let V := Upper.indicator v
  have eU : ∀ p ∈ Upper, U p = u p := fun p hp => indicator_of_mem hp _
  have eV : ∀ p ∈ Upper, V p = v p := fun p hp => indicator_of_mem hp _
  have mUU : Measurable U := hu.meas.indicator mU
  have mVV : Measurable V := hv.meas.indicator mU
  have bd : ∀ {g : ℝ × ℝ → ℝ}, (∀ p ∈ Upper, |g p| ≤ M) → ∀ p, |Upper.indicator g p| ≤ M := by
    intro g hg p
    by_cases hp : p ∈ Upper
    · rw [indicator_of_mem hp]; exact hg p hp
    · rw [indicator_of_notMem hp, abs_zero]; exact M0
  have bU : ∀ p, |U p| ≤ M := bd bu
  have bV : ∀ p, |V p| ≤ M := bd bv
  have ent : ∀ {g : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ}, IsEntropySolution f g₀ g → ∀ k φ, Test Upper φ →
      (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper (fun p => |Upper.indicator g p - k|)
        (fun p => q f (Upper.indicator g p) k) φ := by
    intro g g₀ hg k φ hφ h0
    refine (hg.entropy k φ hφ h0).trans_eq (setIntegral_congr_fun mU fun p hp => ?_)
    simp only [indicator_of_mem hp]
  let w : ℝ × ℝ → ℝ := fun p => |U p - V p|
  let Q : ℝ × ℝ → ℝ := fun p => q f (U p) (V p)
  let w₀ : ℝ → ℝ := fun x => |u₀ x - v₀ x|
  have hw : Measurable w := (mUU.sub mVV).norm
  have hQ : Measurable Q := (q_continuous hf.continuous).measurable.comp (mUU.prodMk mVV)
  have hw₀ : Measurable w₀ := (hu₀.sub hv₀).norm
  have bw : ∀ p, |w p| ≤ 2 * M := fun p => by
    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [bU p, bV p])
  have bw₀ : ∀ x, |w₀ x| ≤ C + D := fun x => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (bu₀ x) (bv₀ x))
  have bQ : ∀ p, |Q p| ≤ L * w p := fun p =>
    Doubling.q_abs hf hL' (abs_le.mp (bU p)) (abs_le.mp (bV p))
  -- the initial values of `|u-v|`
  obtain ⟨N₁, N₁0, h₁⟩ := hu.initial
  obtain ⟨N₂, N₂0, h₂⟩ := hv.initial
  have hN : ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |w (x, t) - w₀ x|)
      (𝓝[Ioi 0 \ (N₁ ∪ N₂)] 0) (𝓝 0) := by
    intro R hR
    have s := ((h₁ R hR).mono_left (nhdsWithin_mono 0 (sdiff_subset_sdiff_right (subset_union_left (t := N₂)) :
        Ioi 0 \ (N₁ ∪ N₂) ⊆ Ioi 0 \ N₁))).add ((h₂ R hR).mono_left (nhdsWithin_mono 0
        (sdiff_subset_sdiff_right (subset_union_right (s := N₁)) : Ioi 0 \ (N₁ ∪ N₂) ⊆ Ioi 0 \ N₂)))
    rw [add_zero] at s
    refine squeeze_zero' (Eventually.of_forall fun t =>
      intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _) ?_ s
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ii : ∀ {g : ℝ → ℝ} {B : ℝ}, Measurable g → (∀ x, |g x| ≤ B) → IntervalIntegrable g volume (-R) R :=
      fun {g B} hg bg => (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable
        (Eventually.of_forall fun x => (bg x).trans (le_abs_self B))
    have sl : Measurable fun x : ℝ => (x, t) := measurable_id.prodMk measurable_const
    have j1 : IntervalIntegrable (fun x => |u (x, t) - u₀ x|) volume (-R) R :=
      ii (B := M + C) ((hu.meas.comp sl).sub hu₀).norm fun x => by
        rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (bu _ ht.1) (bu₀ x))
    have j2 : IntervalIntegrable (fun x => |v (x, t) - v₀ x|) volume (-R) R :=
      ii (B := M + D) ((hv.meas.comp sl).sub hv₀).norm fun x => by
        rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (bv _ ht.1) (bv₀ x))
    have j3 : IntervalIntegrable (fun x => |w (x, t) - w₀ x|) volume (-R) R :=
      ii (B := 2 * M + (C + D)) ((hw.comp sl).sub hw₀).norm fun x => by
        rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (bw _) (bw₀ x))
    rw [← intervalIntegral.integral_add j1 j2]
    refine intervalIntegral.integral_mono_on (by linarith) j3 (j1.add j2) fun x _ => ?_
    simp only [w, w₀, eU (x, t) ht.1, eV (x, t) ht.1]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [show u (x, t) - v (x, t) - (u₀ x - v₀ x) = (u (x, t) - u₀ x) - (v (x, t) - v₀ x) by ring]
    exact abs_sub _ _
  have main := all_radii (L := L) hw bw hw₀ bw₀ fun R hR T hT =>
    fixed hw (fun p => abs_nonneg _) bw hQ bQ L0
      (fun φ hφ h0 => Doubling.step1 hf mUU mVV bU bV hL' (ent hu) (ent hv) hφ h0)
      hw₀ bw₀ (measure_union_null N₁0 N₂0) hN hR hT
  filter_upwards [main] with t ht t0 R hR
  refine le_trans (le_of_eq ?_) (ht t0 R hR)
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [w, eU (x, t) t0, eV (x, t) t0]

/-- If `∫_{-R}^R |g| = 0`, then `g = 0` almost everywhere on `[-R,R]`. -/
lemma ae_zero {g : ℝ → ℝ} {B R : ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ B) (hR : 0 < R)
    (h : ∫ x in -R..R, |g x| ≤ 0) : ∀ᵐ x : ℝ, x ∈ Ioc (-R) R → g x = 0 := by
  have ii : IntegrableOn (fun x => |g x|) (Ioc (-R) R) :=
    (integrableOn_const (C := B) (by simp)).mono' hg.norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact bg x)
  rw [intervalIntegral.integral_of_le (by linarith)] at h
  have := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (g x)) ii).mp
    (le_antisymm h (integral_nonneg fun x => abs_nonneg _))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp this] with x hx hxR
  exact abs_eq_zero.mp (hx hxR)

/-- ana.conservation.kruzhkov.proof. The inequality, the uniqueness of the entropy solution, and the
dependence of `u` on `[-R,R]` at the time `t` only on `u₀` on `[-R-Lt,R+Lt]`. -/
theorem kruzhkov (hf : ContDiff ℝ 1 f) (hu₀ : Measurable u₀) (bu₀ : ∃ C, ∀ x, |u₀ x| ≤ C)
    (hv₀ : Measurable v₀) (bv₀ : ∃ C, ∀ x, |v₀ x| ≤ C) (hu : IsEntropySolution f u₀ u)
    (hv : IsEntropySolution f v₀ v) (bu : ∀ p ∈ Upper, |u p| ≤ M) (bv : ∀ p ∈ Upper, |v p| ≤ M)
    (hL : IsGreatest ((fun r => |deriv f r|) '' Icc (-M) M) L) :
    (∀ᵐ t : ℝ, 0 < t → ∀ R > 0,
      ∫ x in -R..R, |u (x, t) - v (x, t)| ≤ ∫ x in -(R + L * t)..(R + L * t), |u₀ x - v₀ x|) ∧
    (u₀ = v₀ → u =ᵐ[volume.restrict Upper] v) ∧
    (∀ᵐ t : ℝ, 0 < t → ∀ R > 0, (∀ x ∈ Icc (-(R + L * t)) (R + L * t), u₀ x = v₀ x) →
      ∀ᵐ x : ℝ, x ∈ Ioc (-R) R → u (x, t) = v (x, t)) := by
  have main := contraction hf hu₀ bu₀ hv₀ bv₀ hu hv bu bv hL
  have sl : ∀ t : ℝ, Measurable fun x : ℝ => (x, t) := fun t => measurable_id.prodMk measurable_const
  have bd : ∀ t > 0, ∀ x, |u (x, t) - v (x, t)| ≤ M + M := fun t ht x =>
    (abs_sub _ _).trans (add_le_add (bu _ ht) (bv _ ht))
  have dep : ∀ᵐ t : ℝ, 0 < t → ∀ R > 0, (∀ x ∈ Icc (-(R + L * t)) (R + L * t), u₀ x = v₀ x) →
      ∀ᵐ x : ℝ, x ∈ Ioc (-R) R → u (x, t) = v (x, t) := by
    have L0 : 0 ≤ L := by obtain ⟨⟨r, _, rfl⟩, _⟩ := hL; exact abs_nonneg _
    filter_upwards [main] with t ht t0 R hR he
    have S0 : 0 < R + L * t := by positivity
    have z : ∫ x in -(R + L * t)..(R + L * t), |u₀ x - v₀ x| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hx
      simp [he x hx]
    have := ae_zero (g := fun x => u (x, t) - v (x, t)) ((hu.meas.comp (sl t)).sub (hv.meas.comp (sl t)))
      (bd t t0) hR ((ht t0 R hR).trans_eq z)
    filter_upwards [this] with x hx hxR using sub_eq_zero.mp (hx hxR)
  refine ⟨main, fun e => ?_, dep⟩
  have mU : MeasurableSet Upper := measurableSet_lt measurable_const measurable_snd
  have ms : MeasurableSet (Upper ∩ {p | u p ≠ v p}) :=
    mU.inter (measurableSet_eq_fun hu.meas hv.meas).compl
  have null : volume (Upper ∩ {p | u p ≠ v p}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm ms, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right ms)]
    filter_upwards [dep] with t ht
    by_cases t0 : 0 < t
    · have all : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ Ioc (-((n:ℝ) + 1)) ((n:ℝ) + 1) → u (x, t) = v (x, t) :=
        ae_all_iff.mpr fun n => ht t0 _ (by positivity) fun x _ => by rw [e]
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [all] with x hx hxs
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have := abs_lt.mp hn
      exact hxs.2 (hx n ⟨by linarith [this.1], by linarith [this.2]⟩)
    · have : (fun x : ℝ => (x, t)) ⁻¹' (Upper ∩ {p | u p ≠ v p}) = ∅ := by
        ext x; exact iff_of_false (fun h => t0 h.1) (notMem_empty _)
      rw [this, measure_empty]; rfl
  refine (ae_restrict_iff' mU).mpr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with p hp hpU
  by_contra h
  exact hp ⟨hpU, h⟩

/-- Any two entropy solutions with the same initial values are equal almost everywhere. -/
theorem unique (hf : ContDiff ℝ 1 f) (hu₀ : Measurable u₀) (bu₀ : ∃ C, ∀ x, |u₀ x| ≤ C)
    (hu : IsEntropySolution f u₀ u) (hv : IsEntropySolution f u₀ v) : u =ᵐ[volume.restrict Upper] v := by
  obtain ⟨M₁, h₁⟩ := hu.bdd
  obtain ⟨M₂, h₂⟩ := hv.bdd
  have M0 : 0 ≤ max M₁ M₂ :=
    ((abs_nonneg _).trans (h₁ (0, 1) (show (0:ℝ) < 1 from one_pos))).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := ((isCompact_Icc (a := -max M₁ M₂) (b := max M₁ M₂)).image
    (hf.continuous_deriv le_rfl).abs).exists_isGreatest ((nonempty_Icc.mpr (by linarith)).image _)
  exact (kruzhkov hf hu₀ bu₀ hu₀ bu₀ hu hv (fun p hp => (h₁ p hp).trans (le_max_left _ _))
    (fun p hp => (h₂ p hp).trans (le_max_right _ _)) hL).2.1 rfl

end
end Arche.Lessons.ConservationLaws.Kruzhkov
