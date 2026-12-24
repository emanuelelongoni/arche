import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Arche.Lessons.ConservationLaws.Boundary

/-!
# Which jumps are allowed

The certificate of `ana.conservation.entropy-jump.proof`. The boundary terms are computed for the smooth
functions `η(a) = √((a-k)²+δ²)` and `Q(a) = ∫_k^a η'(r) f'(r) dr`, and then `δ → 0`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.EntropyJump
noncomputable section

variable {V : Set (ℝ × ℝ)} {u φ : ℝ × ℝ → ℝ} {I : Set ℝ} {s um up f : ℝ → ℝ} {k δ : ℝ}

/-! ### The smooth functions `η` and `Q` -/

/-- `η(a) = √((a-k)²+δ²)`. -/
def ent (k δ a : ℝ) : ℝ := √((a - k)^2 + δ^2)

/-- `η'(a)`. -/
def ent' (k δ a : ℝ) : ℝ := (a - k) / ent k δ a

/-- `Q(a) = ∫_k^a η'(r) f'(r) dr`. -/
def flux (f : ℝ → ℝ) (k δ a : ℝ) : ℝ := ∫ r in k..a, ent' k δ r * deriv f r

lemma ent_pos (hδ : 0 < δ) (a : ℝ) : 0 < ent k δ a := Real.sqrt_pos.mpr (by positivity)

lemma ent_smooth (hδ : 0 < δ) : ContDiff ℝ 1 (ent k δ) :=
  ContDiff.sqrt (by fun_prop) fun a => by positivity

lemma ent_deriv (hδ : 0 < δ) (a : ℝ) : HasDerivAt (ent k δ) (ent' k δ a) a := by
  have h : HasDerivAt (fun a => (a - k)^2 + δ^2) (2 * (a - k)) a := by
    simpa using (((hasDerivAt_id a).sub_const k).pow 2).add_const (δ^2)
  have := h.sqrt (by positivity)
  have e : ent' k δ a = 2 * (a - k) / (2 * √((a - k)^2 + δ^2)) := by
    rw [mul_div_mul_left _ _ two_ne_zero]; rfl
  rw [e]; exact this

lemma ent'_continuous (hδ : 0 < δ) : Continuous (ent' k δ) :=
  (continuous_id.sub continuous_const).div (ent_smooth hδ).continuous fun a => (ent_pos hδ a).ne'

lemma ent'_abs (k δ a : ℝ) : |ent' k δ a| ≤ 1 := by
  rw [ent', abs_div, ent, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])) (Real.sqrt_nonneg _)

lemma ent_bound (hδ : 0 < δ) (h1 : δ ≤ 1) (a : ℝ) : |ent k δ a| ≤ |a - k| + 1 := by
  rw [abs_of_pos (ent_pos hδ a), ent]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a - k), abs_nonneg (a - k)]

lemma flux_deriv (hf : ContDiff ℝ 1 f) (hδ : 0 < δ) (a : ℝ) :
    HasDerivAt (flux f k δ) (ent' k δ a * deriv f a) a := by
  have c : Continuous fun r => ent' k δ r * deriv f r :=
    (ent'_continuous hδ).mul (hf.continuous_deriv le_rfl)
  exact c.integral_hasStrictDerivAt k a |>.hasDerivAt

lemma flux_smooth (hf : ContDiff ℝ 1 f) (hδ : 0 < δ) : ContDiff ℝ 1 (flux f k δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun a => (flux_deriv hf hδ a).differentiableAt, ?_⟩
  rw [show deriv (flux f k δ) = _ from funext fun a => (flux_deriv hf hδ a).deriv]
  exact (ent'_continuous hδ).mul (hf.continuous_deriv le_rfl)

/-- For `a` in a bounded set, `Q(a)` is bounded independently of `δ`. -/
lemma flux_bound (hf : ContDiff ℝ 1 f) (k B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ δ a, |a| ≤ B → |flux f k δ a| ≤ C := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(|B| + |k|)) (b := |B| + |k|)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨neg_nonpos.mpr (by positivity), by positivity⟩)
  refine ⟨D * (|B| + |k|), by positivity, fun δ a ha => ?_⟩
  have ha' : |a| ≤ |B| := ha.trans (le_abs_self B)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := k) (b := a) (C := D)
    (f := fun r => ent' k δ r * deriv f r) fun r hr => by
      have hr' : |r| ≤ |B| + |k| := by
        have h2 := uIoc_subset_uIcc hr
        have := abs_le_max_abs_abs h2.1 h2.2
        refine this.trans (max_le ?_ ?_)
        · rcases min_choice k a with h | h <;> simp only [h] <;> linarith [abs_nonneg B, abs_nonneg k]
        · rcases max_choice k a with h | h <;> simp only [h] <;> linarith [abs_nonneg B, abs_nonneg k]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ent'_abs k δ r)).trans (hD r (abs_le.mp hr'))
  exact this.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) D0)

/-- `η(a) → |a-k|` for `δ → 0`. -/
lemma ent_tendsto {ε : ℕ → ℝ} (h : Tendsto ε atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun n => ent k (ε n) a) atTop (𝓝 |a - k|) := by
  have c : Continuous fun δ => ent k δ a := by unfold ent; fun_prop
  have := (c.tendsto 0).comp h
  simpa [ent, Real.sqrt_sq_eq_abs, Function.comp_def] using this

/-- `Q(a) → ∫_k^a sgn(r-k) f'(r) dr = q(a,k)` for `δ → 0`. -/
lemma flux_tendsto (hf : ContDiff ℝ 1 f) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0))
    (a : ℝ) : Tendsto (fun n => flux f k (ε n) a) atTop (𝓝 (q f a k)) := by
  have cf' := hf.continuous_deriv le_rfl
  have ftc : ∫ r in k..a, deriv f r = f a - f k :=
    intervalIntegral.integral_deriv_eq_sub' f rfl (fun x _ => hf.differentiable (by simp) x) cf'.continuousOn
  have e : ∫ r in k..a, Real.sign (a - k) * deriv f r = q f a k := by
    rw [intervalIntegral.integral_const_mul, ftc, q]
  rw [← e]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun r => ‖deriv f r‖)
    (Eventually.of_forall fun n => ((ent'_continuous (hε n)).mul cf').aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ent'_abs _ _ _))
    (cf'.norm.intervalIntegrable _ _) ?_
  have ne : ∀ᵐ r : ℝ, r ≠ k := by
    simpa using (measure_eq_zero_iff_ae_notMem (μ := volume)).mp (Real.volume_singleton (a := k))
  filter_upwards [ne] with r hr hra
  refine Tendsto.mul_const _ ?_
  have h0 : r - k ≠ 0 := sub_ne_zero.mpr hr
  have := (tendsto_const_nhds (x := r - k)).div (ent_tendsto (k := k) h r) (abs_ne_zero.mpr h0)
  have sg : Real.sign (a - k) = (r - k) / |r - k| := ?_
  · rw [sg]; exact this
  rcases le_total k a with hka | hka
  · rw [uIoc_of_le hka] at hra
    rw [abs_of_pos (sub_pos.mpr hra.1), div_self h0,
      Real.sign_of_pos (sub_pos.mpr (hra.1.trans_le hra.2))]
  · rw [uIoc_of_ge hka] at hra
    rw [abs_of_neg (sub_neg.mpr (hra.2.lt_of_ne hr)), div_neg, div_self h0,
      Real.sign_of_neg (sub_neg.mpr (hra.1.trans_le hra.2))]

/-! ### Step 1 -/

/-- `b_k = (q(u_-,k) - s'|u_- - k|) - (q(u_+,k) - s'|u_+ - k|)`. -/
def gap (f : ℝ → ℝ) (σ a b k : ℝ) : ℝ := (q f a k - σ * |a - k|) - (q f b k - σ * |b - k|)

/-- Step 1. The integral over both sides is `∫ b_k(t) φ(s(t),t) dt`. -/
theorem step1 (hf : ContDiff ℝ 1 f) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    (hVI : ∀ p ∈ V, p.2 ∈ I)
    (hu : ContDiffOn ℝ 1 u (leftOf s V)) (hu' : ContDiffOn ℝ 1 u (rightOf s V))
    (hm : ∀ t, (s t, t) ∈ V → Tendsto u (𝓝[leftOf s V] (s t, t)) (𝓝 (um t)))
    (hp : ∀ t, (s t, t) ∈ V → Tendsto u (𝓝[rightOf s V] (s t, t)) (𝓝 (up t)))
    (heq : ∀ p ∈ leftOf s V ∪ rightOf s V, dt u p + dx (fun p => f (u p)) p = 0) (k : ℝ)
    (hφ : Test V φ) :
    pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ
      = ∫ t in I, gap f (deriv s t) (um t) (up t) k * φ (s t, t) := by
  have oL := isOpen_leftOf hs.continuousOn hV hVI
  have oR := isOpen_rightOf hs.continuousOn hV hVI
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have ε1 : ∀ n, ε n ≤ 1 := fun n => by
    simpa [ε] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  have εl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- `η(u)_t + Q(u)_x = η'(u)(u_t + f'(u) u_x) = 0`
  have chain : ∀ {W : Set (ℝ × ℝ)}, IsOpen W → ContDiffOn ℝ 1 u W →
      (∀ p ∈ W, dt u p + dx (fun p => f (u p)) p = 0) → ∀ n, ∀ p ∈ W,
      dt (fun p => ent k (ε n) (u p)) p + dx (fun p => flux f k (ε n) (u p)) p = 0 := by
    intro W hW hh he n p hpW
    have d := ((hh.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hpW)).hasFDerivAt
    have e1 := ((ent_deriv (k := k) (ε0 n) (u p)).comp_hasFDerivAt p d).fderiv
    have e2 := ((flux_deriv (k := k) hf (ε0 n) (u p)).comp_hasFDerivAt p d).fderiv
    have e3 := (((hf.differentiable (by simp) (u p)).hasDerivAt).comp_hasFDerivAt p d).fderiv
    have := he p hpW
    simp only [Function.comp_def] at e1 e2 e3
    simp only [dt, dx, e1, e2, e3, _root_.smul_apply, smul_eq_mul] at this ⊢
    linear_combination ent' k (ε n) (u p) * this
  have lim : ∀ {S : Set (ℝ × ℝ)} {c : ℝ → ℝ} {g : ℝ → ℝ}, Continuous g →
      (∀ t, (s t, t) ∈ V → Tendsto u (𝓝[S] (s t, t)) (𝓝 (c t))) →
      ∀ t, (s t, t) ∈ V → Tendsto (fun p => g (u p)) (𝓝[S] (s t, t)) (𝓝 (g (c t))) :=
    fun hg h t ht => (hg.tendsto _).comp (h t ht)
  -- the second step of the proof of the jump condition, with `η(u)` and `Q(u)`
  let E : ℕ → ℝ → ℝ := fun n t => (flux f k (ε n) (um t) - deriv s t * ent k (ε n) (um t))
    - (flux f k (ε n) (up t) - deriv s t * ent k (ε n) (up t))
  have bd : ∀ n, IntegrableOn (fun p => ent k (ε n) (u p) * dt φ p + flux f k (ε n) (u p) * dx φ p) V ∧
      pair V (fun p => ent k (ε n) (u p)) (fun p => flux f k (ε n) (u p)) φ
        = ∫ t in I, E n t * φ (s t, t) := fun n =>
    have c1 := ent_smooth (k := k) (ε0 n)
    have c2 := flux_smooth (k := k) hf (ε0 n)
    boundary hI hs hV hVI (c1.comp_contDiffOn hu) (c2.comp_contDiffOn hu) (c1.comp_contDiffOn hu')
      (c2.comp_contDiffOn hu') (chain oL hu (fun p hp => heq p (.inl hp)) n)
      (chain oR hu' (fun p hp => heq p (.inr hp)) n) (lim c1.continuous hm) (lim c2.continuous hm)
      (lim c1.continuous hp) (lim c2.continuous hp) hφ
  -- `u` is bounded on the support of `φ`
  obtain ⟨B1, hB1⟩ := bounded_left hI hs hV hVI hu hm hφ.compact.isCompact hφ.sub
  obtain ⟨B2, hB2⟩ := bounded_right hI hs hV hVI hu' hp hφ.compact.isCompact hφ.sub
  have onSides : ∀ᵐ p ∂volume.restrict V, p ∈ leftOf s V ∪ rightOf s V := by
    refine (ae_restrict_iff' hV.measurableSet).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (curve_null hI hs.continuousOn)] with p hpc hpV
    rcases lt_trichotomy p.1 (s p.2) with h | h | h
    · exact .inl ⟨hpV, h⟩
    · exact absurd ⟨hVI p hpV, h⟩ hpc
    · exact .inr ⟨hpV, h⟩
  -- `δ → 0` over `V`
  have L1 : Tendsto (fun n => pair V (fun p => ent k (ε n) (u p)) (fun p => flux f k (ε n) (u p)) φ) atTop
      (𝓝 (pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ)) := by
    obtain ⟨C, C0, hC⟩ := flux_bound hf k (max B1 B2)
    have ib : Integrable fun p => (|max B1 B2| + |k| + 1) * ‖dt φ p‖ + C * ‖dx φ p‖ := by
      have j1 : Integrable (dt φ) := hφ.continuous_dt.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hφ.compact.isCompact fun p hp => dt_zero hp)
      have j2 : Integrable (dx φ) := hφ.continuous_dx.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hφ.compact.isCompact fun p hp => dx_zero hp)
      exact (j1.norm.const_mul _).add (j2.norm.const_mul _)
    refine tendsto_integral_of_dominated_convergence _ (fun n => (bd n).1.aestronglyMeasurable)
      ib.integrableOn (fun n => ?_) (Eventually.of_forall fun p =>
        ((ent_tendsto εl _).mul_const _).add ((flux_tendsto hf ε0 εl _).mul_const _))
    filter_upwards [onSides] with p hpS
    by_cases hpT : p ∈ tsupport φ
    · have hB : |u p| ≤ max B1 B2 := hpS.elim (fun h => (hB1 p h hpT).trans (le_max_left _ _))
        fun h => (hB2 p h hpT).trans (le_max_right _ _)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((ent_bound (ε0 n) (ε1 n) _).trans ?_) (norm_nonneg _)
        have := abs_sub (u p) k
        have := le_abs_self (max B1 B2)
        linarith
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _ _ hB) (norm_nonneg _)
    · simp [dt_zero hpT, dx_zero hpT]
  -- `δ → 0` on the curve
  have L2 : Tendsto (fun n => ∫ t in I, E n t * φ (s t, t)) atTop
      (𝓝 (∫ t in I, gap f (deriv s t) (um t) (up t) k * φ (s t, t))) := by
    let J := {t | t ∈ I ∧ (s t, t) ∈ tsupport φ}
    have hJ : IsCompact J := compact_times hs.continuousOn hVI hφ.compact.isCompact hφ.sub
    have hJI : J ⊆ I := fun t ht => ht.1
    let IV := {t | t ∈ I ∧ (s t, t) ∈ V}
    have hJV : J ⊆ IV := fun t ht => ⟨ht.1, hφ.sub ht.2⟩
    have z : ∀ t ∈ I, t ∉ J → φ (s t, t) = 0 := fun t ht h =>
      image_eq_zero_of_notMem_tsupport fun h' => h ⟨ht, h'⟩
    have c1 : ContinuousOn um IV := limit_continuousOn hI hs hV hu hm
    have c2 : ContinuousOn up IV := limit_continuousOn' hI hs hV hu' hp
    have c3 : ContinuousOn (deriv s) I := hs.continuousOn_deriv_of_isOpen hI le_rfl
    have cφ : ContinuousOn (fun t => φ (s t, t)) I :=
      hφ.smooth.continuous.comp_continuousOn (hs.continuousOn.prodMk continuousOn_id)
    obtain ⟨M1, hM1⟩ := hJ.exists_bound_of_continuousOn (c1.mono hJV)
    obtain ⟨M2, hM2⟩ := hJ.exists_bound_of_continuousOn (c2.mono hJV)
    obtain ⟨S, hS⟩ := hJ.exists_bound_of_continuousOn (c3.mono hJI)
    obtain ⟨C, C0, hC⟩ := flux_bound hf k (max M1 M2)
    let D := (C + |S| * (|max M1 M2| + |k| + 1)) + (C + |S| * (|max M1 M2| + |k| + 1))
    have cE : ∀ n, ContinuousOn (fun t => E n t * φ (s t, t)) IV := fun n =>
      have d1 := (ent_smooth (k := k) (ε0 n)).continuous
      have d2 := (flux_smooth (k := k) hf (ε0 n)).continuous
      have c3' := c3.mono (fun t (ht : t ∈ IV) => ht.1)
      (((d2.comp_continuousOn c1).sub (c3'.mul (d1.comp_continuousOn c1))).sub
        ((d2.comp_continuousOn c2).sub (c3'.mul (d1.comp_continuousOn c2)))).mul
        (cφ.mono fun t ht => ht.1)
    refine tendsto_integral_of_dominated_convergence (J.indicator fun t => D * ‖φ (s t, t)‖)
      (fun n => ?_) ?_ (fun n => ?_) (Eventually.of_forall fun t =>
        (((flux_tendsto hf ε0 εl _).sub ((ent_tendsto εl _).const_mul _)).sub
          ((flux_tendsto hf ε0 εl _).sub ((ent_tendsto εl _).const_mul _))).mul_const _)
    · exact ((((cE n).mono hJV).integrableOn_compact hJ).of_forall_sdiff_eq_zero hI.measurableSet
        fun t ht => by rw [z t ht.1 ht.2, mul_zero]).aestronglyMeasurable
    · refine ((integrable_indicator_iff hJ.measurableSet).mpr ?_).integrableOn
      exact (continuousOn_const.mul (cφ.mono hJI).norm).integrableOn_compact hJ
    · refine (ae_restrict_iff' hI.measurableSet).mpr (Eventually.of_forall fun t ht => ?_)
      by_cases h : t ∈ J
      · rw [indicator_of_mem h, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have one : ∀ a, |a| ≤ max M1 M2 → |flux f k (ε n) a - deriv s t * ent k (ε n) a|
            ≤ C + |S| * (|max M1 M2| + |k| + 1) := by
          intro a ha
          refine (abs_sub _ _).trans (add_le_add (hC _ _ ha) ?_)
          rw [abs_mul]
          refine mul_le_mul ((hS t h).trans (le_abs_self S))
            ((ent_bound (ε0 n) (ε1 n) _).trans ?_) (abs_nonneg _) (abs_nonneg _)
          have := abs_sub a k
          have := le_abs_self (max M1 M2)
          linarith
        exact (abs_sub _ _).trans (add_le_add (one _ ((hM1 t h).trans (le_max_left _ _)))
          (one _ ((hM2 t h).trans (le_max_right _ _))))
      · rw [indicator_of_notMem h, z t ht h]; simp
  exact tendsto_nhds_unique (L1.congr fun n => (bd n).2) L2

/-! ### Step 2 -/

/-- The linear function `ℓ` with `ℓ(a) = f(a)` and `ℓ(b) = f(b)`. -/
def chord (f : ℝ → ℝ) (a b k : ℝ) : ℝ := f a + (f b - f a) / (b - a) * (k - a)

/-- The condition of (a) at one time: the graph lies on the right side of the chord. -/
def Allowed (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (a < b → ∀ k ∈ Icc a b, chord f a b k ≤ f k) ∧ (b < a → ∀ k ∈ Icc b a, f k ≤ chord f a b k)

/-- `b_k` is `0` if `k` is not between the two values, and `± 2(f(k) - ℓ(k))` if it is. -/
lemma gap_iff {σ a b : ℝ} (h : σ * (b - a) = f b - f a) : (∀ k, 0 ≤ gap f σ a b k) ↔ Allowed f a b := by
  have ch : a ≠ b → ∀ k, chord f a b k = f a + σ * (k - a) := fun hne k => by
    rw [chord, ← h, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne.symm)]
  have above : ∀ k, a ≤ k → b ≤ k → gap f σ a b k = 0 := fun k ha hb => by
    rw [gap, q_of_le ha, q_of_le hb, abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith
  have below : ∀ k, k ≤ a → k ≤ b → gap f σ a b k = 0 := fun k ha hb => by
    rw [gap, q_of_ge ha, q_of_ge hb, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith
  have up : ∀ k, a ≤ k → k ≤ b → gap f σ a b k = 2 * (f k - (f a + σ * (k - a))) := fun k ha hb => by
    rw [gap, q_of_le ha, q_of_ge hb, abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith
  have down : ∀ k, b ≤ k → k ≤ a → gap f σ a b k = 2 * ((f a + σ * (k - a)) - f k) := fun k hb ha => by
    rw [gap, q_of_ge ha, q_of_le hb, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith
  constructor
  · intro h0
    refine ⟨fun hab k hk => ?_, fun hab k hk => ?_⟩
    · have := h0 k; rw [up k hk.1 hk.2] at this; rw [ch hab.ne]; linarith
    · have := h0 k; rw [down k hk.1 hk.2] at this; rw [ch hab.ne']; linarith
  · rintro ⟨h1, h2⟩ k
    rcases le_total a k with ha | ha <;> rcases le_total b k with hb | hb
    · exact (above k ha hb).ge
    · rcases (ha.trans hb).eq_or_lt with e | hab
      · subst e; simp [gap]
      · have := h1 hab k ⟨ha, hb⟩; rw [ch hab.ne] at this; rw [up k ha hb]; linarith
    · rcases (hb.trans ha).eq_or_lt with e | hab
      · subst e; simp [gap]
      · have := h2 hab k ⟨hb, ha⟩; rw [ch hab.ne'] at this; rw [down k hb ha]; linarith
    · exact (below k ha hb).ge

/-! ### Step 3 -/

/-- For a strictly convex flux only jumps downwards are allowed. -/
lemma allowed_convex (hc : StrictConvexOn ℝ univ f) {a b : ℝ} : Allowed f a b ↔ b ≤ a := by
  -- strictly between `a` and `b` the graph lies below the chord
  have below : ∀ {x y : ℝ}, x < y → ∀ k, x < k → k < y → (y - x) * f k < (y - k) * f x + (k - x) * f y := by
    intro x y hxy k h1 h2
    have hd : 0 < y - x := sub_pos.mpr hxy
    have := hc.2 (mem_univ x) (mem_univ y) hxy.ne (div_pos (sub_pos.mpr h2) hd)
      (div_pos (sub_pos.mpr h1) hd) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (y - k) / (y - x) * x + (k - x) / (y - x) * y = k by field_simp; ring] at this
    have e : (y - k) / (y - x) * f x + (k - x) / (y - x) * f y
      = ((y - k) * f x + (k - x) * f y) / (y - x) := by ring
    rw [e, lt_div_iff₀ hd] at this
    linarith
  constructor
  · intro h
    by_contra! hab
    have h1 := h.1 hab ((a+b)/2) ⟨by linarith, by linarith⟩
    have h2 := below hab ((a+b)/2) (by linarith) (by linarith)
    have hd : 0 < b - a := sub_pos.mpr hab
    rw [chord, show (f b - f a) / (b - a) * ((a+b)/2 - a) = (f b - f a)/2 by field_simp; ring] at h1
    nlinarith
  · refine fun hba => ⟨fun h => absurd h hba.not_gt, fun hab k hk => ?_⟩
    have ne : b - a ≠ 0 := (sub_neg.mpr hab).ne
    rcases hk.1.eq_or_lt with rfl | h1
    · rw [chord, div_mul_cancel₀ _ ne]; linarith
    rcases hk.2.eq_or_lt with rfl | h2
    · simp [chord]
    have h3 := below hab k h1 h2
    have hd : 0 < a - b := sub_pos.mpr hab
    have e : chord f a b k = ((a - k) * f b + (k - b) * f a) / (a - b) := by
      rw [chord, eq_div_iff hd.ne', ← neg_sub a b, div_neg]; field_simp; ring
    rw [e, le_div_iff₀ hd]
    linarith

/-- ana.conservation.entropy-jump.proof. `I` is the interval `(α,β)`; any open set will do. -/
theorem entropy_jump (hf : ContDiff ℝ 1 f) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    (hVI : ∀ p ∈ V, p.2 ∈ I) (hcu : ∀ t ∈ I, (s t, t) ∈ V)
    (hu : ContDiffOn ℝ 1 u (leftOf s V)) (hu' : ContDiffOn ℝ 1 u (rightOf s V))
    (hm : ∀ t ∈ I, Tendsto u (𝓝[leftOf s V] (s t, t)) (𝓝 (um t)))
    (hp : ∀ t ∈ I, Tendsto u (𝓝[rightOf s V] (s t, t)) (𝓝 (up t)))
    (heq : ∀ p ∈ leftOf s V ∪ rightOf s V, dt u p + dx (fun p => f (u p)) p = 0)
    (hj : ∀ t ∈ I, deriv s t * (up t - um t) = f (up t) - f (um t)) :
    ((∀ k φ, Test V φ → (∀ p, 0 ≤ φ p) →
        0 ≤ pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ) ↔
      ∀ t ∈ I, Allowed f (um t) (up t)) ∧
    (StrictConvexOn ℝ univ f → ((∀ k φ, Test V φ → (∀ p, 0 ≤ φ p) →
        0 ≤ pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ) ↔ ∀ t ∈ I, up t ≤ um t)) := by
  have hm' : ∀ t, (s t, t) ∈ V → Tendsto u (𝓝[leftOf s V] (s t, t)) (𝓝 (um t)) := fun t ht =>
    hm t (hVI _ ht)
  have hp' : ∀ t, (s t, t) ∈ V → Tendsto u (𝓝[rightOf s V] (s t, t)) (𝓝 (up t)) := fun t ht =>
    hp t (hVI _ ht)
  have a : (∀ k φ, Test V φ → (∀ p, 0 ≤ φ p) →
        0 ≤ pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ) ↔
      ∀ t ∈ I, Allowed f (um t) (up t) := by
    -- `b_k` is continuous, so the integral is `≥ 0` for all `φ ≥ 0` iff `b_k ≥ 0`
    have sgn : ∀ k, (∀ φ, Test V φ → (∀ p, 0 ≤ φ p) →
        0 ≤ pair V (fun p => |u p - k|) (fun p => q f (u p) k) φ) ↔
        ∀ t ∈ I, 0 ≤ gap f (deriv s t) (um t) (up t) k := by
      intro k
      have eI : {t | t ∈ I ∧ (s t, t) ∈ V} = I := by
        ext t; exact ⟨fun h => h.1, fun h => ⟨h, hcu t h⟩⟩
      have c1 := eI ▸ limit_continuousOn hI hs hV hu hm'
      have c2 := eI ▸ limit_continuousOn' hI hs hV hu' hp'
      have c3 : ContinuousOn (deriv s) I := hs.continuousOn_deriv_of_isOpen hI le_rfl
      have cq : Continuous fun a => q f a k := (q_continuous hf.continuous).comp (continuous_id.prodMk continuous_const)
      have ca : Continuous fun a : ℝ => |a - k| := by fun_prop
      have cg : ContinuousOn (fun t => gap f (deriv s t) (um t) (up t) k) I :=
        ((cq.comp_continuousOn c1).sub (c3.mul (ca.comp_continuousOn c1))).sub
          ((cq.comp_continuousOn c2).sub (c3.mul (ca.comp_continuousOn c2)))
      constructor
      · intro h
        exact nonneg_on_curve hI hs.continuousOn hV hcu cg fun φ hφ h0 => by
          rw [← step1 hf hI hs hV hVI hu hu' hm' hp' heq k hφ]; exact h φ hφ h0
      · intro h φ hφ h0
        rw [step1 hf hI hs hV hVI hu hu' hm' hp' heq k hφ]
        exact setIntegral_nonneg hI.measurableSet fun t ht => mul_nonneg (h t ht) (h0 _)
    constructor
    · exact fun h t ht => (gap_iff (hj t ht)).mp fun k => (sgn k).mp (h k) t ht
    · exact fun h k => (sgn k).mpr fun t ht => (gap_iff (hj t ht)).mpr (h t ht) k
  exact ⟨a, fun hc => a.trans (forall₂_congr fun t _ => allowed_convex hc)⟩

end
end Arche.Lessons.ConservationLaws.EntropyJump
