import Arche.Lessons.Control.Shared
import Arche.Lessons.HilbertSpaces.Weak
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Control.Reachable
open Shared
variable {n m : ℕ} {T T' T₀ : ℝ}

/-- An admissible control on `[0,T]`: measurable, with all components between `-1` and `1`. -/
def Admissible (T : ℝ) (u : ℝ → V m) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, ∀ i, |u t i| ≤ 1

/-- The integral `∫₀ᵀ e^{-sA}Bu(s)ds`. -/
def reach (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (u : ℝ → V m) :
    V n := ∫ s in (0:ℝ)..T, exp (s • -A) *ᵥ (B *ᵥ u s)

/-- The set `K(T)`. -/
def K (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) : Set (V n) :=
  {z | ∃ u, Admissible T u ∧ reach A B T u = z}

lemma Admissible.isControl {u : ℝ → V m} (h : Admissible T u) : IsControl T u :=
  MemLp.of_bound h.1 1 ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => h.2 t ht i))

lemma Admissible.mono {u : ℝ → V m} (h : Admissible T u) (le : T' ≤ T) : Admissible T' u :=
  ⟨h.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl le) le_rfl),
    fun t ht => h.2 t ⟨ht.1, ht.2.trans le⟩⟩

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

lemma Admissible.int (hT : 0 ≤ T) {u : ℝ → V m} (h : Admissible T u) :
    IntervalIntegrable (fun s => exp (s • -A) *ᵥ (B *ᵥ u s)) volume 0 T :=
  int_exp (-A) hT ((h.isControl.mulVec B).int hT)

/-! ### Step 1 -/

/-- Step 1. The factor `e^{TA}` is invertible. -/
lemma steering (hT : 0 ≤ T) (x₀ : V n) {u : ℝ → V m} (h : Admissible T u) :
    state A B u x₀ T = 0 ↔ reach A B T u = -x₀ := by
  rw [state_eq A B x₀ hT h.isControl, reach]
  constructor
  · intro e
    have := congrArg (fun v => exp (T • -A) *ᵥ v) e
    have inv := exp_neg_mul (-A) T
    rw [neg_neg] at inv
    beta_reduce at this
    rw [mulVec_mulVec _ (exp (T • -A)), inv, one_mulVec, mulVec_zero] at this
    exact (neg_eq_of_add_eq_zero_right this).symm
  · intro e; rw [e, add_neg_cancel, mulVec_zero]

/-! ### Step 2 -/

lemma convex (hT : 0 ≤ T) : Convex ℝ (K A B T) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb ab
  refine ⟨fun t => a • u t + b • v t, ⟨(hu.1.const_smul a).add (hv.1.const_smul b),
    fun t ht i => ?_⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hu.2 t ht i) ha
    have h2 := mul_le_mul_of_nonneg_left (hv.2 t ht i) hb
    calc _ ≤ |a * u t i| + |b * v t i| := abs_add_le _ _
      _ = a * |u t i| + b * |v t i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ 1 := by linarith
  · simp only [reach, mulVec_add, mulVec_smul]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_add ((hu.int A B hT).smul a) ((hv.int A B hT).smul b)

lemma zero_mem : (0 : V n) ∈ K A B T :=
  ⟨fun _ => 0, ⟨aestronglyMeasurable_const, by simp⟩, by simp [reach]⟩

/-- Continue a control by `0`. -/
def extend (T : ℝ) (u : ℝ → V m) : ℝ → V m := (Icc 0 T).indicator u

lemma extend_admissible {u : ℝ → V m} (h : Admissible T u) (S : ℝ) :
    Admissible S (extend T u) := by
  refine ⟨((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr h.1).mono_measure
    Measure.restrict_le_self, fun t _ i => ?_⟩
  by_cases ht : t ∈ Icc 0 T
  · rw [extend, indicator_of_mem ht]; exact h.2 t ht i
  · rw [extend, indicator_of_notMem ht]; simp

lemma reach_extend (hT : 0 ≤ T) (u : ℝ → V m) : reach A B T (extend T u) = reach A B T u := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hT] at hs
  simp only [extend, indicator_of_mem hs]

lemma mono (hT : 0 ≤ T) (le : T ≤ T') : K A B T ⊆ K A B T' := by
  rintro _ ⟨u, hu, rfl⟩
  have ad := extend_admissible hu T'
  refine ⟨extend T u, ad, ?_⟩
  have i := ad.int A B (hT.trans le)
  have hm : T ∈ uIcc 0 T' := by rw [uIcc_of_le (hT.trans le)]; exact ⟨hT, le⟩
  rw [← reach_extend A B hT u, reach, reach, ← intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set (uIcc_subset_uIcc_left hm)) (i.mono_set (uIcc_subset_uIcc_right hm))]
  have z : ∫ s in T..T', exp (s • -A) *ᵥ (B *ᵥ extend T u s) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le le] at hs
    rw [extend, indicator_of_notMem fun h : s ∈ Icc 0 T => absurd h.2 (not_le.mpr hs.1),
      mulVec_zero, mulVec_zero]
  rw [z, add_zero]

/-- The number `c` with `|e^{-sA}Bv| ≤ c` for `0 ≤ s ≤ T₀` and `|vᵢ| ≤ 1`. -/
lemma constant (T₀ : ℝ) : ∃ c ≥ 0, ∀ s ∈ Icc 0 T₀, ∀ v : V m, (∀ i, |v i| ≤ 1) →
    ‖exp (s • -A) *ᵥ (B *ᵥ v)‖ ≤ c := by
  have cont : Continuous fun x : ℝ × V m => exp (x.1 • -A) *ᵥ (B *ᵥ x.2) :=
    ((exp_continuous (-A)).comp continuous_fst).matrix_mulVec
      (continuous_const.matrix_mulVec continuous_snd)
  obtain ⟨c, hc⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : V m) 1)).exists_bound_of_continuousOn
    (s := Icc 0 T₀ ×ˢ Metric.closedBall 0 1) cont.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun s hs v hv => (hc (s, v) ⟨hs, ?_⟩).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hv

/-- The integrals over `[0,T]` and `[0,T']` of one admissible control differ by at most
`c|T-T'|`. -/
lemma differ {c : ℝ} (hc : ∀ s ∈ Icc 0 T₀, ∀ v : V m, (∀ i, |v i| ≤ 1) →
    ‖exp (s • -A) *ᵥ (B *ᵥ v)‖ ≤ c) (hT : T ∈ Icc 0 T₀) (hT' : T' ∈ Icc 0 T₀) {u : ℝ → V m}
    (hu : Admissible T₀ u) : ‖reach A B T u - reach A B T' u‖ ≤ c * |T - T'| := by
  have i := hu.int A B (hT.1.trans hT.2)
  have sub : ∀ {S}, S ∈ Icc 0 T₀ → uIcc 0 S ⊆ uIcc 0 T₀ := fun hS =>
    uIcc_subset_uIcc_left (by rw [uIcc_of_le (hS.1.trans hS.2)]; exact hS)
  rw [reach, reach, intervalIntegral.integral_interval_sub_left (i.mono_set (sub hT))
    (i.mono_set (sub hT'))]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have hs' : s ∈ Icc 0 T₀ := by
    have := uIoc_subset_uIcc hs
    exact ⟨(le_min hT'.1 hT.1).trans this.1, this.2.trans (max_le hT'.2 hT.2)⟩
  exact hc s hs' _ (hu.2 s hs')

lemma bounded (hT : 0 ≤ T) : ∃ R, ∀ y ∈ K A B T, ‖y‖ ≤ R := by
  obtain ⟨c, -, hc⟩ := constant A B T
  refine ⟨c * |T - 0|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := differ A B hc (right_mem_Icc.mpr hT) (left_mem_Icc.mpr hT) hu
  simpa [reach] using this

/-! The weak limit. The space `L²([0,T],ℝᵐ)` is the sum of `m` copies of `L²([0,T])`. -/

abbrev mu (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
abbrev H (T : ℝ) (m : ℕ) := PiLp 2 (fun _ : Fin m => Lp ℝ 2 (mu T))

lemma inner_toLp {f g : ℝ → ℝ} (hf : MemLp f 2 (mu T)) (hg : MemLp g 2 (mu T)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ t, f t * g t ∂mu T := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2, real_inner_eq_re_inner]
  simp [mul_comm]

/-- If the integral over the set `E` where `f > 1` is at most `|E|`, then `E` has measure `0`. -/
lemma atMostOne {f : ℝ → ℝ} (hf : Integrable f (mu T))
    (h : ∫ t in {t | 1 < f t}, f t ∂mu T ≤ (mu T).real {t | 1 < f t}) : ∀ᵐ t ∂mu T, f t ≤ 1 := by
  by_contra no
  have ne : mu T {t | 1 < f t} ≠ 0 := by
    intro z; apply no; rw [ae_iff]; simpa only [not_le] using z
  have := setIntegral_gt_gt zero_le_one hf.integrableOn ne
  linarith

/-- The set `K(T)` is closed: the weak limit of admissible controls is admissible, and the integral
is given by inner products with fixed functions. -/
lemma closed (hT : 0 ≤ T) : IsClosed (K A B T) := by
  refine IsSeqClosed.isClosed fun y z hy lim => ?_
  choose u hu e using hy
  have mem (k) (i) : MemLp (fun t => u k t i) 2 (mu T) := (hu k).isControl.entry i
  let U : ℕ → H T m := fun k => WithLp.toLp 2 fun i => (mem k i).toLp _
  have ae1 (k i) : ∀ᵐ t ∂mu T, |u k t i| ≤ 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => (hu k).2 t ht i)
  have bd (k) : ‖U k‖ ≤ √(∑ _i : Fin m,
      ((measureUnivNNReal (mu T) : ℝ)^((2 : ENNReal).toReal⁻¹) * 1)^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine Lp.norm_le_of_ae_bound (C := 1) zero_le_one ?_
    filter_upwards [(mem k i).coeFn_toLp, ae1 k i] with t h1 h2
    change ‖((mem k i).toLp _ : Lp ℝ 2 (mu T)) t‖ ≤ 1
    rw [h1]; exact h2
  obtain ⟨d, hd, x, wk⟩ := HilbertSpaces.Weak.weak (𝕜 := ℝ) U _ bd
  have single (i : Fin m) (g : Lp ℝ 2 (mu T)) (y : H T m) :
      ⟪(WithLp.toLp 2 (Pi.single i g) : H T m), y⟫ = ⟪g, y i⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  -- limits of the integrals of one component over a measurable set
  have comp (i : Fin m) {E : Set ℝ} (hE : MeasurableSet E) :
      Tendsto (fun k => ∫ t in E, u (d k) t i ∂mu T) atTop (𝓝 (∫ t in E, x i t ∂mu T)) := by
    have w := wk (WithLp.toLp 2 (Pi.single i
      (indicatorConstLp 2 hE (measure_ne_top (mu T) E) (1:ℝ))))
    simp only [single, L2.inner_indicatorConstLp_one] at w
    refine w.congr fun k => ?_
    exact integral_congr_ae (ae_restrict_of_ae (mem (d k) i).coeFn_toLp)
  have xi (i) : MemLp (x i) 2 (mu T) := Lp.memLp (x i)
  have xint (i) : Integrable (x i) (mu T) := (xi i).integrable (by norm_num)
  have meas (f : ℝ → ℝ) (hf : StronglyMeasurable f) : MeasurableSet {t | 1 < f t} :=
    measurableSet_lt measurable_const hf.measurable
  have up (i) : ∀ᵐ t ∂mu T, x i t ≤ 1 := by
    refine atMostOne (xint i) ?_
    refine le_of_tendsto' (comp i (meas _ (Lp.stronglyMeasurable (x i)))) fun k => ?_
    have := integral_mono_ae (μ := (mu T).restrict {t | 1 < x i t})
      ((mem (d k) i).integrable (by norm_num)).integrableOn (integrable_const 1)
      (ae_restrict_of_ae ((ae1 (d k) i).mono fun t h => (abs_le.mp h).2))
    simpa using this
  have low (i) : ∀ᵐ t ∂mu T, -x i t ≤ 1 := by
    refine atMostOne (xint i).neg ?_
    refine le_of_tendsto' (x := atTop) (f := fun k => ∫ t in {t | 1 < -x i t}, -u (d k) t i ∂mu T)
      ?_ fun k => ?_
    · simp only [integral_neg]
      exact (comp i (meas _ (Lp.stronglyMeasurable (x i)).neg)).neg
    · have := integral_mono_ae (μ := (mu T).restrict {t | 1 < -x i t})
        ((mem (d k) i).integrable (by norm_num)).neg.integrableOn (integrable_const 1)
        (ae_restrict_of_ae ((ae1 (d k) i).mono fun t h => by
          simp only [Pi.neg_apply]; linarith [(abs_le.mp h).1]))
      simpa using this
  -- change the limit on a set of measure zero
  let w : ℝ → V m := fun t i => max (-1) (min 1 (x i t))
  have we (i) : (fun t => w t i) =ᵐ[mu T] x i := by
    filter_upwards [up i, low i] with t h1 h2
    simp only [w]; rw [min_eq_right h1, max_eq_right (by linarith)]
  have wa : Admissible T w := by
    refine ⟨(Measurable.of_eval fun i => measurable_const.max
      (measurable_const.min (Lp.stronglyMeasurable (x i)).measurable)).aestronglyMeasurable,
      fun t _ i => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  refine ⟨w, wa, ?_⟩
  -- the components of the integral are inner products with fixed functions
  let φ : Fin n → Fin m → ℝ → ℝ := fun j i s => (exp (s • -A) * B) j i
  have φc (j i) : Continuous (φ j i) :=
    ((exp_continuous (-A)).matrix_mul continuous_const).matrix_elem j i
  have φm (j i) : MemLp (φ j i) 2 (mu T) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      (φc j i).continuousOn
    exact MemLp.of_bound (φc j i).aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))
  have form (v : ℝ → V m) (hv : Admissible T v) (j) :
      reach A B T v j = ∑ i, ∫ t, φ j i t * v t i ∂mu T := by
    rw [reach, integral_apply (hv.int A B hT), intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc,
      ← integral_finsetSum (f := fun i t => φ j i t * v t i) _
        fun i _ => (φm j i).integrable_mul (hv.isControl.entry i)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [mulVec_mulVec _ (exp (t • -A))]
    rfl
  have lim' : Tendsto (fun k => y (d k)) atTop (𝓝 (reach A B T w)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have := wk (WithLp.toLp 2 fun i => (φm j i).toLp _)
    simp only [PiLp.inner_apply, U, inner_toLp] at this
    rw [form w wa j]
    have lm : ∑ i, ∫ t, φ j i t * w t i ∂mu T =
        ∑ i, ⟪(φm j i).toLp (φ j i), x i⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [we i, (φm j i).coeFn_toLp] with t h1 h2
      rw [h2, h1]; simp [mul_comm]
    rw [lm]
    exact this.congr fun k => by rw [← e, form _ (hu _)]
  exact tendsto_nhds_unique lim' (lim.comp hd.tendsto_atTop)

lemma compact (hT : 0 ≤ T) : IsCompact (K A B T) := by
  obtain ⟨R, hR⟩ := bounded A B hT
  exact Metric.isCompact_of_isClosed_isBounded (closed A B hT)
    ((Metric.isBounded_closedBall (x := (0 : V n)) (r := R)).subset fun y hy =>
      mem_closedBall_zero_iff.mpr (hR y hy))

/-! ### Step 3 -/

/-- Near a point of `K(S)` there is a point of `K(T)`. -/
lemma near {c : ℝ} (hc : ∀ s ∈ Icc 0 T₀, ∀ v : V m, (∀ i, |v i| ≤ 1) →
    ‖exp (s • -A) *ᵥ (B *ᵥ v)‖ ≤ c) {S : ℝ} (hS : S ∈ Icc 0 T₀) (hT : T ∈ Icc 0 T₀)
    {z : V n} (hz : z ∈ K A B S) : ∃ y ∈ K A B T, ‖z - y‖ ≤ c * |S - T| := by
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨_, ⟨extend S u, extend_admissible hu T, rfl⟩, ?_⟩
  rw [← reach_extend A B hS.1 u]
  exact differ A B hc hS hT (extend_admissible hu T₀)

lemma limits (hT : 0 ≤ T) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (lt : Tendsto t atTop (𝓝 T))
    {z : ℕ → V n} (hz : ∀ k, z k ∈ K A B (t k)) {w : V n} (lz : Tendsto z atTop (𝓝 w)) :
    w ∈ K A B T := by
  obtain ⟨T₀, h₀⟩ := lt.bddAbove_range
  have hT₀ : T ≤ T₀ := le_of_tendsto' lt fun k => h₀ ⟨k, rfl⟩
  obtain ⟨c, -, hc⟩ := constant A B T₀
  choose y hy near using fun k => near A B hc ⟨ht k, h₀ ⟨k, rfl⟩⟩ ⟨hT, hT₀⟩ (hz k)
  refine (closed A B hT).mem_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall hy)
  have small : Tendsto (fun k => z k - y k) atTop (𝓝 0) := by
    refine squeeze_zero_norm near ?_
    simpa using ((lt.sub_const T).abs).const_mul c
  simpa using lz.sub small

/-! ### Step 4 -/

/-- Separate `zₖ` from a closed convex set `Cₖ`, and take a limit of the unit normals. -/
lemma normals {C : ℕ → Set (V n)} (cv : ∀ k, Convex ℝ (C k)) (cl : ∀ k, IsClosed (C k))
    (emp : ∀ k, (C k).Nonempty)
    {z : ℕ → V n} (hz : ∀ k, z k ∉ C k) {w : V n} (lz : Tendsto z atTop (𝓝 w)) :
    ∃ η : V n, η ≠ 0 ∧ ∀ (y : ℕ → V n) (y₀ : V n), (∀ k, y k ∈ C k) → Tendsto y atTop (𝓝 y₀) →
      η ⬝ᵥ y₀ ≤ η ⬝ᵥ w := by
  have ex (k) : ∃ η : V n, ‖η‖ = 1 ∧ ∀ y ∈ C k, η ⬝ᵥ y ≤ η ⬝ᵥ z k := by
    obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_closed_point (cv k) (cl k) (hz k)
    let ξ : V n := fun i => f (Pi.single i 1)
    have rep (y : V n) : f y = ξ ⬝ᵥ y := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_one (y i), ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    obtain ⟨y₁, hy₁⟩ := emp k
    have ne : ξ ≠ 0 := by
      intro z0
      have a := (h1 y₁ hy₁).trans h2
      rw [rep, rep, z0, zero_dotProduct, zero_dotProduct] at a
      exact lt_irrefl _ a
    refine ⟨‖ξ‖⁻¹ • ξ, by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)], fun y hy => ?_⟩
    rw [smul_dotProduct, smul_dotProduct, ← rep, ← rep]
    exact smul_le_smul_of_nonneg_left ((h1 y hy).trans h2).le (by positivity)
  choose η unit sep using ex
  obtain ⟨η₀, hη, φ, mono, lim⟩ := (isCompact_sphere (0 : V n) 1).tendsto_subseq
    (x := η) fun k => mem_sphere_zero_iff_norm.mpr (unit k)
  refine ⟨η₀, fun h => ?_, fun y y₀ hy ly => ?_⟩
  · rw [mem_sphere_zero_iff_norm, h, norm_zero] at hη; exact zero_ne_one hη
  · have dot {a : ℕ → V n} {a₀ : V n} (h : Tendsto a atTop (𝓝 a₀)) :
        Tendsto (fun k => η (φ k) ⬝ᵥ a (φ k)) atTop (𝓝 (η₀ ⬝ᵥ a₀)) :=
      ((continuous_fst.dotProduct continuous_snd).tendsto (η₀, a₀)).comp
        (lim.prodMk_nhds (h.comp mono.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' (dot ly) (dot lz) fun k => sep _ _ (hy _)

/-- A point with a supporting vector `η ≠ 0` is not an interior point. -/
lemma not_interior {C : Set (V n)} {η z : V n} (ne : η ≠ 0) (h : ∀ y ∈ C, η ⬝ᵥ y ≤ η ⬝ᵥ z) :
    z ∉ interior C := by
  intro hz
  have c : Tendsto (fun ε : ℝ => z + ε • η) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => z + ε • η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((c.eventually (mem_interior_iff_mem_nhds.mp hz)).and
    self_mem_nhdsWithin).exists
  have := h _ h1
  have pos : 0 < η ⬝ᵥ η := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => ne (dotProduct_self_eq_zero.mp e.symm)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  linarith [mul_pos (show (0:ℝ) < ε from h2) pos]

lemma interior (hT : 0 < T) {z : V n} (h : ∀ S, 0 ≤ S → S < T → z ∉ K A B S) :
    z ∉ _root_.interior (K A B T) := by
  let t : ℕ → ℝ := fun k => T - T / (k+1)
  have tI (k) : 0 ≤ t k ∧ t k < T := by
    have : T / ((k:ℝ)+1) ≤ T := div_le_self hT.le (by linarith [k.cast_nonneg (α := ℝ)])
    have : 0 < T / ((k:ℝ)+1) := by positivity
    constructor <;> simp only [t] <;> linarith
  have lt : Tendsto t atTop (𝓝 T) := by
    have := (tendsto_const_nhds (x := T)).sub
      ((tendsto_const_nhds (x := T)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1:ℝ)))))
    simpa [t] using this
  obtain ⟨η, ne, sep⟩ := normals (fun k => convex A B (tI k).1) (fun k => closed A B (tI k).1)
    (fun k => ⟨0, zero_mem A B⟩) (z := fun _ => z) (fun k => h _ (tI k).1 (tI k).2)
    tendsto_const_nhds
  refine not_interior ne ?_
  rintro _ ⟨u, hu, rfl⟩
  refine sep (fun k => reach A B (t k) u) _ (fun k => ⟨u, hu.mono (tI k).2.le, rfl⟩) ?_
  obtain ⟨c, -, hc⟩ := constant A B T
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => differ A B hc ⟨(tI k).1, (tI k).2.le⟩ (right_mem_Icc.mpr hT.le) hu) ?_)
  simpa using ((lt.sub_const T).abs).const_mul c

/-- ana.control.reachable.proof. Steering to `0`, and the properties of the sets `K(T)`. -/
theorem reachable :
    (∀ T, 0 ≤ T → ∀ x₀ : V n,
      (∀ u, Admissible T u → (Steers A B T u x₀ 0 ↔ reach A B T u = -x₀)) ∧
      ((∃ u, Admissible T u ∧ Steers A B T u x₀ 0) ↔ -x₀ ∈ K A B T)) ∧
    (∀ T, 0 ≤ T → Convex ℝ (K A B T) ∧ IsCompact (K A B T) ∧ 0 ∈ K A B T ∧
      ∀ T', T ≤ T' → K A B T ⊆ K A B T') ∧
    (∀ T, 0 ≤ T → ∀ (t : ℕ → ℝ) (z : ℕ → V n) (w : V n), (∀ k, 0 ≤ t k) →
      Tendsto t atTop (𝓝 T) → (∀ k, z k ∈ K A B (t k)) → Tendsto z atTop (𝓝 w) → w ∈ K A B T) ∧
    (∀ T, 0 < T → ∀ z ∈ _root_.interior (K A B T), ∃ T', 0 ≤ T' ∧ T' < T ∧ z ∈ K A B T') := by
  have a (T) (hT : 0 ≤ T) (x₀ : V n) (u) (hu : Admissible T u) :
      Steers A B T u x₀ 0 ↔ reach A B T u = -x₀ :=
    ⟨fun h => (steering A B hT x₀ hu).mp h.2, fun h => ⟨hu.isControl, (steering A B hT x₀ hu).mpr h⟩⟩
  refine ⟨fun T hT x₀ => ⟨a T hT x₀, exists_congr fun u => and_congr_right fun hu => a T hT x₀ u hu⟩,
    fun T hT => ⟨convex A B hT, compact A B hT, zero_mem A B, fun T' => mono A B hT⟩,
    fun T hT t z w ht lt hz lz => limits A B hT ht lt hz lz, fun T hT z hz => ?_⟩
  by_contra! no
  exact interior A B hT no hz

end Arche.Lessons.Control.Reachable
