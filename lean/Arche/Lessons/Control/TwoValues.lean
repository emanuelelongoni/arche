import Arche.Lessons.Control.BangBang
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
/-! # Controls that always use the full force (`ana.control.two-values.proof`)

The space `L²([0,T],ℝᵐ)` is `H T m`, the sum of `m` copies of `L²([0,T])`. As in the prose it is
identified with its dual space by the theorem of Riesz, so its weak topology is the weak-star
topology of `WeakDual ℝ (H T m)`. -/
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Control.TwoValues
open Shared Reachable BangBang
variable {n m : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}

/-! ### Step 1 -/

/-- The functional `φ` belongs to the class of the control `u`: `φ(g) = ⟨g,u⟩`. -/
def Rep (T : ℝ) (u : ℝ → V m) (φ : WeakDual ℝ (H T m)) : Prop :=
  ∀ g : H T m, φ g = ∑ i, ∫ t, g i t * u t i ∂mu T

/-- The set `F` of the classes of the admissible controls with the integral `y`. -/
def F (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (y : V n) :
    Set (WeakDual ℝ (H T m)) := {φ | ∃ u, Admissible T u ∧ reach A B T u = y ∧ Rep T u φ}

lemma memEntry {u : ℝ → V m} (hu : Admissible T u) (i : Fin m) :
    MemLp (fun t => u t i) 2 (mu T) := hu.isControl.entry i

lemma abs_ae {u : ℝ → V m} (hu : Admissible T u) (i : Fin m) : ∀ᵐ t ∂mu T, |u t i| ≤ 1 :=
  (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => hu.2 t ht i)

/-- The class of an admissible control, as an element of `L²`. -/
def cls {u : ℝ → V m} (hu : Admissible T u) : H T m :=
  WithLp.toLp 2 fun i => (memEntry hu i).toLp _

/-- An element of `L²`, as a functional. -/
def dual (x : H T m) : WeakDual ℝ (H T m) :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (H T m) x)

lemma dual_apply (x g : H T m) : dual x g = ∑ i, ∫ t, g i t * x i t ∂mu T := by
  change ⟪x, g⟫ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp)

lemma rep_cls {u : ℝ → V m} (hu : Admissible T u) : Rep T u (dual (cls hu)) := by
  intro g
  rw [dual_apply]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [(memEntry hu i).coeFn_toLp] with t h
  change g i t * ((memEntry hu i).toLp _ : Lp ℝ 2 (mu T)) t = _
  rw [h]

lemma Rep.unique {u : ℝ → V m} {φ ψ : WeakDual ℝ (H T m)} (h : Rep T u φ) (k : Rep T u ψ) :
    φ = ψ := DFunLike.ext _ _ fun g => (h g).trans (k g).symm

/-- `‖u‖ ≤ √(mT)`. -/
lemma norm_cls (hT : 0 ≤ T) {u : ℝ → V m} (hu : Admissible T u) : ‖cls hu‖ ≤ √(m * T) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i, ‖cls hu i‖ ^ 2 ≤ ∑ _i : Fin m, T := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← real_inner_self_eq_norm_sq]
        change ⟪(memEntry hu i).toLp _, (memEntry hu i).toLp _⟫ ≤ T
        rw [inner_toLp]
        have := integral_mono_ae ((memEntry hu i).integrable_mul (memEntry hu i))
          (integrable_const (1:ℝ)) ((abs_ae hu i).mono fun t h => by
            change u t i * u t i ≤ 1
            rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (u t i)])
        simpa [mu, hT] using this
    _ = m * T := by simp

/-- The function with the component `1_E` at `i` and the other components `0`. -/
def test (T : ℝ) (i : Fin m) {E : Set ℝ} (hE : MeasurableSet E) : H T m :=
  WithLp.toLp 2 (Pi.single i (indicatorConstLp 2 hE (measure_ne_top (mu T) E) (1:ℝ)))

lemma sum_test (i : Fin m) {E : Set ℝ} (hE : MeasurableSet E) (v : ℝ → Fin m → ℝ) :
    ∑ k, ∫ t, test T i hE k t * v t k ∂mu T = ∫ t in E, v t i ∂mu T := by
  rw [Finset.sum_eq_single i]
  · rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE)
      (hμs := measure_ne_top (mu T) E) (c := (1:ℝ))] with t h
    have e : test T i hE i = indicatorConstLp 2 hE (measure_ne_top (mu T) E) (1:ℝ) := by
      simp [test]
    rw [e, h]
    by_cases ht : t ∈ E <;> simp [ht]
  · intro k _ ne
    have e : test T i hE k = 0 := by simp [test, ne]
    rw [e]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu T)] with t h
    rw [h]; simp
  · simp

lemma switchMem (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (η : V n)
    (i : Fin m) : MemLp (switch A B η i) 2 (mu T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (switchContinuous A B η i).continuousOn
  exact MemLp.of_bound (switchContinuous A B η i).aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))

/-- The row `j` of `e^{-sA}B`, an element of `L²`. -/
def row (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (j : Fin n) : H T m :=
  WithLp.toLp 2 fun i => (switchMem A B T (Pi.single j 1) i).toLp _

/-- The component `j` of the integral is the inner product with the row `j`. -/
lemma sum_row (hT : 0 ≤ T) {u : ℝ → V m} (hu : Admissible T u) (j : Fin n) :
    ∑ i, ∫ t, row A B T j i t * u t i ∂mu T = reach A B T u j := by
  have h := dot_reach (A := A) (B := B) hT (Pi.single j 1) hu
  rw [single_one_dotProduct, integral_finsetSum _ fun i _ => productInt _ hu i] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [(switchMem A B T (Pi.single j 1) i).coeFn_toLp] with t h
  change ((switchMem A B T (Pi.single j 1) i).toLp _ : Lp ℝ 2 (mu T)) t * _ = _
  rw [h]

/-- A class contains an admissible control with the integral `y` exactly if its integrals over
measurable sets `E` lie between `-|E|` and `|E|` and the `n` equations hold. -/
lemma mem_F_iff (hT : 0 ≤ T) (y : V n) (φ : WeakDual ℝ (H T m)) : φ ∈ F A B T y ↔
    (∀ (i : Fin m) (E : Set ℝ) (hE : MeasurableSet E),
      -(mu T).real E ≤ φ (test T i hE) ∧ φ (test T i hE) ≤ (mu T).real E) ∧
    ∀ j, φ (row A B T j) = y j := by
  constructor
  · rintro ⟨u, hu, e, r⟩
    refine ⟨fun i E hE => ?_, fun j => by rw [r, sum_row hT hu, e]⟩
    rw [r, sum_test i hE u, ← abs_le]
    have := norm_setIntegral_le_of_norm_le_const_ae' (μ := mu T) (s := E) (C := 1)
      (f := fun t => u t i) (measure_lt_top _ _) ((abs_ae hu i).mono fun t h _ => h)
    simpa using this
  · rintro ⟨h, k⟩
    let x : H T m := (InnerProductSpace.toDual ℝ (H T m)).symm (WeakDual.toStrongDual φ)
    have ex : φ = dual x := by
      change φ = StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (H T m) x)
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    have xint (i) : Integrable (x i) (mu T) := (Lp.memLp (x i)).integrable (by norm_num)
    have val (i) {E : Set ℝ} (hE : MeasurableSet E) : φ (test T i hE) = ∫ t in E, x i t ∂mu T := by
      rw [ex, dual_apply, sum_test i hE fun t i => x i t]
    have meas (i) := (Lp.stronglyMeasurable (x i)).measurable
    -- the sets where `uᵢ > 1` and where `uᵢ < -1` have measure `0`
    have up (i) : ∀ᵐ t ∂mu T, x i t ≤ 1 := atMostOne (xint i) (by
      rw [← val i (measurableSet_lt measurable_const (meas i))]
      exact (h i _ _).2)
    have low (i) : ∀ᵐ t ∂mu T, -x i t ≤ 1 := atMostOne (xint i).neg (by
      have hE : MeasurableSet {t | 1 < (-⇑(x i)) t} :=
        measurableSet_lt measurable_const (meas i).neg
      have := (h i _ hE).1
      rw [val i hE] at this
      simp only [Pi.neg_apply, integral_neg] at this ⊢
      linarith)
    -- change the function there
    let w : ℝ → V m := fun t i => max (-1) (min 1 (x i t))
    have we (i) : (fun t => w t i) =ᵐ[mu T] x i := by
      filter_upwards [up i, low i] with t h1 h2
      simp only [w]; rw [min_eq_right h1, max_eq_right (by linarith)]
    have wa : Admissible T w := ⟨(Measurable.of_eval fun i => measurable_const.max
      (measurable_const.min (meas i))).aestronglyMeasurable,
      fun t _ i => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have r : Rep T w φ := fun g => by
      rw [ex, dual_apply]
      exact Finset.sum_congr rfl fun i _ => integral_congr_ae
        ((we i).mono fun t h => by beta_reduce at h ⊢; rw [h])
    exact ⟨w, wa, funext fun j => by rw [← sum_row hT wa, ← r, k], r⟩

/-- The integral of a combination of two controls. -/
lemma reach_comb (hT : 0 ≤ T) {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) (a b : ℝ) :
    reach A B T (fun t => a • u t + b • v t) = a • reach A B T u + b • reach A B T v := by
  have i {w : ℝ → V m} (hw : IsControl T w) := int_exp (-A) hT ((hw.mulVec B).int hT)
  simp only [reach, mulVec_add, mulVec_smul]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_add ((i hu).smul a) ((i hv).smul b)

lemma rep_comb {u v : ℝ → V m} (hu : Admissible T u) (hv : Admissible T v)
    {φ ψ : WeakDual ℝ (H T m)} (ru : Rep T u φ) (rv : Rep T v ψ) (a b : ℝ) :
    Rep T (fun t => a • u t + b • v t) (a • φ + b • ψ) := by
  intro g
  change a * φ g + b * ψ g = _
  rw [ru, rv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have iu : Integrable (fun t => g i t * u t i) (mu T) :=
    (Lp.memLp (g i)).integrable_mul (memEntry hu i)
  have iv : Integrable (fun t => g i t * v t i) (mu T) :=
    (Lp.memLp (g i)).integrable_mul (memEntry hv i)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iu.const_mul a) (iv.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change a * (g i t * u t i) + b * (g i t * v t i) = g i t * (a * u t i + b * v t i)
  ring

/-- A change on a set of measure `0` does not change the integral. -/
lemma reach_congr (hT : 0 ≤ T) {u v : ℝ → V m} (h : ∀ᵐ t ∂mu T, u t = v t) :
    reach A B T u = reach A B T v := by
  rw [reach, reach, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (h.mono fun t e => by beta_reduce; rw [e])

/-- Each class in `F` contains a Borel measurable control with values between `-1` and `1`. -/
lemma nice (hT : 0 ≤ T) {y : V n} {φ : WeakDual ℝ (H T m)} (h : φ ∈ F A B T y) :
    ∃ u : ℝ → V m, Measurable u ∧ (∀ t i, |u t i| ≤ 1) ∧ reach A B T u = y ∧ Rep T u φ := by
  obtain ⟨u, hu, e, r⟩ := h
  obtain ⟨g, gm, hg⟩ := hu.1
  let w : ℝ → V m := fun t i => max (-1) (min 1 (g t i))
  have ae : ∀ᵐ t ∂mu T, w t = u t := by
    filter_upwards [hg, ae_all_iff.mpr (abs_ae hu)] with t h1 h2
    funext i
    simp only [w]
    rw [← h1, min_eq_right (abs_le.mp (h2 i)).2, max_eq_right (abs_le.mp (h2 i)).1]
  refine ⟨w, Measurable.of_eval fun i => measurable_const.max (measurable_const.min
    ((measurable_pi_apply i).comp gm.measurable)),
    fun t i => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    (reach_congr hT ae).trans e, fun g => (r g).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae.mono fun t h => by
    beta_reduce; rw [h])

/-- `F` is nonempty, convex and compact in the weak topology. -/
lemma compactConvex (hT : 0 ≤ T) {y : V n} (hy : y ∈ K A B T) :
    (F A B T y).Nonempty ∧ Convex ℝ (F A B T y) ∧ IsCompact (F A B T y) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := hy
    exact ⟨_, u, hu, e, rep_cls hu⟩
  · rintro φ ⟨u, hu, eu, ru⟩ ψ ⟨v, hv, ev, rv⟩ a b ha hb ab
    refine ⟨fun t => a • u t + b • v t, ⟨(hu.1.const_smul a).add (hv.1.const_smul b),
      fun t ht i => ?_⟩, ?_, fun g => ?_⟩
    · have h1 := abs_le.mp (hu.2 t ht i)
      have h2 := abs_le.mp (hv.2 t ht i)
      change |a * u t i + b * v t i| ≤ 1
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [reach_comb hT hu.isControl hv.isControl, eu, ev, ← add_smul, ab, one_smul]
    · exact rep_comb hu hv ru rv a b g
  · -- a closed subset of a ball, which is compact by the theorem of Banach and Alaoglu
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (H T m)) √(m * T)).of_isClosed_subset
      ?_ ?_
    · have e : F A B T y = {φ | (∀ (i : Fin m) (E : Set ℝ) (hE : MeasurableSet E),
          -(mu T).real E ≤ φ (test T i hE) ∧ φ (test T i hE) ≤ (mu T).real E) ∧
          ∀ j, φ (row A B T j) = y j} := Set.ext fun φ => mem_F_iff hT y φ
      rw [e]
      simp only [ofPred_and, ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun E =>
        isClosed_iInter fun hE => IsClosed.inter ?_ ?_) (isClosed_iInter fun j => ?_)
      · exact isClosed_le continuous_const (WeakDual.continuous_eval continuous_id _)
      · exact isClosed_le (WeakDual.continuous_eval continuous_id _) continuous_const
      · exact isClosed_eq (WeakDual.continuous_eval continuous_id _) continuous_const
    · rintro φ ⟨u, hu, -, r⟩
      rw [r.unique (rep_cls hu), mem_preimage, mem_closedBall_zero_iff]
      change ‖InnerProductSpace.toDual ℝ (H T m) (cls hu)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact norm_cls hT hu

/-! ### Step 2 -/

/-- Cut `[0,T]` into `N+1` intervals each of which contains a part of `E` with the same measure. -/
lemma cut (hT : 0 ≤ T) {E : Set ℝ} (hE : MeasurableSet E) (pos : 0 < (mu T).real E) (N : ℕ) :
    ∃ P : Fin (N+1) → Set ℝ, (∀ j, MeasurableSet (P j)) ∧ (∀ j, P j ⊆ E) ∧
      Pairwise (Function.onFun Disjoint P) ∧ ∀ j, (mu T).real (P j) = (mu T).real E / (N+1) := by
  let G : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, E.indicator (fun _ => (1:ℝ)) s ∂mu T
  have int (a b : ℝ) : IntervalIntegrable (E.indicator fun _ => (1:ℝ)) (mu T) a b :=
    ((integrable_const (1:ℝ)).indicator hE).intervalIntegrable
  have cont : Continuous G := intervalIntegral.continuous_primitive int 0
  have diff {a b : ℝ} (ab : a ≤ b) : G b - G a = (mu T).real (E ∩ Ioc a b) := by
    rw [intervalIntegral.integral_interval_sub_left (int _ _) (int _ _),
      intervalIntegral.integral_of_le ab, integral_indicator hE,
      Measure.restrict_restrict hE]
    simp
  have G0 : G 0 = 0 := intervalIntegral.integral_same
  have GT : G T = (mu T).real E := by
    have h := diff hT
    rw [G0, sub_zero] at h
    rw [h, measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (0:ℝ)))] with t h1 h2
    have : t ∈ Ioc 0 T := ⟨lt_of_le_of_ne h1.1 (Ne.symm h2), h1.2⟩
    exact ⟨fun h => h.1, fun h => ⟨h, this⟩⟩
  have mono : Monotone G := fun a b ab => sub_nonneg.mp (by rw [diff ab]; exact measureReal_nonneg)
  have N0 : (0:ℝ) < N + 1 := by positivity
  let d := (mu T).real E / (N+1)
  have d0 : 0 < d := div_pos pos N0
  have ex (j : Fin (N+2)) : ∃ t, G t = j * d := by
    have hj : (j:ℝ) ≤ N + 1 := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    obtain ⟨t, -, h⟩ := intermediate_value_Icc hT cont.continuousOn
      (show (j:ℝ) * d ∈ Icc (G 0) (G T) by
        rw [G0, GT]
        refine ⟨by positivity, ?_⟩
        calc (j:ℝ) * d ≤ (N+1) * d := by gcongr
          _ = _ := mul_div_cancel₀ _ N0.ne')
    exact ⟨t, h⟩
  choose t ht using ex
  have inc : Monotone t := by
    refine (show StrictMono t from fun i j ij => mono.reflect_lt ?_).monotone
    rw [ht, ht]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast ij) d0
  refine ⟨fun j => E ∩ Ioc (t j.castSucc) (t j.succ), fun j => hE.inter measurableSet_Ioc,
    fun j => inter_subset_left, ?_, fun j => ?_⟩
  · refine (pairwise_disjoint_on _).mpr fun i j ij => disjoint_left.mpr fun s h1 h2 => ?_
    have := inc (show i.succ ≤ j.castSucc from ij)
    exact absurd h2.2.1 (not_lt.mpr (h1.2.2.trans this))
  · rw [← diff (inc j.castSucc_lt_succ.le), ht, ht]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast; ring

/-- On `N` disjoint sets of positive measure with `N` greater than `n` there is a step function,
not `0`, with values in `[-ε,ε]` for which the `n` integrals are `0`. -/
lemma change {N : ℕ} (hN : n < N) (P : Fin N → Set ℝ) (f : Fin n → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin N → ℝ, (∃ j, c j ≠ 0) ∧ (∀ j, |c j| ≤ ε) ∧
      ∀ l, ∑ j, c j * ∫ s in P j, f l s ∂mu T = 0 := by
  let v : Fin N → V n := fun j l => ∫ s in P j, f l s ∂mu T
  have dep : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  have pos : 0 < ∑ j, |c j| := Finset.sum_pos' (fun j _ => abs_nonneg _)
    ⟨k, Finset.mem_univ k, abs_pos.mpr hk⟩
  refine ⟨fun j => ε / (∑ j, |c j|) * c j, ⟨k, mul_ne_zero (by positivity) hk⟩, fun j => ?_,
    fun l => ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)) hε.le
  · have := congrFun hc l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]

/-- An extreme point of `F` has almost everywhere the values `1` and `-1`. -/
lemma extreme (hT : 0 ≤ T) {y : V n} {φ : WeakDual ℝ (H T m)}
    (hφ : φ ∈ (F A B T y).extremePoints ℝ) {u : ℝ → V m} (um : Measurable u)
    (ub : ∀ t i, |u t i| ≤ 1) (e : reach A B T u = y) (r : Rep T u φ) (i : Fin m) :
    ∀ᵐ t ∂mu T, |u t i| = 1 := by
  by_contra no
  have hu : Admissible T u := ⟨um.aestronglyMeasurable, fun t _ => ub t⟩
  have uim : Measurable fun t => u t i := (measurable_pi_apply i).comp um
  -- a set of positive measure on which `|uᵢ| ≤ 1-ε`
  obtain ⟨ε, ε0, pos⟩ : ∃ ε > 0, 0 < (mu T).real {t | |u t i| ≤ 1 - ε} := by
    by_contra! z
    apply no
    have z' (k : ℕ) : ∀ᵐ t ∂mu T, ¬ |u t i| ≤ 1 - 1/((k:ℝ)+1) := by
      have := le_antisymm (z (1/((k:ℝ)+1)) (by positivity)) measureReal_nonneg
      rw [measureReal_eq_zero_iff] at this
      exact measure_eq_zero_iff_ae_notMem.mp this
    filter_upwards [ae_all_iff.mpr z'] with t h1
    refine le_antisymm (ub t i) (le_of_forall_pos_lt_add fun δ hδ => ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    linarith [not_le.mp (h1 k)]
  set E := {t | |u t i| ≤ 1 - ε} with Edef
  have hE : MeasurableSet E := measurableSet_le uim.abs measurable_const
  have ε1 : ε ≤ 1 := by
    obtain ⟨t, ht⟩ : E.Nonempty := by
      by_contra em
      rw [not_nonempty_iff_eq_empty.mp em] at pos; simp at pos
    have : |u t i| ≤ 1 - ε := ht
    linarith [abs_nonneg (u t i)]
  obtain ⟨P, Pm, PE, disj, size⟩ := cut hT hE pos n
  obtain ⟨c, ⟨k, hk⟩, cε, cz⟩ := change (T := T) (Nat.lt_succ_self n) P
    (fun l => switch A B (Pi.single l 1) i) ε0
  let q : ℝ → ℝ := fun t => ∑ j, (P j).indicator (fun _ => c j) t
  have qon {j t} (h : t ∈ P j) : q t = c j := by
    simp only [q]
    rw [Finset.sum_eq_single j, indicator_of_mem h]
    · intro l _ ne
      exact indicator_of_notMem (fun h' => disjoint_left.mp (disj ne) h' h) _
    · simp
  have qoff {t} (h : ∀ j, t ∉ P j) : q t = 0 :=
    Finset.sum_eq_zero fun j _ => indicator_of_notMem (h j) _
  have qm : Measurable q :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (Pm j)
  -- the control `h` has the component `q` at `i` and the other components `0`
  let h : ℝ → V m := fun t => Pi.single i (q t)
  have hi (t) : h t i = q t := Pi.single_eq_same _ _
  have ho (t) {l} (a : l ≠ i) : h t l = 0 := Pi.single_eq_of_ne a _
  have hm : Measurable h := Measurable.of_eval fun l => by
    by_cases a : l = i
    · subst a; simpa only [hi] using qm
    · simp only [ho _ a]; exact measurable_const
  have qabs (t) : |q t| ≤ ε := by
    by_cases b : ∃ j, t ∈ P j
    · obtain ⟨j, b⟩ := b; rw [qon b]; exact cε j
    · push Not at b; rw [qoff b, abs_zero]; exact ε0.le
  have ha : Admissible T h := ⟨hm.aestronglyMeasurable, fun t _ l => by
    by_cases a : l = i
    · subst a; rw [hi]; exact (qabs t).trans ε1
    · rw [ho t a, abs_zero]; exact zero_le_one⟩
  -- its integral is `0`
  have hz : reach A B T h = 0 := by
    funext l
    have d := dot_reach (A := A) (B := B) hT (Pi.single l 1) ha
    rw [single_one_dotProduct] at d
    rw [d, Pi.zero_apply, ← cz l]
    have si (j) : Integrable (fun t => c j * (P j).indicator
        (switch A B (Pi.single l 1) i) t) (mu T) :=
      (((switchMem A B T (Pi.single l 1) i).integrable (by norm_num)).indicator (Pm j)).const_mul _
    simp only [← integral_indicator (Pm _), ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => si j]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [Finset.sum_eq_single i (fun l' _ a => by rw [ho t a, mul_zero]) (by simp), hi,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases b : t ∈ P j <;> simp [b, mul_comm]
  -- `u+h` and `u-h` belong to `F`
  let w (s : ℝ) : ℝ → V m := fun t => (1:ℝ) • u t + s • h t
  have wa {s : ℝ} (hs : |s| = 1) : Admissible T (w s) := by
    refine ⟨((um.const_smul (1:ℝ)).add (hm.const_smul s)).aestronglyMeasurable, fun t _ l => ?_⟩
    change |1 * u t l + s * h t l| ≤ 1
    rw [one_mul]
    by_cases a : l = i
    · subst a
      rw [hi]
      by_cases b : ∃ j, t ∈ P j
      · obtain ⟨j, b⟩ := b
        have h1 : |u t l| ≤ 1 - ε := PE j b
        calc |u t l + s * q t| ≤ |u t l| + |s * q t| := abs_add_le _ _
          _ = |u t l| + |q t| := by rw [abs_mul, hs, one_mul]
          _ ≤ 1 := by linarith [qabs t]
      · push Not at b
        rw [qoff b, mul_zero, add_zero]; exact ub t l
    · rw [ho t a, mul_zero, add_zero]; exact ub t l
  have wF {s : ℝ} (hs : |s| = 1) : dual (cls (wa hs)) ∈ F A B T y := by
    refine ⟨w s, wa hs, ?_, rep_cls _⟩
    rw [reach_comb hT hu.isControl ha.isControl, hz, smul_zero, add_zero, one_smul, e]
  have p1 : |(1:ℝ)| = 1 := abs_one
  have m1 : |(-1:ℝ)| = 1 := by simp
  -- `u` is their middle
  have mid : (1/2:ℝ) • dual (cls (wa p1)) + (1/2:ℝ) • dual (cls (wa m1)) = φ := by
    have c := rep_comb (wa p1) (wa m1) (rep_cls (wa p1)) (rep_cls (wa m1)) (1/2) (1/2)
    refine Rep.unique c ?_
    convert r using 1
    funext t l
    change 1/2 * (1 * u t l + 1 * h t l) + 1/2 * (1 * u t l + -1 * h t l) = u t l
    ring
  have same := (mem_extremePoints.mp hφ).2 _ (wF p1) _ (wF m1)
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, mid⟩
  -- but they are different: compare the integrals over one of the sets
  have v1 := rep_cls (wa p1) (test T i (Pm k))
  rw [same.1, r, sum_test i (Pm k) u, sum_test i (Pm k) (w 1)] at v1
  have iu : Integrable (fun t => u t i) (mu T) := (memEntry hu i).integrable (by norm_num)
  have iq : Integrable (fun t => q t) (mu T) := by
    simpa only [hi] using (memEntry ha i).integrable (by norm_num)
  have v2 : ∫ t in P k, w 1 t i ∂mu T = (∫ t in P k, u t i ∂mu T) + (mu T).real (P k) * c k := by
    have : ∀ t, w 1 t i = u t i + q t := fun t => by
      change 1 * u t i + 1 * h t i = _
      rw [hi, one_mul, one_mul]
    simp only [this]
    rw [integral_add iu.integrableOn iq.integrableOn,
      setIntegral_congr_fun (Pm k) (g := fun _ => c k) fun t ht => qon ht]
    simp
  rw [v2, size] at v1
  have : 0 < (mu T).real E / (n+1) := by positivity
  exact mul_ne_zero this.ne' hk (by linarith)

/-! ### Step 3 -/

/-- Part (a). -/
lemma values (hT : 0 ≤ T) {y : V n} (hy : y ∈ K A B T) :
    ∃ u, Admissible T u ∧ (∀ t i, u t i = 1 ∨ u t i = -1) ∧ reach A B T u = y := by
  rcases hT.eq_or_lt with rfl | pos
  · -- for `T = 0` every control will do
    obtain ⟨v, -, e⟩ := hy
    refine ⟨fun _ _ => 1, ⟨aestronglyMeasurable_const, by simp⟩, by simp, ?_⟩
    rw [← e, reach, reach, intervalIntegral.integral_same, intervalIntegral.integral_same]
  obtain ⟨ne, -, comp⟩ := compactConvex hT hy
  have : LocallyConvexSpace ℝ (WeakDual ℝ (H T m)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (H T m))))
  obtain ⟨φ, hφ⟩ := comp.extremePoints_nonempty ne
  obtain ⟨u, um, ub, e, r⟩ := nice hT hφ.1
  have one := ae_all_iff.mpr (extreme hT hφ um ub e r)
  let v : ℝ → V m := fun t i => if 0 < u t i then 1 else -1
  have val (t i) : v t i = 1 ∨ v t i = -1 := by simp only [v]; split_ifs <;> simp
  refine ⟨v, ⟨(Measurable.of_eval fun i => Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp um)) measurable_const measurable_const).aestronglyMeasurable,
    fun t _ i => by rcases val t i with h | h <;> rw [h] <;> norm_num⟩, val, ?_⟩
  rw [← e]
  refine reach_congr hT (one.mono fun t h => funext fun i => ?_)
  rcases eq_or_eq_neg_of_abs_eq (h i) with h | h <;> simp only [v] <;> rw [h] <;> norm_num

/-- ana.control.two-values.proof. (a) Each point of `K(T)` is the integral of a control with only
the values `1` and `-1`. (b) If `x₀ ≠ 0` can be steered to `0`, such a control does it in the least
time. -/
theorem twoValues (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T, 0 ≤ T → ∀ y ∈ K A B T, ∃ u, Admissible T u ∧ (∀ t i, u t i = 1 ∨ u t i = -1) ∧
      reach A B T u = y) ∧
    ∀ x₀ : V n, x₀ ≠ 0 → (Times A B x₀).Nonempty → ∃ T, 0 < T ∧ IsLeast (Times A B x₀) T ∧
      ∃ u, Admissible T u ∧ (∀ t i, u t i = 1 ∨ u t i = -1) ∧ Steers A B T u x₀ 0 := by
  refine ⟨fun T hT y hy => values hT hy, fun x₀ h0 ne => ?_⟩
  obtain ⟨T, pos, least⟩ := (bangBang (A := A) (B := B) h0).1 ne
  obtain ⟨u, hu, val, e⟩ := values pos.le ((times_iff pos.le).mp least.1)
  exact ⟨T, pos, least, u, hu, val, (((reachable A B).1 T pos.le x₀).1 u hu).mpr e⟩

end Arche.Lessons.Control.TwoValues
