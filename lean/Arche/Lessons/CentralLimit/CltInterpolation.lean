import Mathlib
import Arche.Lessons.CentralLimit.Moments
import Arche.Lessons.CentralLimit.Standardise

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.CltInterpolation

open Arche.Lessons.LimitTheorems
open Arche.Lessons.LimitTheorems.CltReplacement (S avg)
open Arche.Lessons.CentralLimit.Moments (γ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A smooth test with its first two derivatives, and a bound `c` for the derivatives. -/
structure Test (g g' g'' : ℝ → ℝ) (c : ℝ) : Prop where
  d1 : ∀ x, HasDerivAt g (g' x) x
  d2 : ∀ x, HasDerivAt g' (g'' x) x
  cont : Continuous g''
  b1 : ∀ x, |g' x| ≤ c
  b2 : ∀ x, |g'' x| ≤ c
  b3 : ∀ x y, |g'' x - g'' y| ≤ c * |x - y|

lemma tests {g : ℝ → ℝ} (hg : Weak.Smooth g) : ∃ g' g'' c, Test g g' g'' c := by
  obtain ⟨a, ha⟩ := hg.2 1 (by decide)
  obtain ⟨b, hb⟩ := hg.2 2 (by decide)
  obtain ⟨d, hd⟩ := hg.2 3 (by decide)
  have D (k : ℕ) (hk : k < 3) (x : ℝ) :
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g x) x := by
    rw [iteratedDeriv_succ]
    exact ((hg.1.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x).hasDerivAt
  refine ⟨iteratedDeriv 1 g, iteratedDeriv 2 g, max a (max b d), ?_, D 1 (by decide),
    hg.1.continuous_iteratedDeriv 2 (by norm_num), fun x => (ha x).trans (le_max_left _ _),
    fun x => (hb x).trans ((le_max_left _ _).trans (le_max_right _ _)), fun x y => ?_⟩
  · simpa using D 0 (by decide)
  · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (fun x _ => (D 2 (by decide) x).hasDerivWithinAt)
      (fun x _ => (hd x).trans ((le_max_right _ _).trans (le_max_right _ _)))
      convex_univ (mem_univ y) (mem_univ x)

variable {g g' g'' : ℝ → ℝ} {c : ℝ}

lemma Test.nonneg (t : Test g g' g'' c) : 0 ≤ c := (abs_nonneg _).trans (t.b1 0)
lemma Test.cg (t : Test g g' g'' c) : Continuous g :=
  continuous_iff_continuousAt.mpr fun x => (t.d1 x).continuousAt
lemma Test.cg' (t : Test g g' g'' c) : Continuous g' :=
  continuous_iff_continuousAt.mpr fun x => (t.d2 x).continuousAt
lemma Test.diff (t : Test g g' g'' c) (x y : ℝ) : |g'' x - g'' y| ≤ c * min 2 |x - y| := by
  rw [mul_min_of_nonneg _ _ t.nonneg]
  exact le_min (((abs_sub _ _).trans (add_le_add (t.b2 x) (t.b2 y))).trans_eq (by ring)) (t.b3 x y)

/-- The path from the normal variable to the sum. -/
def path (s z τ : ℝ) := √τ * s + √(1-τ) * z

/-- The mean of the test along the path; the normal variable lives on a second factor. -/
def φ (P : Measure Ω) (g : ℝ → ℝ) (s : Ω → ℝ) (τ : ℝ) :=
  ∫ p : Ω × ℝ, g (path (s p.1) p.2 τ) ∂P.prod γ

lemma idInt : Integrable (fun x : ℝ => x) γ := by simpa using Moments.powInt 1

/-- Step 1, continuity. -/
lemma phiCont (cg : Continuous g) {b : ℝ} (hb : ∀ x, |g x| ≤ b) {s : Ω → ℝ}
    (ms : Measurable s) : Continuous (φ P g s) := by
  refine continuous_of_dominated (bound := fun _ => b) (fun τ => ?_)
    (fun τ => Eventually.of_forall fun p => hb _) (integrable_const _)
    (Eventually.of_forall fun p => ?_)
  · unfold path; exact (cg.measurable.comp (by fun_prop)).aestronglyMeasurable
  · unfold path; fun_prop

/-- Step 1, the speed. -/
lemma speed (t : Test g g' g'' c) {b : ℝ} (hb : ∀ x, |g x| ≤ b) {s : Ω → ℝ}
    (ms : Measurable s) (is : Integrable s P) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasDerivAt (φ P g s)
      (1/2 * (∫ p : Ω × ℝ, g' (path (s p.1) p.2 τ) * (s p.1 / √τ) ∂P.prod γ) -
        1/2 * ∫ p : Ω × ℝ, g' (path (s p.1) p.2 τ) * (p.2 / √(1-τ)) ∂P.prod γ) τ := by
  have cg := t.cg
  have cg' := t.cg'
  have i1 : Integrable (fun p : Ω × ℝ => s p.1) (P.prod γ) := is.comp_fst γ
  have i2 : Integrable (fun p : Ω × ℝ => p.2) (P.prod γ) := idInt.comp_snd P
  have mp (u : ℝ) : Measurable (fun p : Ω × ℝ => path (s p.1) p.2 u) := by unfold path; fun_prop
  let η := min τ (1-τ) / 2
  have hη : 0 < η := by unfold η; have := lt_min h0 (sub_pos.mpr h1); positivity
  have e1 : η ≤ τ/2 := by unfold η; linarith [min_le_left τ (1-τ)]
  have e2 : η ≤ (1-τ)/2 := by unfold η; linarith [min_le_right τ (1-τ)]
  have inside (u : ℝ) (hu : u ∈ Metric.ball τ η) : η ≤ u ∧ η ≤ 1-u := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    constructor <;> linarith [hu.1, hu.2]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P.prod γ)
    (F := fun u p => g (path (s p.1) p.2 u))
    (F' := fun u p => g' (path (s p.1) p.2 u) * (1/(2*√u) * s p.1 + -1/(2*√(1-u)) * p.2))
    (bound := fun p => c / (2*√η) * (|s p.1| + |p.2|)) (Metric.ball_mem_nhds τ hη)
    (Eventually.of_forall fun u => (cg.measurable.comp (mp u)).aestronglyMeasurable)
    (Integrable.of_bound (cg.measurable.comp (mp τ)).aestronglyMeasurable b
      (Eventually.of_forall fun p => hb _))
    ((cg'.measurable.comp (mp τ)).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun p u hu => ?_) ((i1.abs.add i2.abs).const_mul _)
    (Eventually.of_forall fun p u hu => ?_)
  · refine h.2.congr_deriv ?_
    have j1 : Integrable (fun p : Ω × ℝ => g' (path (s p.1) p.2 τ) * (s p.1 / √τ)) (P.prod γ) :=
      (i1.div_const _).bdd_mul (cg'.measurable.comp (mp τ)).aestronglyMeasurable
        (Eventually.of_forall fun p => t.b1 _)
    have j2 : Integrable (fun p : Ω × ℝ => g' (path (s p.1) p.2 τ) * (p.2 / √(1-τ))) (P.prod γ) :=
      (i2.div_const _).bdd_mul (cg'.measurable.comp (mp τ)).aestronglyMeasurable
        (Eventually.of_forall fun p => t.b1 _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (j1.const_mul _) (j2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only []
    ring
  · obtain ⟨u1, u2⟩ := inside u hu
    have k1 : 1/(2*√u) ≤ 1/(2*√η) := by gcongr
    have k2 : 1/(2*√(1-u)) ≤ 1/(2*√η) := by gcongr
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (t.b1 _) (?_ : _ ≤ 1/(2*√η) * (|s p.1| + |p.2|)) (abs_nonneg _)
      t.nonneg).trans_eq (by ring)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/(2*√u)),
      abs_of_nonneg (by positivity : 0 ≤ 1/(2*√(1-u))), mul_add]
    gcongr
  · obtain ⟨u1, u2⟩ := inside u hu
    have r1 := (Real.hasDerivAt_sqrt (show u ≠ 0 by linarith)).mul_const (s p.1)
    have r2 := (((hasDerivAt_id' u).const_sub 1).sqrt (show 1-u ≠ 0 by linarith)).mul_const p.2
    exact (t.d1 _).comp u (r1.add r2)

/-- Step 2: the part of the normal variable, by parts for each fixed value of the sum. -/
lemma normalPart (t : Test g g' g'' c) {s : Ω → ℝ} (ms : Measurable s) {τ : ℝ} (h1 : τ < 1) :
    (∫ p : Ω × ℝ, g' (path (s p.1) p.2 τ) * (p.2 / √(1-τ)) ∂P.prod γ) =
      ∫ p : Ω × ℝ, g'' (path (s p.1) p.2 τ) ∂P.prod γ := by
  have cg' := t.cg'
  have cg'' := t.cont
  have mp : Measurable (fun p : Ω × ℝ => path (s p.1) p.2 τ) := by unfold path; fun_prop
  have r : √(1-τ) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr h1)).ne'
  have i : Integrable (fun p : Ω × ℝ => g' (path (s p.1) p.2 τ) * (p.2 / √(1-τ))) (P.prod γ) :=
    ((idInt.comp_snd P).div_const _).bdd_mul
      (cg'.measurable.comp mp).aestronglyMeasurable (Eventually.of_forall fun p => t.b1 _)
  have i' : Integrable (fun p : Ω × ℝ => g'' (path (s p.1) p.2 τ)) (P.prod γ) :=
    Integrable.of_bound (cg''.measurable.comp mp).aestronglyMeasurable c
      (Eventually.of_forall fun p => t.b2 _)
  rw [integral_prod _ i, integral_prod _ i']
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only []
  have cp : Continuous (fun x => path (s ω) x τ) := by unfold path; fun_prop
  have h := Moments.parts (k := fun x => g' (path (s ω) x τ))
    (k' := fun x => g'' (path (s ω) x τ) * √(1-τ))
    (fun x => (t.d2 _).comp x (by
      simpa [path] using ((hasDerivAt_id' x).const_mul (√(1-τ))).const_add (√τ * s ω)))
    (Integrable.of_bound (by fun_prop) c (Eventually.of_forall fun x => t.b1 _))
    ((Integrable.of_bound (by fun_prop) c (Eventually.of_forall fun x => t.b2 _)).mul_const _)
    (idInt.mul_bdd (by fun_prop) (Eventually.of_forall fun x => t.b1 _))
  rw [integral_mul_const] at h
  rw [← mul_div_cancel_right₀ (∫ x, g'' (path (s ω) x τ) ∂γ) r, ← h, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)

/-- The mean of the second derivative between `v` and `v+y`. -/
def between (g'' : ℝ → ℝ) (v y : ℝ) := ∫ θ in (0:ℝ)..1, g'' (v + θ*y)

lemma betweenCont (h : Continuous g'') : Continuous (Function.uncurry (between g'')) := by
  unfold between Function.uncurry
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

omit [IsProbabilityMeasure P] in
lemma betweenMeas (h : Continuous g'') {A B : Ω → ℝ} (a : Measurable A) (b : Measurable B) :
    Measurable (fun ω => between g'' (A ω) (B ω)) := by
  have m := (betweenCont h).measurable
  exact Measurable.comp (g := Function.uncurry (between g'')) (f := fun ω => (A ω, B ω)) m
    (a.prodMk b)

lemma betweenEq (t : Test g g' g'' c) (v y : ℝ) : g' (v+y) - g' v = y * between g'' v y := by
  have cg'' := t.cont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun θ : ℝ => g' (v+θ*y)) (f' := fun θ => g'' (v+θ*y) * y)
    (fun θ _ => (t.d2 _).comp θ (by simpa using ((hasDerivAt_id' θ).mul_const y).const_add v))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_mul_const] at h
  rw [between, mul_comm, h]
  simp

lemma betweenNear (t : Test g g' g'' c) (v y : ℝ) :
    |between g'' v y - g'' v| ≤ c * min 2 |y| := by
  have cg'' := t.cont
  have e : between g'' v y - g'' v = ∫ θ in (0:ℝ)..1, (g'' (v+θ*y) - g'' v) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [between]
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun θ => g'' (v+θ*y) - g'' v) (C := c * min 2 |y|) (fun θ hθ => by
      rw [uIoc_of_le zero_le_one] at hθ
      refine (t.diff _ _).trans (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) t.nonneg)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hθ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ.2)
  simpa using h

/-- The sum without the first summand, for a fixed value `z` of the normal variable. -/
def V (X : ℕ → Ω → ℝ) (n : ℕ) (τ z : ℝ) (ω : Ω) :=
  √τ * ((∑ i ∈ (Finset.range n).erase 0, X i ω) / √n) + √(1-τ) * z
/-- The first summand on its scale. -/
def Y (X : ℕ → Ω → ℝ) (n : ℕ) (τ : ℝ) (ω : Ω) := √τ / √n * X 0 ω

omit [MeasurableSpace Ω] in
lemma splitPath (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (τ z : ℝ) (ω : Ω) :
    path (avg X n ω) z τ = V X n τ z ω + Y X n τ ω := by
  unfold path avg V Y
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)]
  ring

omit [IsProbabilityMeasure P] in
lemma indepV {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (n : ℕ)
    (τ z : ℝ) : IndepFun (V X n τ z) (X 0) P := by
  have h := (ind.indepFun_finsetSum_of_notMem mx (s := (Finset.range n).erase 0) (i := 0)
    (by simp)).comp (show Measurable (fun x : ℝ => √τ * (x / √n) + √(1-τ) * z) by fun_prop)
      measurable_id
  convert h using 1
  · funext ω
    simp [V]
  · rfl

omit [IsProbabilityMeasure P] in
/-- Step 3: the part of the sum, for each fixed value `z` of the normal variable. -/
lemma sumPart (t : Test g g' g'' c) {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P) (ix : Integrable (X 0) P)
    (zero : (∫ ω, X 0 ω ∂P) = 0) {n : ℕ} (hn : 0 < n) {τ : ℝ} (h0 : 0 < τ) (z : ℝ) :
    (∫ ω, g' (path (avg X n ω) z τ) * (avg X n ω / √τ) ∂P) =
      ∫ ω, X 0 ω^2 * between g'' (V X n τ z ω) (Y X n τ ω) ∂P := by
  have cg' := t.cg'
  have ma : Measurable (avg X n) := by unfold avg; fun_prop
  have mV : Measurable (V X n τ z) := by unfold V; fun_prop
  have mp : Measurable (fun ω => path (avg X n ω) z τ) := by unfold path; fun_prop
  have ii (i : ℕ) : Integrable (X i) P := (same i).integrable_iff.mpr ix
  have r1 : √τ ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have r2 : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have iU (i : ℕ) : Integrable (fun ω => g' (path (avg X n ω) z τ) * X i ω) P :=
    (ii i).bdd_mul (cg'.measurable.comp mp).aestronglyMeasurable (Eventually.of_forall fun _ => t.b1 _)
  have iV : Integrable (fun ω => g' (V X n τ z ω) * X 0 ω) P :=
    (ii 0).bdd_mul (cg'.measurable.comp mV).aestronglyMeasurable (Eventually.of_forall fun _ => t.b1 _)
  have sym (i : ℕ) (hi : i ∈ Finset.range n) :
      (∫ ω, g' (path (avg X n ω) z τ) * X i ω ∂P) = ∫ ω, g' (path (avg X n ω) z τ) * X 0 ω ∂P :=
    Standardise.symmetry ind same (F := fun x y => g' (path (y/√n) z τ) * x)
      (by unfold Function.uncurry path; fun_prop) (Finset.mem_range.mp hi) hn
  have none : (∫ ω, g' (V X n τ z ω) * X 0 ω ∂P) = 0 := by
    have h := ((indepV mx ind n τ z).comp cg'.measurable measurable_id
      ).integral_fun_mul_eq_mul_integral (cg'.measurable.comp mV).aestronglyMeasurable
        (by fun_prop)
    simpa [Function.comp_def, zero] using h
  have one : (∫ ω, g' (path (avg X n ω) z τ) * (avg X n ω / √τ) ∂P) =
      √n / √τ * ∫ ω, g' (path (avg X n ω) z τ) * X 0 ω ∂P := by
    have e (ω : Ω) : g' (path (avg X n ω) z τ) * (avg X n ω / √τ) =
        (∑ i ∈ Finset.range n, g' (path (avg X n ω) z τ) * X i ω) / (√n * √τ) := by
      rw [← Finset.mul_sum]; unfold avg; field_simp
    simp_rw [e]
    rw [integral_div, integral_finsetSum _ fun i _ => iU i, Finset.sum_congr rfl sym]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    field_simp
  rw [one, ← sub_zero (∫ ω, g' (path (avg X n ω) z τ) * X 0 ω ∂P), ← none,
    ← integral_sub (iU 0) iV, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only []
  rw [← sub_mul, splitPath X hn, betweenEq t]
  unfold Y
  field_simp

/-- The bound for the speed. -/
def bound (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) :=
  c/2 * ∫ ω, (1 + X 0 ω^2) * min 2 (|X 0 ω| / √n) ∂P

omit [MeasurableSpace Ω] in
/-- The differences of second derivatives in step 4 are small. -/
lemma pointwise (t : Test g g' g'' c) (X : ℕ → Ω → ℝ) {n : ℕ} {τ : ℝ} (h1 : τ < 1) (v : ℝ)
    (ω : Ω) : ‖(X 0 ω^2 * between g'' v (Y X n τ ω) - X 0 ω^2 * g'' v) -
      (g'' (v + Y X n τ ω) - g'' v)‖ ≤ c * ((1 + X 0 ω^2) * min 2 (|X 0 ω| / √n)) := by
  have small : |Y X n τ ω| ≤ |X 0 ω| / √n := by
    unfold Y
    rw [abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr h1.le)
  have m := mul_le_mul_of_nonneg_left (min_le_min_left 2 small) t.nonneg
  have p := (betweenNear t v (Y X n τ ω)).trans m
  have q := t.diff (v + Y X n τ ω) v
  rw [add_sub_cancel_left] at q
  rw [← mul_sub, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (X 0 ω))]
  nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg (X 0 ω)), q.trans m]

/-- Step 4: the two parts almost cancel, for each fixed value `z` of the normal variable. -/
lemma cancel (t : Test g g' g'' c) {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P) (ix : Integrable (X 0) P)
    (zero : (∫ ω, X 0 ω ∂P) = 0) (iv : Integrable (fun ω => X 0 ω^2) P)
    (one : (∫ ω, X 0 ω^2 ∂P) = 1) {n : ℕ} (hn : 0 < n) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    (z : ℝ) : |(∫ ω, g' (path (avg X n ω) z τ) * (avg X n ω / √τ) ∂P) -
      ∫ ω, g'' (path (avg X n ω) z τ) ∂P| ≤ 2 * bound P X c n := by
  have cg'' := t.cont
  have mV : Measurable (V X n τ z) := by unfold V; fun_prop
  have mY : Measurable (Y X n τ) := by unfold Y; fun_prop
  have mB : Measurable (fun ω => between g'' (V X n τ z ω) (Y X n τ ω)) :=
    betweenMeas t.cont mV mY
  have mD : Measurable (fun ω => g'' (V X n τ z ω)) := cg''.measurable.comp mV
  have mU : Measurable (fun ω => g'' (V X n τ z ω + Y X n τ ω)) :=
    cg''.measurable.comp (mV.add mY)
  have bB (ω : Ω) : |between g'' (V X n τ z ω) (Y X n τ ω)| ≤ c := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun θ => g'' (V X n τ z ω + θ * Y X n τ ω)) (C := c) (fun θ _ => t.b2 _)
    simpa [between] using h
  have iB : Integrable (fun ω => X 0 ω^2 * between g'' (V X n τ z ω) (Y X n τ ω)) P :=
    iv.mul_bdd mB.aestronglyMeasurable (Eventually.of_forall bB)
  have iD : Integrable (fun ω => X 0 ω^2 * g'' (V X n τ z ω)) P :=
    iv.mul_bdd mD.aestronglyMeasurable (Eventually.of_forall fun _ => t.b2 _)
  have jD : Integrable (fun ω => g'' (V X n τ z ω)) P :=
    Integrable.of_bound mD.aestronglyMeasurable c (Eventually.of_forall fun _ => t.b2 _)
  have jU : Integrable (fun ω => g'' (V X n τ z ω + Y X n τ ω)) P :=
    Integrable.of_bound mU.aestronglyMeasurable c (Eventually.of_forall fun _ => t.b2 _)
  have free : (∫ ω, X 0 ω^2 * g'' (V X n τ z ω) ∂P) = ∫ ω, g'' (V X n τ z ω) ∂P := by
    have h := ((indepV mx ind n τ z).symm.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
      cg''.measurable).integral_fun_mul_eq_mul_integral (by fun_prop) mD.aestronglyMeasurable
    simpa [Function.comp_def, one] using h
  have eq : (∫ ω, g' (path (avg X n ω) z τ) * (avg X n ω / √τ) ∂P) -
      (∫ ω, g'' (path (avg X n ω) z τ) ∂P) =
      ∫ ω, (X 0 ω^2 * between g'' (V X n τ z ω) (Y X n τ ω) - X 0 ω^2 * g'' (V X n τ z ω)) -
        (g'' (V X n τ z ω + Y X n τ ω) - g'' (V X n τ z ω)) ∂P := by
    rw [sumPart t mx ind same ix zero hn h0 z,
      integral_sub (f := fun ω => X 0 ω^2 * between g'' (V X n τ z ω) (Y X n τ ω) -
        X 0 ω^2 * g'' (V X n τ z ω))
        (g := fun ω => g'' (V X n τ z ω + Y X n τ ω) - g'' (V X n τ z ω)) (iB.sub iD) (jU.sub jD),
      integral_sub iB iD, integral_sub jU jD, free]
    simp_rw [splitPath X hn]
    ring
  have i1 : Integrable (fun ω => c * ((1 + X 0 ω^2) * min 2 (|X 0 ω| / √n))) P := by
    refine (((integrable_const 1).add iv).mul_bdd (c := 2) (by fun_prop)
      (Eventually.of_forall fun ω => ?_)).const_mul c
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]
    exact min_le_left _ _
  rw [eq, bound, ← mul_assoc, mul_div_cancel₀ _ two_ne_zero, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun ω =>
    (X 0 ω^2 * between g'' (V X n τ z ω) (Y X n τ ω) - X 0 ω^2 * g'' (V X n τ z ω)) -
      (g'' (V X n τ z ω + Y X n τ ω) - g'' (V X n τ z ω))) i1
    (Eventually.of_forall fun ω => pointwise t X h1 (V X n τ z ω) ω)

/-- The central limit theorem for mean `0` and variance `1`. -/
lemma standard {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, IdentDistrib (X i) (X 0) P P) (ix : Integrable (X 0) P)
    (zero : (∫ ω, X 0 ω ∂P) = 0) (iv : Integrable (fun ω => X 0 ω^2) P)
    (one : (∫ ω, X 0 ω^2 ∂P) = 1) (g : ℝ → ℝ) (hg : Weak.Smooth g) :
    Tendsto (fun n => ∫ ω, g (avg X n ω) ∂P) atTop (𝓝 (∫ x, g x ∂γ)) := by
  obtain ⟨g', g'', c, t⟩ := tests hg
  obtain ⟨b, hb⟩ := hg.2 0 (by decide)
  simp only [iteratedDeriv_zero] at hb
  have cg := t.cg
  have cg' := t.cg'
  have cg'' := t.cont
  -- the bound tends to zero
  have lim : Tendsto (bound P X c) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => ∫ ω, (1 + X 0 ω^2) * min 2 (|X 0 ω| / √n) ∂P) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := P)]
      refine tendsto_integral_of_dominated_convergence (fun ω => (1 + X 0 ω^2) * 2)
        (fun n => by fun_prop) (((integrable_const 1).add iv).mul_const 2)
        (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (le_min (by norm_num) (by positivity)))]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · have h : Tendsto (fun n : ℕ => |X 0 ω| / √n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using ((tendsto_const_nhds (x := (2:ℝ))).min h).const_mul (1 + X 0 ω^2)
    have h := l.const_mul (c/2)
    rw [mul_zero] at h
    exact h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ms : Measurable (avg X n) := by unfold avg; fun_prop
  have is : Integrable (avg X n) P := by
    unfold avg
    exact (integrable_finsetSum _ fun i _ => (same i).integrable_iff.mpr ix).div_const _
  -- the mean value theorem on the path
  obtain ⟨τ, hτ, slope⟩ := exists_hasDerivAt_eq_slope (φ P g (avg X n)) _ zero_lt_one
    (phiCont cg hb ms).continuousOn (fun τ hτ => speed t hb ms is hτ.1 hτ.2)
  have e1 : φ P g (avg X n) 1 = ∫ ω, g (avg X n ω) ∂P := by
    simp only [φ, path, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]
    rw [integral_fun_fst (μ := P) (ν := γ) (fun ω => g (avg X n ω))]; simp
  have e0 : φ P g (avg X n) 0 = ∫ x, g x ∂γ := by
    simp only [φ, path, Real.sqrt_one, one_mul, sub_zero, Real.sqrt_zero, zero_mul, zero_add]
    rw [integral_fun_snd (μ := P) (ν := γ) g]; simp
  rw [e1, e0, sub_zero, div_one, normalPart t ms hτ.2] at slope
  rw [← slope]
  have mp : Measurable (fun p : Ω × ℝ => path (avg X n p.1) p.2 τ) := by unfold path; fun_prop
  have i1 : Integrable (fun p : Ω × ℝ => g' (path (avg X n p.1) p.2 τ) * (avg X n p.1 / √τ))
      (P.prod γ) := ((is.comp_fst γ).div_const _).bdd_mul
    (cg'.measurable.comp mp).aestronglyMeasurable (Eventually.of_forall fun p => t.b1 _)
  have i2 : Integrable (fun p : Ω × ℝ => g'' (path (avg X n p.1) p.2 τ)) (P.prod γ) :=
    Integrable.of_bound (cg''.measurable.comp mp).aestronglyMeasurable c
      (Eventually.of_forall fun p => t.b2 _)
  rw [← mul_sub, integral_prod_symm _ i1, integral_prod_symm _ i2,
    ← integral_sub i1.integral_prod_right i2.integral_prod_right, norm_mul]
  have h := norm_integral_le_of_norm_le (μ := γ)
    (f := fun z => (∫ ω, g' (path (avg X n ω) z τ) * (avg X n ω / √τ) ∂P) -
      ∫ ω, g'' (path (avg X n ω) z τ) ∂P) (integrable_const (2 * bound P X c n))
    (Eventually.of_forall fun z => cancel t mx ind same ix zero iv one hn hτ.1 hτ.2 z)
  rw [integral_const, probReal_univ, one_smul] at h
  rw [Real.norm_eq_abs] at h ⊢
  norm_num
  linarith

/-- prob.limits.clt.proof-by-interpolation. Follow the path from the normal variable to the sum;
its speed is at most `r_n`, which tends to zero. -/
theorem clt {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    Weak.CdfConv (fun n => P.map (S X m s n)) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) :=
  Standardise.reduce mx ind same hs mean variance fun _ => standard

end Arche.Lessons.CentralLimit.CltInterpolation
