import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic
/-!
# Linear systems with a control (`ana.control.system`): the common definitions

States and controls are functions `ℝ → V n` with `V n = Fin n → ℝ`.

* `IsControl T u`: `u` is measurable and square integrable on `[0,T]`.
* `state A B u x₀ t`: the state, given by the exponential and the integral.
* `ControllableIn A B T`: controllable in the time `T`.
* `Stable A`: all complex eigenvalues have negative real parts.
* `Prim T f f'`: on `[0,T]` the function `f` is the integral of `f'`; `VPrim`, `MPrim` say it for
  each entry of a vector or a matrix. The product rules in integrated form are `Prim.mul`,
  `VPrim.dot`, `MPrim.mulVec` and `VPrim.quadratic`.
* `system` collects the claims of the definition.
-/
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Shared

abbrev V (d : ℕ) := Fin d → ℝ
variable {n m k : ℕ} {T : ℝ}

/-! ## Definitions -/

/-- A control on `[0,T]`: measurable and square integrable. -/
def IsControl (T : ℝ) (u : ℝ → V m) : Prop := MemLp u 2 (volume.restrict (Icc 0 T))

/-- The state that belongs to the control `u` and the starting point `x₀`. -/
def state (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (u : ℝ → V m) (x₀ : V n)
    (t : ℝ) : V n :=
  exp (t • A) *ᵥ x₀ + ∫ s in (0:ℝ)..t, exp ((t - s) • A) *ᵥ (B *ᵥ u s)

/-- The control `u` steers `x₀` to `x₁` in the time `T`. -/
def Steers (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (u : ℝ → V m)
    (x₀ x₁ : V n) : Prop := IsControl T u ∧ state A B u x₀ T = x₁

/-- Controllable in the time `T`. -/
def ControllableIn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) : Prop :=
  ∀ x₀ x₁ : V n, ∃ u, Steers A B T u x₀ x₁

/-- All complex eigenvalues (zeros of the characteristic polynomial) have negative real parts. -/
def Stable (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → z.re < 0

/-! ## Functions that are integrals of their derivatives -/

/-- On `[0,T]` the function `f` is the integral of the integrable function `f'`. -/
structure Prim (T : ℝ) (f f' : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ T
  int : IntervalIntegrable f' volume 0 T
  eq : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0:ℝ)..t, f' s

namespace Prim
variable {f f' g g' : ℝ → ℝ}

lemma intOn (h : Prim T f f') {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable f' volume 0 t :=
  h.int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le h.nonneg]; exact Icc_subset_Icc le_rfl ht.2)

lemma mono (h : Prim T f f') {t : ℝ} (ht : t ∈ Icc 0 T) : Prim t f f' :=
  ⟨ht.1, h.intOn ht, fun s hs => h.eq s ⟨hs.1, hs.2.trans ht.2⟩⟩

lemma ac (h : Prim T f f') : AbsolutelyContinuousOnInterval f 0 T := by
  have k := h.int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 T :=
    (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (c.fun_add k).congr fun t ht => ?_
  rw [uIcc_of_le h.nonneg] at ht
  exact (h.eq t ht).symm

lemma continuousOn (h : Prim T f f') : ContinuousOn f (Icc 0 T) := by
  simpa [uIcc_of_le h.nonneg] using h.ac.continuousOn

/-- The derivative exists almost everywhere. -/
lemma ae (h : Prim T f f') : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (f' t) t := by
  filter_upwards [h.int.ae_hasDerivAt_integral] with t ht hm
  have m : t ∈ uIcc 0 T := by rw [uIcc_of_le h.nonneg]; exact Ioo_subset_Icc_self hm
  refine ((ht m 0 (by simp)).const_add (f 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with s hs using h.eq s (Ioo_subset_Icc_self hs)

lemma add (hf : Prim T f f') (hg : Prim T g g') :
    Prim T (fun t => f t + g t) (fun t => f' t + g' t) :=
  ⟨hf.nonneg, hf.int.add hg.int, fun t ht => by
    rw [intervalIntegral.integral_add (hf.intOn ht) (hg.intOn ht), hf.eq t ht, hg.eq t ht]; ring⟩

lemma const (hT : 0 ≤ T) (c : ℝ) : Prim T (fun _ => c) (fun _ => 0) :=
  ⟨hT, by simp, by simp⟩

lemma const_mul (hf : Prim T f f') (c : ℝ) : Prim T (fun t => c * f t) (fun t => c * f' t) :=
  ⟨hf.nonneg, hf.int.const_mul c, fun t ht => by
    rw [intervalIntegral.integral_const_mul, hf.eq t ht]; ring⟩

/-- The product rule in integrated form. -/
lemma mul (hf : Prim T f f') (hg : Prim T g g') :
    Prim T (fun t => f t * g t) (fun t => f' t * g t + f t * g' t) := by
  have cf : ContinuousOn f (uIcc 0 T) := by rw [uIcc_of_le hf.nonneg]; exact hf.continuousOn
  have cg : ContinuousOn g (uIcc 0 T) := by rw [uIcc_of_le hf.nonneg]; exact hg.continuousOn
  refine ⟨hf.nonneg, (hf.int.mul_continuousOn cg).add (hg.int.continuousOn_mul cf), fun t ht => ?_⟩
  have key := (hf.mono ht).ac.integral_deriv_mul_eq_sub (hg.mono ht).ac
  have e : (∫ x in (0:ℝ)..t, deriv f x * g x + f x * deriv g x) =
      ∫ x in (0:ℝ)..t, f' x * g x + f x * g' x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hf.mono ht).ae, (hg.mono ht).ae, (measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton (μ := volume) t))] with x h1 h2 h3 hx
    rw [uIoc_of_le ht.1] at hx
    have hx' : x ∈ Ioo 0 t := ⟨hx.1, lt_of_le_of_ne hx.2 h3⟩
    rw [(h1 hx').deriv, (h2 hx').deriv]
  rw [← e, key]; ring

lemma sum {ι : Type*} (s : Finset ι) {F F' : ι → ℝ → ℝ} (hT : 0 ≤ T)
    (h : ∀ i ∈ s, Prim T (F i) (F' i)) :
    Prim T (fun t => ∑ i ∈ s, F i t) (fun t => ∑ i ∈ s, F' i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hT 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma congr_deriv (hf : Prim T f f') (h : ∀ t, f' t = g' t) : Prim T f g' := by
  rwa [← funext h]

/-- A continuously differentiable function is the integral of its derivative. -/
lemma of_deriv (hT : 0 ≤ T) (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (c : ContinuousOn f' (Icc 0 T)) : Prim T f f' := by
  have i : IntervalIntegrable f' volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT]
  refine ⟨hT, i, fun t ht => ?_⟩
  have s : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun x hx => ((d x (s hx)).continuousWithinAt).mono s)
    (fun x hx => ((d x (s ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
    (i.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact s))]
  ring

/-- Where `f'` is continuous, the integral has the derivative `f'`. -/
lemma deriv_of_continuousOn (h : Prim T f f') (c : ContinuousOn f' (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (f' t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have d : HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, f' s) (f' t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (h.intOn ht)
      (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (c t ht)
  exact (d.const_add (f 0)).congr h.eq (h.eq t ht)

end Prim

/-- Each entry of `x` is the integral of that of `x'`. -/
def VPrim (T : ℝ) (x x' : ℝ → V n) : Prop := ∀ i, Prim T (fun t => x t i) (fun t => x' t i)

/-- Each entry of `P` is the integral of that of `P'`. -/
def MPrim (T : ℝ) (P P' : ℝ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ i j, Prim T (fun t => P t i j) (fun t => P' t i j)

lemma VPrim.congr_deriv {x x' y' : ℝ → V n} (h : VPrim T x x') (e : ∀ t, x' t = y' t) :
    VPrim T x y' := by rwa [← funext e]

lemma VPrim.continuousOn {x x' : ℝ → V n} (h : VPrim T x x') : ContinuousOn x (Icc 0 T) :=
  continuousOn_pi.mpr fun i => (h i).continuousOn

lemma VPrim.mono {x x' : ℝ → V n} (h : VPrim T x x') {t : ℝ} (ht : t ∈ Icc 0 T) : VPrim t x x' :=
  fun i => (h i).mono ht

/-- The product rule for `p(t)ᵀ y(t)`. -/
lemma VPrim.dot {x x' y y' : ℝ → V n} (hT : 0 ≤ T) (hx : VPrim T x x') (hy : VPrim T y y') :
    Prim T (fun t => x t ⬝ᵥ y t) (fun t => x' t ⬝ᵥ y t + x t ⬝ᵥ y' t) := by
  refine (Prim.sum Finset.univ hT fun i _ => (hx i).mul (hy i)).congr_deriv fun t => ?_
  simp [dotProduct, Finset.sum_add_distrib]

/-- The product rule for `P(t) x(t)`. -/
lemma MPrim.mulVec {P P' : ℝ → Matrix (Fin m) (Fin n) ℝ} {x x' : ℝ → V n} (hT : 0 ≤ T)
    (hP : MPrim T P P') (hx : VPrim T x x') :
    VPrim T (fun t => P t *ᵥ x t) (fun t => P' t *ᵥ x t + P t *ᵥ x' t) := fun i =>
  VPrim.dot hT (x := fun t => P t i) (x' := fun t => P' t i) (fun j => hP i j) hx

/-- The product rule for `x(t)ᵀ P(t) x(t)`. -/
lemma VPrim.quadratic {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ} {x x' : ℝ → V n} (hT : 0 ≤ T)
    (hP : MPrim T P P') (hx : VPrim T x x') :
    Prim T (fun t => x t ⬝ᵥ P t *ᵥ x t)
      (fun t => x' t ⬝ᵥ P t *ᵥ x t + x t ⬝ᵥ (P' t *ᵥ x t + P t *ᵥ x' t)) :=
  hx.dot hT (hP.mulVec hT hx)

lemma MPrim.const (hT : 0 ≤ T) (P : Matrix (Fin m) (Fin n) ℝ) :
    MPrim T (fun _ => P) (fun _ => 0) := fun i j => Prim.const hT (P i j)

/-! ## Integrals of vectors, and the exponential -/

lemma integral_apply {g : ℝ → V n} {a b : ℝ} (h : IntervalIntegrable g volume a b) (i : Fin n) :
    (∫ s in a..b, g s) i = ∫ s in a..b, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    h).symm

lemma mulVec_integral (M : Matrix (Fin m) (Fin n) ℝ) {g : ℝ → V n} {a b : ℝ}
    (h : IntervalIntegrable g volume a b) : (∫ s in a..b, M *ᵥ g s) = M *ᵥ ∫ s in a..b, g s :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).intervalIntegral_comp_comm h

lemma integrable_pi {g : ℝ → V n} {a b : ℝ} :
    IntervalIntegrable g volume a b ↔ ∀ i, IntervalIntegrable (fun t => g t i) volume a b := by
  simp only [intervalIntegrable_iff, IntegrableOn, integrable_pi_iff]

/-- An integral equation for a vector is one for each entry. -/
lemma vprim_iff {x x' : ℝ → V n} (hT : 0 ≤ T) (h : IntervalIntegrable x' volume 0 T) :
    VPrim T x x' ↔ ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0:ℝ)..t, x' s := by
  have sub : ∀ t ∈ Icc 0 T, IntervalIntegrable x' volume 0 t := fun t ht =>
    h.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  constructor
  · intro H t ht
    funext i
    rw [Pi.add_apply, integral_apply (sub t ht)]
    exact (H i).eq t ht
  · intro H i
    refine ⟨hT, integrable_pi.mp h i, fun t ht => ?_⟩
    have e := congrFun (H t ht) i
    rwa [Pi.add_apply, integral_apply (sub t ht)] at e

lemma VPrim.int {x x' : ℝ → V n} (h : VPrim T x x') : IntervalIntegrable x' volume 0 T :=
  integrable_pi.mpr fun i => (h i).int

lemma exp_continuous (A : Matrix (Fin n) (Fin n) ℝ) : Continuous fun t : ℝ => exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const A t).continuousAt

lemma entry (i : Fin n) (j : Fin m) {M : ℝ → Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n) (Fin m) ℝ}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun t => M t i j) (M' i j) s t :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivWithinAt
    t h

/-- A continuously differentiable matrix function. -/
lemma MPrim.of_deriv (hT : 0 ≤ T) {P P' : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P' t) (Icc 0 T) t) (c : ContinuousOn P' (Icc 0 T)) :
    MPrim T P P' := fun i j => Prim.of_deriv hT (fun t ht => entry i j (d t ht))
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).continuous.comp_continuousOn c)

lemma expPrim (hT : 0 ≤ T) (A : Matrix (Fin n) (Fin n) ℝ) :
    MPrim T (fun t => exp (t • A)) (fun t => A * exp (t • A)) :=
  MPrim.of_deriv hT (fun t _ => (hasDerivAt_exp_smul_const' A t).hasDerivWithinAt)
    (continuous_const.mul (exp_continuous A)).continuousOn

lemma exp_mul_exp (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    exp (s • A) * exp (t • A) = exp ((s + t) • A) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]

lemma exp_neg_mul (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    exp (t • A) * exp (t • -A) = 1 := by
  rw [show t • -A = (-t) • A by simp, exp_mul_exp]; simp

/-! ## Controls -/

lemma IsControl.entry {u : ℝ → V m} (h : IsControl T u) (j : Fin m) :
    MemLp (fun t => u t j) 2 (volume.restrict (Icc 0 T)) := h.eval j

lemma IsControl.mono {u : ℝ → V m} (h : IsControl T u) {t : ℝ} (ht : t ≤ T) : IsControl t u :=
  h.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht) le_rfl)

/-- A function that is continuous on `[0,T]` is a control. -/
lemma IsControl.of_continuousOn {u : ℝ → V m} (h : ContinuousOn u (Icc 0 T)) : IsControl T u := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))

lemma IsControl.sub {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) :
    IsControl T fun t => u t - v t := MemLp.sub hu hv

lemma IsControl.add {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) :
    IsControl T fun t => u t + v t := MemLp.add hu hv

lemma intervalOf {f : ℝ → ℝ} (hT : 0 ≤ T) (h : IntegrableOn f (Icc 0 T)) :
    IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr h

lemma IsControl.int {u : ℝ → V m} (hT : 0 ≤ T) (h : IsControl T u) :
    IntervalIntegrable u volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (MemLp.integrable (by norm_num) h)

/-- The products of two square integrable functions are integrable. -/
lemma IsControl.dot {u v : ℝ → V m} (hT : 0 ≤ T) (hu : IsControl T u) (hv : IsControl T v) :
    IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T := by
  apply intervalOf hT
  exact integrable_finsetSum _ fun j _ => (hu.entry j).integrable_mul (hv.entry j)

lemma IsControl.mulVec {u : ℝ → V m} (h : IsControl T u) (M : Matrix (Fin k) (Fin m) ℝ) :
    IsControl T fun t => M *ᵥ u t :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).comp_memLp' h

/-- A continuous matrix function times an integrable vector function. -/
lemma int_mulVec {M : ℝ → Matrix (Fin k) (Fin m) ℝ} {g : ℝ → V m} (hT : 0 ≤ T)
    (hM : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 T))
    (hg : IntervalIntegrable g volume 0 T) :
    IntervalIntegrable (fun t => M t *ᵥ g t) volume 0 T := by
  refine integrable_pi.mpr fun i => ?_
  have := IntervalIntegrable.sum Finset.univ (f := fun j t => M t i j * g t j) (μ := volume)
    (a := 0) (b := T) fun j _ =>
    (integrable_pi.mp hg j).continuousOn_mul (by rw [uIcc_of_le hT]; exact hM i j)
  convert this using 1
  funext t
  simp [Matrix.mulVec, dotProduct]

/-! ## The state -/
section
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {u : ℝ → V m} (x₀ : V n)

lemma exp_entry_continuous (i j : Fin n) : Continuous fun t : ℝ => exp (t • A) i j :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).continuous.comp
    (exp_continuous A)

lemma int_exp {g : ℝ → V n} (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T) :
    IntervalIntegrable (fun s => exp (s • A) *ᵥ g s) volume 0 T :=
  int_mulVec hT (fun i j => (exp_entry_continuous A i j).continuousOn) hg

@[simp] lemma state_zero : state A B u x₀ 0 = x₀ := by simp [state]

lemma state_eq {t : ℝ} (ht : 0 ≤ t) (hu : IsControl t u) : state A B u x₀ t =
    exp (t • A) *ᵥ (x₀ + ∫ s in (0:ℝ)..t, exp (s • -A) *ᵥ (B *ᵥ u s)) := by
  rw [mulVec_add, ← mulVec_integral _ (int_exp (-A) ht ((hu.mulVec B).int ht)), state]
  congr 2
  funext s
  rw [mulVec_mulVec _ (exp (t • A)), show s • -A = (-s) • A by simp, exp_mul_exp, sub_eq_add_neg]

/-- The state is the integral of `Ax+Bu`. -/
lemma statePrim (hT : 0 ≤ T) (hu : IsControl T u) :
    VPrim T (state A B u x₀) (fun t => A *ᵥ state A B u x₀ t + B *ᵥ u t) := by
  let w := fun t : ℝ => x₀ + ∫ s in (0:ℝ)..t, exp (s • -A) *ᵥ (B *ᵥ u s)
  have hw : VPrim T w (fun s => exp (s • -A) *ᵥ (B *ᵥ u s)) :=
    (vprim_iff hT (int_exp (-A) hT ((hu.mulVec B).int hT))).mpr fun t _ => by simp [w]
  have h := (expPrim hT A).mulVec hT hw
  have e : ∀ t ∈ Icc 0 T, exp (t • A) *ᵥ w t = state A B u x₀ t := fun t ht =>
    (state_eq A B x₀ ht.1 (hu.mono ht.2)).symm
  intro i
  have e' : ∀ t ∈ Icc 0 T, (A * exp (t • A)) *ᵥ w t + exp (t • A) *ᵥ exp (t • -A) *ᵥ B *ᵥ u t =
      A *ᵥ state A B u x₀ t + B *ᵥ u t := fun t ht => by
    rw [← mulVec_mulVec, e t ht, mulVec_mulVec _ (exp (t • A)), exp_neg_mul, one_mulVec]
  have cg : ∀ t ∈ Icc 0 T, EqOn
      (fun t => ((A * exp (t • A)) *ᵥ w t + exp (t • A) *ᵥ exp (t • -A) *ᵥ B *ᵥ u t) i)
      (fun t => (A *ᵥ state A B u x₀ t + B *ᵥ u t) i) (uIcc 0 t) := fun t ht s hs => by
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (e' s ⟨hs.1, hs.2.trans ht.2⟩) i
  refine ⟨hT, (h i).int.congr ?_, fun t ht => ?_⟩
  · exact fun s hs => cg T (right_mem_Icc.mpr hT) (uIoc_subset_uIcc hs)
  · rw [← intervalIntegral.integral_congr (cg t ht), ← e t ht, ← e 0 (left_mem_Icc.mpr hT)]
    exact (h i).eq t ht

/-- The only function that is the integral of `Ax+Bu` is the state. -/
lemma state_unique (hT : 0 ≤ T) (hu : IsControl T u) {y : ℝ → V n} (hy0 : y 0 = x₀)
    (hy : VPrim T y (fun t => A *ᵥ y t + B *ᵥ u t)) : ∀ t ∈ Icc 0 T, y t = state A B u x₀ t := by
  have h : VPrim T (fun t => exp (t • -A) *ᵥ y t) (fun t => exp (t • -A) *ᵥ (B *ᵥ u t)) :=
    ((expPrim hT (-A)).mulVec hT hy).congr_deriv fun t => by
      have c : A * exp (t • -A) = exp (t • -A) * A := by
        have := (((Commute.refl A).neg_right).smul_right t).exp_right
        exact this.eq
      rw [mulVec_add, neg_mul, neg_mulVec, c, mulVec_mulVec]; abel
  intro t ht
  have e := (vprim_iff hT (int_exp (-A) hT ((hu.mulVec B).int hT))).mp h t ht
  rw [state_eq A B x₀ ht.1 (hu.mono ht.2)]
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, hy0] at e
  rw [← e, mulVec_mulVec, exp_neg_mul, one_mulVec]

/-- `ana.control.system`: the state is continuous, starts at `x₀`, satisfies the integral equation,
is the only continuous function that does, satisfies the differential equation almost everywhere,
and at every point if the control is continuous. -/
theorem system (hT : 0 ≤ T) (hu : IsControl T u) :
    ContinuousOn (state A B u x₀) (Icc 0 T) ∧ state A B u x₀ 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, state A B u x₀ t =
      x₀ + ∫ s in (0:ℝ)..t, (A *ᵥ state A B u x₀ s + B *ᵥ u s)) ∧
    (∀ y : ℝ → V n, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0:ℝ)..t, (A *ᵥ y s + B *ᵥ u s)) →
      EqOn y (state A B u x₀) (Icc 0 T)) ∧
    (∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (state A B u x₀) (A *ᵥ state A B u x₀ t + B *ᵥ u t) t) ∧
    (ContinuousOn u (Icc 0 T) → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (state A B u x₀) (A *ᵥ state A B u x₀ t + B *ᵥ u t) (Icc 0 T) t) := by
  have h := statePrim A B x₀ hT hu
  have c := h.continuousOn
  have mulC : ∀ {d e : ℕ} (M : Matrix (Fin d) (Fin e) ℝ) {y : ℝ → V e},
      ContinuousOn y (Icc 0 T) → ContinuousOn (fun t => M *ᵥ y t) (Icc 0 T) := fun M _ hy =>
    (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.comp_continuousOn hy
  refine ⟨c, state_zero A B x₀, ?_, ?_, ?_, ?_⟩
  · simpa using (vprim_iff hT h.int).mp h
  · intro y cy hy
    have i : IntervalIntegrable (fun t => A *ᵥ y t + B *ᵥ u t) volume 0 T :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact mulC A cy) |>.add
        ((hu.mulVec B).int hT)
    have y0 : y 0 = x₀ := by simpa using hy 0 (left_mem_Icc.mpr hT)
    exact state_unique A B x₀ hT hu y0 ((vprim_iff hT i).mpr (by rwa [y0]))
  · have : ∀ᵐ t, ∀ i, t ∈ Ioo 0 T → HasDerivAt (fun t => state A B u x₀ t i)
        ((A *ᵥ state A B u x₀ t + B *ᵥ u t) i) t := ae_all_iff.mpr fun i => (h i).ae
    filter_upwards [this] with t ht hm using hasDerivAt_pi.mpr fun i => ht i hm
  · intro cu t ht
    exact hasDerivWithinAt_pi.mpr fun i => (h i).deriv_of_continuousOn
      ((continuous_apply i).comp_continuousOn ((mulC A c).add (mulC B cu))) ht

end
end Arche.Lessons.Control.Shared
