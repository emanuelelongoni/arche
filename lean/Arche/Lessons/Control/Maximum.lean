import Arche.Lessons.Control.Shared
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
/-! # Pontryagin's principle for linear systems with convex costs (`ana.control.maximum.proof`) -/
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Maximum
open Shared
variable {n m : ℕ} {T : ℝ}

/-- The controls: measurable functions with values in `U`. -/
def Admissible (U : Set (V m)) (T : ℝ) (u : ℝ → V m) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t ∈ U

/-- The vector of the partial derivatives. -/
def grad (f : V n → ℝ) (x : V n) : V n := fun i => fderiv ℝ f x (Pi.single i 1)

/-- The cost `J(u)`. -/
def cost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (x₀ : V n)
    (f h : V n → ℝ) (g : V m → ℝ) (u : ℝ → V m) : ℝ :=
  (∫ t in (0:ℝ)..T, (f (state A B u x₀ t) + g (u t))) + h (state A B u x₀ T)

/-- `p` solves the adjoint equation for the state `x`, with the prescribed value at `T`. -/
def Adjoint (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (f h : V n → ℝ) (x p : ℝ → V n) : Prop :=
  (∀ t ∈ Icc 0 T, HasDerivWithinAt p (-(Aᵀ *ᵥ p t) + grad f (x t)) (Icc 0 T) t) ∧
    p T = -grad h (x T)

/-! ### The gradient -/

section gradient
variable {f : V n → ℝ} (cf : ContDiff ℝ 1 f)
include cf

lemma gradContinuous : Continuous (grad f) :=
  continuous_pi fun _ => (cf.continuous_fderiv (by simp)).clm_apply continuous_const

omit cf in
lemma grad_dot (x y : V n) : grad f x ⬝ᵥ y = fderiv ℝ f x y := by
  conv_rhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (y i) : V n) = y i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]; rfl

/-- The quotients `(f(x+εy)-f(x))/ε` converge to `∇f(x)ᵀy`. -/
lemma quotient (x y : V n) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (f (x + ε • y) - f x)) (𝓝[>] 0) (𝓝 (grad f x ⬝ᵥ y)) := by
  have d : HasDerivAt (fun s : ℝ => f (x + s • y)) (fderiv ℝ f x y) 0 := by
    have l : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
    have o : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • y) := by
      rw [zero_smul, add_zero]; exact ((cf.differentiable (by simp)) x).hasFDerivAt
    exact o.comp_hasDerivAt 0 l
  rw [grad_dot]
  simpa using d.tendsto_slope_zero_right

/-- A convex function lies above its tangents: `f(x+y) - f(x) ≥ ∇f(x)ᵀy`. -/
lemma tangent (vf : ConvexOn ℝ univ f) (x y : V n) : grad f x ⬝ᵥ y ≤ f (x + y) - f x := by
  refine le_of_tendsto (quotient cf x y) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  have c := vf.2 (mem_univ x) (mem_univ (x + y)) (sub_nonneg.mpr hε.2.le) hε.1.le (by ring)
  rw [show (1 - ε) • x + ε • (x + y) = x + ε • y by module, smul_eq_mul, smul_eq_mul] at c
  rw [inv_mul_le_iff₀ hε.1]
  linarith

/-- The gradient is bounded on bounded sets, so the quotients have a common bound. -/
lemma quotientBound {x y : ℝ → V n} (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T)) :
    ∃ C, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T, |ε⁻¹ * (f (x t + ε • y t) - f (x t))| ≤ C := by
  obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V n) (X + Y)).exists_bound_of_continuousOn
    (cf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0 * Y, fun ε hε t ht => ?_⟩
  have Y0 := (norm_nonneg _).trans (hY t ht)
  have e : ‖ε • y t‖ ≤ ε * Y := by
    rw [norm_smul, Real.norm_of_nonneg hε.1.le]
    exact mul_le_mul_of_nonneg_left (hY t ht) hε.1.le
  have m1 : x t ∈ Metric.closedBall (0 : V n) (X + Y) := by
    rw [mem_closedBall_zero_iff]; linarith [hX t ht]
  have m2 : x t + ε • y t ∈ Metric.closedBall (0 : V n) (X + Y) := by
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le (x t) (ε • y t), hX t ht, mul_le_of_le_one_left Y0 hε.2]
  have mv := (convex_closedBall (0 : V n) (X + Y)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun z _ => (cf.differentiable (by simp)) z)
    (fun z hz => (hC z hz).trans (le_max_left C 0)) m1 m2
  rw [add_sub_cancel_left] at mv
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε.1), inv_mul_le_iff₀ hε.1, ← Real.norm_eq_abs]
  refine mv.trans ((mul_le_mul_of_nonneg_left e (le_max_right C 0)).trans_eq (by ring))

end gradient

/-! ### Controls -/

section controls
variable {U : Set (V m)} (cU : IsCompact U)
include cU

lemma Admissible.isControl {u : ℝ → V m} (h : Admissible U T u) : IsControl T u := by
  obtain ⟨C, hC⟩ := cU.exists_bound_of_continuousOn continuousOn_id
  exact MemLp.of_bound h.1 C ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht => hC _ (h.2 t ht)))

lemma intG {g : V m → ℝ} (cg : ContinuousOn g U) (hT : 0 ≤ T) {u : ℝ → V m}
    (h : Admissible U T u) : IntervalIntegrable (fun t => g (u t)) volume 0 T := by
  classical
  obtain ⟨C, hC⟩ := cU.exists_bound_of_continuousOn cg
  have mg : Measurable (U.piecewise g fun _ => 0) :=
    cg.measurable_piecewise continuousOn_const cU.isClosed.measurableSet
  have ms : AEStronglyMeasurable (fun t => g (u t)) (volume.restrict (Icc 0 T)) := by
    refine (mg.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact piecewise_eq_of_mem _ _ _ (h.2 t ht)
  exact intervalOf hT ((MemLp.of_bound (p := 1) ms C ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht => hC _ (h.2 t ht)))).integrable le_rfl)

end controls

section
variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : V n}
  {f h : V n → ℝ} {g : V m → ℝ} {U : Set (V m)}

/-- The state of `u + ε(v-u)` is `x + εy`. -/
lemma stateLine (hT : 0 ≤ T) {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) (ε : ℝ) :
    ∀ t ∈ Icc 0 T, state A B (fun t => u t + ε • (v t - u t)) x₀ t =
      state A B u x₀ t + ε • (state A B v x₀ t - state A B u x₀ t) := by
  have pu := statePrim A B x₀ hT hu
  have pv := statePrim A B x₀ hT hv
  have hw : IsControl T (fun t => u t + ε • (v t - u t)) := hu.add ((hv.sub hu).const_smul ε)
  intro t ht
  refine (state_unique A B x₀ hT hw (y := fun t => state A B u x₀ t +
    ε • (state A B v x₀ t - state A B u x₀ t)) (by simp) (fun i => ?_) t ht).symm
  have := (pu i).add (((pv i).add ((pu i).const_mul (-1))).const_mul ε)
  convert this using 2 with t t
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  · simp only [mulVec_add, mulVec_smul, mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring

/-- The difference `y` of two states solves `y' = Ay + B(v-u)`, `y(0) = 0`. -/
lemma difference (hT : 0 ≤ T) {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) :
    VPrim T (fun t => state A B v x₀ t - state A B u x₀ t)
      (fun t => A *ᵥ (state A B v x₀ t - state A B u x₀ t) + B *ᵥ (v t - u t)) := by
  intro i
  have := (statePrim A B x₀ hT hv i).add ((statePrim A B x₀ hT hu i).const_mul (-1))
  convert this using 2 with t t
  · simp only [Pi.sub_apply]; ring
  · simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring

variable (cf : ContDiff ℝ 1 f)
include cf

lemma sourceContinuous (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) :
    ContinuousOn (fun t => grad f (state A B u x₀ t)) (Icc 0 T) :=
  (gradContinuous cf).comp_continuousOn (statePrim A B x₀ hT hu).continuousOn

lemma adjointPrim (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) {p : ℝ → V n}
    (hp : Adjoint A T f h (state A B u x₀) p) :
    VPrim T p (fun t => -(Aᵀ *ᵥ p t) + grad f (state A B u x₀ t)) := by
  have cp : ContinuousOn p (Icc 0 T) := fun t ht => (hp.1 t ht).continuousWithinAt
  have c : ContinuousOn (fun t => -(Aᵀ *ᵥ p t) + grad f (state A B u x₀ t)) (Icc 0 T) :=
    (((LinearMap.toContinuousLinearMap Aᵀ.mulVecLin).continuous.comp_continuousOn cp).neg).add
      (sourceContinuous cf hT hu)
  exact fun i => Prim.of_deriv hT (fun t ht => hasDerivWithinAt_pi.mp (hp.1 t ht) i)
    ((continuous_apply i).comp_continuousOn c)

/-- The adjoint equation has exactly one solution on `[0,T]`: reverse the time, and use the formula
for the solutions. -/
lemma adjointExists (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) :
    ∃ p, Adjoint A T f h (state A B u x₀) p ∧
      ∀ q, Adjoint A T f h (state A B u x₀) q → EqOn q p (Icc 0 T) := by
  let w : ℝ → V n := fun t => -grad f (state A B u x₀ (T - t))
  let y₀ : V n := -grad h (state A B u x₀ T)
  have flip : MapsTo (fun t => T - t) (Icc 0 T) (Icc 0 T) := fun t ht =>
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have flipD (t : ℝ) : HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc 0 T) t :=
    ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt
  have cw : ContinuousOn w (Icc 0 T) :=
    ((sourceContinuous cf hT hu).comp (by fun_prop) flip).neg
  have hw : IsControl T w := IsControl.of_continuousOn cw
  have sys := system Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ) y₀ hT hw
  refine ⟨fun t => state Aᵀ 1 w y₀ (T - t), ⟨fun t ht => ?_, ?_⟩, fun q hq t ht => ?_⟩
  · have d := (sys.2.2.2.2.2 cw (T - t) (flip ht)).scomp t (flipD t) flip
    convert d using 1
    · rfl
    simp only [w, one_mulVec, sub_sub_cancel, neg_smul, one_smul, neg_add, neg_neg]
  · simp only [sub_self, sys.2.1, y₀]
  · have cq : ContinuousOn q (Icc 0 T) := fun t ht => (hq.1 t ht).continuousWithinAt
    have dq : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => q (T - t))
        (Aᵀ *ᵥ q (T - t) + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t) (Icc 0 T) t := fun t ht => by
      convert (hq.1 (T - t) (flip ht)).scomp t (flipD t) flip using 1
      · rfl
      simp only [w, one_mulVec, neg_smul, one_smul, neg_add, neg_neg]
    have c : ContinuousOn (fun t => Aᵀ *ᵥ q (T - t) + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t)
        (Icc 0 T) := by
      simp only [one_mulVec]
      exact ((LinearMap.toContinuousLinearMap Aᵀ.mulVecLin).continuous.comp_continuousOn
        (cq.comp (by fun_prop) flip)).add cw
    have pq : VPrim T (fun t => q (T - t))
        (fun t => Aᵀ *ᵥ q (T - t) + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t) := fun i =>
      Prim.of_deriv hT (fun t ht => hasDerivWithinAt_pi.mp (dq t ht) i)
        ((continuous_apply i).comp_continuousOn c)
    have := state_unique Aᵀ 1 y₀ hT hw (y := fun t => q (T - t)) (by simp [hq.2, y₀]) pq (T - t)
      (flip ht)
    simpa using this

/-! ### Step 1 -/

/-- Step 1. The adjoint equation removes the state. -/
lemma adjoint (hT : 0 ≤ T) {u v : ℝ → V m} (hu : IsControl T u) (hv : IsControl T v) {p : ℝ → V n}
    (hp : Adjoint A T f h (state A B u x₀) p) :
    (∫ t in (0:ℝ)..T, grad f (state A B u x₀ t) ⬝ᵥ (state A B v x₀ t - state A B u x₀ t)) +
      grad h (state A B u x₀ T) ⬝ᵥ (state A B v x₀ T - state A B u x₀ T) =
    -∫ t in (0:ℝ)..T, p t ⬝ᵥ B *ᵥ (v t - u t) := by
  have pp := adjointPrim (A := A) (B := B) (h := h) cf hT hu hp
  have py := difference (A := A) (B := B) (x₀ := x₀) hT hu hv
  have d := (pp.dot hT py).congr_deriv (g' := fun t =>
      grad f (state A B u x₀ t) ⬝ᵥ (state A B v x₀ t - state A B u x₀ t) +
        p t ⬝ᵥ B *ᵥ (v t - u t)) fun t => by
    rw [add_dotProduct, neg_dotProduct, mulVec_transpose, ← dotProduct_mulVec, dotProduct_add]
    ring
  have i1 : IntervalIntegrable (fun t => grad f (state A B u x₀ t) ⬝ᵥ
      (state A B v x₀ t - state A B u x₀ t)) volume 0 T :=
    (IsControl.of_continuousOn (sourceContinuous cf hT hu)).dot hT
      (IsControl.of_continuousOn py.continuousOn)
  have i2 : IntervalIntegrable (fun t => p t ⬝ᵥ B *ᵥ (v t - u t)) volume 0 T :=
    (IsControl.of_continuousOn pp.continuousOn).dot hT ((hv.sub hu).mulVec B)
  have e := d.eq T (right_mem_Icc.mpr hT)
  simp only [state_zero, sub_self, dotProduct_zero, zero_add] at e
  rw [intervalIntegral.integral_add i1 i2, hp.2, neg_dotProduct] at e
  linarith

variable (vf : ConvexOn ℝ univ f) (ch : ContDiff ℝ 1 h) (vh : ConvexOn ℝ univ h)
  (cU : IsCompact U) (vU : Convex ℝ U) (vg : ConvexOn ℝ U g) (cg : ContinuousOn g U)

/-- The function under the integral in steps 2 and 3. -/
def gain (B : Matrix (Fin n) (Fin m) ℝ) (g : V m → ℝ) (p : ℝ → V n) (u v : ℝ → V m) (t : ℝ) : ℝ :=
  g (v t) - g (u t) - p t ⬝ᵥ B *ᵥ (v t - u t)

omit cf in
include cU cg in
lemma gainInt (hT : 0 ≤ T) {u v : ℝ → V m} (hu : Admissible U T u) (hv : Admissible U T v)
    {p : ℝ → V n} (cp : ContinuousOn p (Icc 0 T)) :
    IntervalIntegrable (gain B g p u v) volume 0 T :=
  ((intG cU cg hT hv).sub (intG cU cg hT hu)).sub
    ((IsControl.of_continuousOn cp).dot hT (((hv.isControl cU).sub (hu.isControl cU)).mulVec B))

lemma stateInt (hT : 0 ≤ T) {u : ℝ → V m} (hu : IsControl T u) :
    IntervalIntegrable (fun t => f (state A B u x₀ t)) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  exact cf.continuous.comp_continuousOn (statePrim A B x₀ hT hu).continuousOn

/-! ### Step 2 -/

include vf ch vh cU cg in
/-- The change of the cost is at least the integral of the gain. -/
lemma lowerBound (hT : 0 ≤ T) {u v : ℝ → V m} (hu : Admissible U T u) (hv : Admissible U T v)
    {p : ℝ → V n} (hp : Adjoint A T f h (state A B u x₀) p) :
    ∫ t in (0:ℝ)..T, gain B g p u v t ≤ cost A B T x₀ f h g v - cost A B T x₀ f h g u := by
  have cu := hu.isControl cU
  have cv := hv.isControl cU
  have pp := adjointPrim (A := A) (B := B) (h := h) cf hT cu hp
  have py := difference (A := A) (B := B) (x₀ := x₀) hT cu cv
  have ip : IntervalIntegrable (fun t => p t ⬝ᵥ B *ᵥ (v t - u t)) volume 0 T :=
    (IsControl.of_continuousOn pp.continuousOn).dot hT ((cv.sub cu).mulVec B)
  have il : IntervalIntegrable (fun t => grad f (state A B u x₀ t) ⬝ᵥ
      (state A B v x₀ t - state A B u x₀ t)) volume 0 T :=
    (IsControl.of_continuousOn (sourceContinuous cf hT cu)).dot hT
      (IsControl.of_continuousOn py.continuousOn)
  have s1 := adjoint cf hT cu cv hp
  have fu := stateInt (A := A) (B := B) (x₀ := x₀) cf hT cu
  have fv := stateInt (A := A) (B := B) (x₀ := x₀) cf hT cv
  have gu := intG cU cg hT hu
  have gv := intG cU cg hT hv
  have t1 : ∫ t in (0:ℝ)..T, grad f (state A B u x₀ t) ⬝ᵥ (state A B v x₀ t - state A B u x₀ t) ≤
      ∫ t in (0:ℝ)..T, (f (state A B v x₀ t) - f (state A B u x₀ t)) := by
    refine intervalIntegral.integral_mono_on hT il (fv.sub fu) fun t _ => ?_
    simpa using tangent cf vf (state A B u x₀ t) (state A B v x₀ t - state A B u x₀ t)
  have t2 : grad h (state A B u x₀ T) ⬝ᵥ (state A B v x₀ T - state A B u x₀ T) ≤
      h (state A B v x₀ T) - h (state A B u x₀ T) := by
    simpa using tangent ch vh (state A B u x₀ T) (state A B v x₀ T - state A B u x₀ T)
  rw [intervalIntegral.integral_sub fv fu] at t1
  simp only [cost, gain]
  rw [intervalIntegral.integral_add fv gv, intervalIntegral.integral_add fu gu,
    intervalIntegral.integral_sub (gv.sub gu) ip, intervalIntegral.integral_sub gv gu]
  linarith

/-! ### Step 3 -/

include ch cU vU vg cg in
/-- Step 3. Vary the control along the line to `v`, and take the limit under the integral. -/
lemma variation (hT : 0 ≤ T) {u v : ℝ → V m} (hu : Admissible U T u) (hv : Admissible U T v)
    {p : ℝ → V n} (hp : Adjoint A T f h (state A B u x₀) p)
    (opt : ∀ w, Admissible U T w → cost A B T x₀ f h g u ≤ cost A B T x₀ f h g w) :
    0 ≤ ∫ t in (0:ℝ)..T, gain B g p u v t := by
  have cu := hu.isControl cU
  have cv := hv.isControl cU
  set x := state A B u x₀
  let y : ℝ → V n := fun t => state A B v x₀ t - x t
  have pp := adjointPrim (A := A) (B := B) (h := h) cf hT cu hp
  have px := statePrim A B x₀ hT cu
  have py := difference (A := A) (B := B) (x₀ := x₀) hT cu cv
  have gu := intG cU cg hT hu
  have gv := intG cU cg hT hv
  have fu := stateInt (A := A) (B := B) (x₀ := x₀) cf hT cu
  let Q : ℝ → ℝ → ℝ := fun ε t => ε⁻¹ * (f (x t + ε • y t) - f (x t))
  have cl (ε : ℝ) : ContinuousOn (fun t => x t + ε • y t) (Icc 0 T) :=
    px.continuousOn.add (py.continuousOn.const_smul ε)
  have Qc (ε : ℝ) : ContinuousOn (Q ε) (Icc 0 T) :=
    ((cf.continuous.comp_continuousOn (cl ε)).sub
      (cf.continuous.comp_continuousOn px.continuousOn)).const_mul _ |>.congr fun _ _ => rfl
  have Qi (ε : ℝ) : IntervalIntegrable (Q ε) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact Qc ε
  have step : ∀ ε ∈ Ioc (0:ℝ) 1, 0 ≤ (∫ t in (0:ℝ)..T, Q ε t) +
      (∫ t in (0:ℝ)..T, (g (v t) - g (u t))) + ε⁻¹ * (h (x T + ε • y T) - h (x T)) := by
    intro ε hε
    let w : ℝ → V m := fun t => u t + ε • (v t - u t)
    have line (t) : w t = (1 - ε) • u t + ε • v t := by simp only [w]; module
    have hw : Admissible U T w := ⟨hu.1.add ((hv.1.sub hu.1).const_smul ε), fun t ht => by
      rw [line]; exact vU (hu.2 t ht) (hv.2 t ht) (sub_nonneg.mpr hε.2) hε.1.le (by ring)⟩
    have gw := intG cU cg hT hw
    have fw := stateInt (A := A) (B := B) (x₀ := x₀) cf hT (hw.isControl cU)
    have o := opt w hw
    have st := stateLine (A := A) (B := B) (x₀ := x₀) hT cu cv ε
    simp only [cost] at o
    rw [intervalIntegral.integral_add fu gu, intervalIntegral.integral_add fw gw,
      st T (right_mem_Icc.mpr hT)] at o
    have e1 : ∫ t in (0:ℝ)..T, f (state A B w x₀ t) = ε * (∫ t in (0:ℝ)..T, Q ε t) +
        ∫ t in (0:ℝ)..T, f (x t) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((Qi ε).const_mul ε) fu]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      rw [st t ht]
      simp only [Q, mul_inv_cancel_left₀ hε.1.ne', y, x, sub_add_cancel]
    have e2 : ∫ t in (0:ℝ)..T, g (w t) ≤
        ε * (∫ t in (0:ℝ)..T, (g (v t) - g (u t))) + ∫ t in (0:ℝ)..T, g (u t) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((gv.sub gu).const_mul ε) gu]
      refine intervalIntegral.integral_mono_on hT gw (((gv.sub gu).const_mul ε).add gu) fun t ht => ?_
      have := vg.2 (hu.2 t ht) (hv.2 t ht) (sub_nonneg.mpr hε.2) hε.1.le (by ring)
      rw [line]
      simp only [smul_eq_mul] at this
      linarith
    rw [e1] at o
    refine nonneg_of_mul_nonneg_right (a := ε) ?_ hε.1
    rw [mul_add, mul_add, mul_inv_cancel_left₀ hε.1.ne']
    simp only [y]
    linarith
  -- the limit
  obtain ⟨C, hC⟩ := quotientBound cf px.continuousOn py.continuousOn
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have l1 : Tendsto (fun ε => ∫ t in (0:ℝ)..T, Q ε t) (𝓝[>] 0)
      (𝓝 (∫ t in (0:ℝ)..T, grad f (x t) ⬝ᵥ y t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun ε => (Qi ε).def'.aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · filter_upwards [small] with ε hε
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hT] at ht
      exact hC ε hε t (Ioc_subset_Icc_self ht)
    · exact Eventually.of_forall fun t _ => quotient cf (x t) (y t)
  have lim := ge_of_tendsto ((l1.add_const (∫ t in (0:ℝ)..T, (g (v t) - g (u t)))).add
    (quotient ch (x T) (y T))) (small.mono step)
  have s1 := adjoint cf hT cu cv hp
  have ip : IntervalIntegrable (fun t => p t ⬝ᵥ B *ᵥ (v t - u t)) volume 0 T :=
    (IsControl.of_continuousOn pp.continuousOn).dot hT ((cv.sub cu).mulVec B)
  simp only [gain]
  rw [intervalIntegral.integral_sub (gv.sub gu) ip]
  simp only [y] at lim
  linarith

/-! ### Step 4 -/

omit cf in
include cU cg in
/-- For one `w ∈ U` the set where `H(t,w) > H(t,u(t))` has measure `0`. -/
lemma onePoint (hT : 0 ≤ T) {u : ℝ → V m} (hu : Admissible U T u) {p : ℝ → V n}
    (cp : ContinuousOn p (Icc 0 T))
    (nonneg : ∀ v, Admissible U T v → 0 ≤ ∫ t in (0:ℝ)..T, gain B g p u v t) {w : V m} (hw : w ∈ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ gain B g p u (fun _ => w) t := by
  classical
  have cw : Admissible U T fun _ => w := ⟨aestronglyMeasurable_const, fun _ _ => hw⟩
  have G : IntegrableOn (gain B g p u fun _ => w) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (gainInt cU cg hT hu cw cp)
  -- a measurable function `D` with `H(t,w) - H(t,u(t)) = D(t)` almost everywhere
  obtain ⟨D, Dm, De⟩ := G.neg.1
  let E := {t | 0 < D t}
  have Em : MeasurableSet E := measurableSet_lt measurable_const Dm.measurable
  let v : ℝ → V m := E.piecewise (fun _ => w) u
  have hv : Admissible U T v := by
    refine ⟨AEStronglyMeasurable.piecewise Em.nullMeasurableSet aestronglyMeasurable_const hu.1.restrict,
      fun t ht => ?_⟩
    by_cases h : t ∈ E
    · simp only [v, piecewise_eq_of_mem _ _ _ h]; exact hw
    · simp only [v, piecewise_eq_of_notMem _ _ _ h]; exact hu.2 t ht
  have key := nonneg v hv
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at key
  have ge : ∫ t in Icc 0 T, gain B g p u v t = -∫ t in E, D t ∂volume.restrict (Icc 0 T) := by
    rw [← integral_indicator Em, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [De] with t ht
    by_cases h : t ∈ E
    · rw [indicator_of_mem h, ← ht]
      simp only [gain, v, piecewise_eq_of_mem _ _ _ h, Pi.neg_apply, neg_neg]
    · rw [indicator_of_notMem h]
      simp [gain, v, piecewise_eq_of_notMem _ _ _ h]
  have zero : volume.restrict (Icc 0 T) E = 0 := by
    by_contra ne
    have := setIntegral_gt_gt (R := 0) le_rfl ((G.neg.congr De).integrableOn (s := E)) ne
    rw [mul_zero] at this
    linarith
  filter_upwards [De, measure_eq_zero_iff_ae_notMem.mp zero] with t h1 h2
  have h3 : D t ≤ 0 := not_lt.mp h2
  rw [← h1, Pi.neg_apply] at h3
  linarith

omit cf in
include cg in
/-- As `H(t,w)` is continuous in `w`, an inequality on a dense subset holds on `U`. -/
lemma dense {S : Set (V m)} (sub : S ⊆ U) (dS : U ⊆ closure S) {p : ℝ → V n} {u : ℝ → V m} {t : ℝ}
    (hS : ∀ w ∈ S, 0 ≤ gain B g p u (fun _ => w) t) {w : V m} (hw : w ∈ U) :
    0 ≤ gain B g p u (fun _ => w) t := by
  have c2 : Continuous fun w : V m => p t ⬝ᵥ B *ᵥ (w - u t) :=
    continuous_const.dotProduct (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))
  have c : ContinuousOn (fun w : V m => g w - g (u t) - p t ⬝ᵥ B *ᵥ (w - u t)) U :=
    (cg.sub continuousOn_const).sub c2.continuousOn
  have ne : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dS hw)
  exact ge_of_tendsto ((c w hw).mono_left (nhdsWithin_mono w sub))
    (eventually_nhdsWithin_of_forall hS)

omit cf in
include cU cg in
/-- Step 4. Let `w` run through a countable dense subset of `U`. -/
lemma allPoints (hT : 0 ≤ T) {u : ℝ → V m} (hu : Admissible U T u) {p : ℝ → V n}
    (cp : ContinuousOn p (Icc 0 T))
    (nonneg : ∀ v, Admissible U T v → 0 ≤ ∫ t in (0:ℝ)..T, gain B g p u v t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ w ∈ U, 0 ≤ gain B g p u (fun _ => w) t := by
  obtain ⟨S, sub, cS, dS⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have := (ae_ball_iff cS).mpr fun w hw => onePoint (B := B) cU cg hT hu cp nonneg (sub hw)
  filter_upwards [this] with t ht w hw
  exact dense cg sub dS ht hw

end

/-- ana.control.maximum.proof. The adjoint equation has exactly one solution on `[0,T]`, and `u` is
optimal if and only if `u(t)` maximises `p(t)ᵀBw - g(w)` over `w ∈ U` for almost all `t`. -/
theorem maximum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (hT : 0 < T)
    (x₀ : V n) {U : Set (V m)} (_ : U.Nonempty) (cU : IsCompact U) (vU : Convex ℝ U)
    {g : V m → ℝ} (vg : ConvexOn ℝ U g) (cg : ContinuousOn g U)
    {f h : V n → ℝ} (vf : ConvexOn ℝ univ f) (cf : ContDiff ℝ 1 f)
    (vh : ConvexOn ℝ univ h) (ch : ContDiff ℝ 1 h)
    {u : ℝ → V m} (hu : Admissible U T u) :
    (∃ p, Adjoint A T f h (state A B u x₀) p ∧
      ∀ q, Adjoint A T f h (state A B u x₀) q → EqOn q p (Icc 0 T)) ∧
    ∀ p, Adjoint A T f h (state A B u x₀) p →
      ((∀ v, Admissible U T v → cost A B T x₀ f h g u ≤ cost A B T x₀ f h g v) ↔
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          IsGreatest ((fun w => p t ⬝ᵥ B *ᵥ w - g w) '' U) (p t ⬝ᵥ B *ᵥ u t - g (u t))) := by
  have cu := hu.isControl cU
  refine ⟨adjointExists cf hT.le cu, fun p hp => ?_⟩
  have cp := (adjointPrim (A := A) (B := B) (h := h) cf hT.le cu hp).continuousOn
  constructor
  · intro opt
    have := allPoints (B := B) cU cg hT.le hu cp fun v hv =>
      variation cf ch cU vU vg cg hT.le hu hv hp opt
    filter_upwards [this, ae_restrict_mem measurableSet_Icc] with t h1 h2
    refine ⟨⟨u t, hu.2 t h2, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have := h1 w hw
    simp only [gain, mulVec_sub, dotProduct_sub] at this
    beta_reduce
    linarith
  · intro cond v hv
    have := lowerBound cf vf ch vh cU cg hT.le hu hv hp
    have nn : 0 ≤ ∫ t in (0:ℝ)..T, gain B g p u v t := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
      refine integral_nonneg_of_ae ?_
      filter_upwards [cond, ae_restrict_mem measurableSet_Icc] with t h1 h2
      have := h1.2 ⟨v t, hv.2 t h2, rfl⟩
      beta_reduce at this
      simp only [gain, mulVec_sub, dotProduct_sub, Pi.zero_apply]
      linarith
    linarith

end Arche.Lessons.Control.Maximum
