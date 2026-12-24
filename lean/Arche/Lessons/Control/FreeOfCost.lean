import Arche.Lessons.Control.Riccati
/-! # A regulator in one dimension (`x.ana.control.free-of-cost.solution`) -/
open Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ENNReal
noncomputable section
namespace Arche.Lessons.Control.FreeOfCost
open Shared Riccati Horizon Hautus

/-- The state for `x' = ax + u`, `x(0) = x₀`. -/
def X (a x₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (t * a) * x₀ + ∫ s in (0:ℝ)..t, Real.exp ((t - s) * a) * u s

/-- The cost, the integral of `c²x² + u²` over `[0,∞)`. -/
def J (a c x₀ : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (c ^ 2 * X a x₀ u t ^ 2 + u t ^ 2)

/-- Square integrable on every `[0,T]`. -/
def Ctrl (u : ℝ → ℝ) : Prop := ∀ T, MemLp u 2 (volume.restrict (Icc 0 T))

/-! ### Matrices with one entry -/

/-- The matrix with the one entry `x`. -/
abbrev mat (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![x]

lemma mat_mul (x y : ℝ) : mat x * mat y = mat (x * y) := by ext i j; fin_cases i; fin_cases j; simp
lemma mat_vec (x y : ℝ) : mat x *ᵥ ![y] = ![x * y] := by funext i; fin_cases i; simp [mul_comm]
lemma mat_inj {x y : ℝ} : mat x = mat y ↔ x = y :=
  ⟨fun h => by simpa using congrFun (congrFun h 0) 0, fun h => by rw [h]⟩
lemma eq_mat (P : Matrix (Fin 1) (Fin 1) ℝ) : P = mat (P 0 0) := by
  ext i j; fin_cases i; fin_cases j; rfl
lemma eq_vec (x : V 1) : x = ![x 0] := by funext i; fin_cases i; rfl
lemma mat_one : (1 : Matrix (Fin 1) (Fin 1) ℝ) = mat 1 := by
  ext i j; fin_cases i; fin_cases j; simp
lemma mat_inv : (mat 1)⁻¹ = mat 1 := by rw [← mat_one, inv_one]
lemma mat_transpose (x : ℝ) : (mat x)ᵀ = mat x := by ext i j; fin_cases i; fin_cases j; rfl

lemma exp_mat (a t : ℝ) : exp (t • mat a) = mat (Real.exp (t * a)) := by
  have e : ∀ x : ℝ, mat x = diagonal fun _ => x := fun x => by
    ext i j; fin_cases i; fin_cases j; simp
  rw [show t • mat a = mat (t * a) by ext i j; fin_cases i; fin_cases j; simp, e, e,
    Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

lemma ctrl {u : ℝ → ℝ} (h : Ctrl u) (T : ℝ) : IsControl T fun t => ![u t] :=
  MemLp.of_eval fun i => by fin_cases i; exact h T

lemma state_eq' (a x₀ : ℝ) {u : ℝ → ℝ} (h : Ctrl u) {t : ℝ} (ht : 0 ≤ t) :
    state (mat a) (mat 1) (fun t => ![u t]) ![x₀] t = ![X a x₀ u t] := by
  have i := Gramian.int_L (mat a) (mat 1) ht (ctrl h t)
  have j : state (mat a) (mat 1) (fun t => ![u t]) ![x₀] t 0 = X a x₀ u t := by
    rw [state, Pi.add_apply, integral_apply i]
    simp only [exp_mat, mat_vec, one_mul, cons_val_zero, X]
  rw [← j]; exact eq_vec _

lemma total_J (a c x₀ : ℝ) {u : ℝ → ℝ} (h : Ctrl u) :
    total (mat a) (mat 1) (mat c) (mat 1) ![x₀] (fun t => ![u t]) = J a c x₀ u := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [rate, state_eq' a x₀ h (le_of_lt ht), mat_vec]
  congr 1
  simp; ring

/-- The feedback `u = gx`. -/
lemma fb_mat (a g x₀ : ℝ) : fb (mat a) (mat 1) (mat g) ![x₀] =
    fun t => ![g * (Real.exp (t * (a + g)) * x₀)] := by
  funext t
  rw [fb, mat_mul, one_mul, show mat a + mat g = mat (a + g) by
    ext i j; fin_cases i; fin_cases j; simp, exp_mat, mat_vec, mat_vec]

lemma fb_ctrl (g l x₀ : ℝ) : Ctrl fun t => g * (Real.exp (t * l) * x₀) := fun T =>
  (IsControl.of_continuousOn (T := T) (u := fun t => ![g * (Real.exp (t * l) * x₀)])
    (Continuous.continuousOn (by fun_prop))).entry 0

/-- The state of the feedback `u = gx` is `e^{(a+g)t}x₀`. -/
lemma fb_X (a g x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    X a x₀ (fun t => g * (Real.exp (t * (a + g)) * x₀)) t = Real.exp (t * (a + g)) * x₀ := by
  have h := state_eq' a x₀ (fb_ctrl g (a + g) x₀) ht
  rw [← fb_mat, fb_state _ _ ht, mat_mul, one_mul, show mat a + mat g = mat (a + g) by
    ext i j; fin_cases i; fin_cases j; simp, exp_mat, mat_vec] at h
  simpa using (congrFun h 0).symm

lemma stable_mat (x : ℝ) : Stable (mat x) ↔ x < 0 := by
  have r : ∀ z : ℂ, (cx (mat x)).charpoly.IsRoot z ↔ z = x := fun z => by
    rw [Polynomial.IsRoot, eval_charpoly, det_fin_one]
    simp [sub_eq_zero]
  refine ⟨fun h => by simpa using h x ((r x).mpr rfl), fun h z hz => ?_⟩
  rw [(r z).mp hz]; simpa using h

lemma posOne : ∀ v : V 1, v ≠ 0 → 0 < v ⬝ᵥ mat 1 *ᵥ v := fun v hv => by
  rw [← mat_one, one_mulVec]
  exact lt_of_le_of_ne (Gramian.dot_self_nonneg' v) fun e => hv (dotProduct_self_eq_zero.mp e.symm)

/-- The equation in one dimension. -/
lemma solution_iff (a c P : ℝ) : Solution (mat a) (mat 1) (mat c) (mat 1) (mat P) ↔
    0 ≤ P ∧ 2 * a * P + c ^ 2 - P ^ 2 = 0 := by
  have pos : (∀ x : V 1, 0 ≤ x ⬝ᵥ mat P *ᵥ x) ↔ 0 ≤ P := by
    constructor
    · intro h
      have := h ![1]
      rw [mat_vec] at this
      simpa using this
    · intro h x
      rw [eq_vec x, mat_vec]
      simp only [dotProduct, Fin.sum_univ_one, cons_val_zero]
      nlinarith [mul_nonneg h (mul_self_nonneg (x 0))]
  have eq : (mat a)ᵀ * mat P + mat P * mat a + (mat c)ᵀ * mat c -
      mat P * mat 1 * (mat 1)⁻¹ * (mat 1)ᵀ * mat P = mat (2 * a * P + c ^ 2 - P ^ 2) := by
    simp only [mat_inv, mat_transpose, mat_mul]
    ext i j; fin_cases i; fin_cases j; simp; ring
  rw [Solution, pos, eq, show (0 : Matrix (Fin 1) (Fin 1) ℝ) = mat 0 by
    ext i j; fin_cases i; fin_cases j; simp, mat_inj]
  exact ⟨fun h => h.2, fun h => ⟨mat_transpose P, h⟩⟩

lemma stabilisable (a : ℝ) : Stabilisable (mat a) (mat 1) :=
  ⟨mat (-(a + 1)), by
    rw [mat_mul, show mat a + mat (1 * -(a + 1)) = mat (-1) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact (stable_mat _).mpr (by norm_num)⟩

lemma detectable {a c : ℝ} (hc : c ≠ 0) : Detectable (mat a) (mat c) := by
  rintro ⟨l, v, -, ne, -, h⟩
  apply ne
  have := congrFun h 0
  simp only [mulVec, dotProduct, Fin.sum_univ_one, map_apply, Pi.zero_apply] at this
  funext i
  fin_cases i
  exact (mul_eq_zero.mp this).resolve_left (by simpa using hc)

lemma not_detectable {a : ℝ} (ha : 0 < a) : ¬ Detectable (mat a) (mat 0) := by
  refine not_not.mpr ⟨a, ![1], by simpa using ha.le, fun h => by simpa using congrFun h 0, ?_, ?_⟩
  · funext i; fin_cases i; simp [mulVec, dotProduct]
  · funext i; fin_cases i; simp [mulVec, dotProduct]

/-! ### Step 1 -/
lemma costs {a c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) :
    let w := √(a ^ 2 + c ^ 2)
    let P := a + w
    let us : ℝ → ℝ := fun t => -P * (Real.exp (t * -w) * x₀)
    0 ≤ P ∧ (∀ P', 0 ≤ P' ∧ 2 * a * P' + c ^ 2 - P' ^ 2 = 0 ↔ P' = P) ∧
    Ctrl us ∧ (∀ t, 0 ≤ t → X a x₀ us t = Real.exp (t * -w) * x₀) ∧
    J a c x₀ us = ENNReal.ofReal (P * x₀ ^ 2) ∧
    ∀ u, Ctrl u → ENNReal.ofReal (P * x₀ ^ 2) ≤ J a c x₀ u := by
  intro w P us
  have c2 : 0 < c ^ 2 := by positivity
  have w2 : w ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have aw : |a| < w := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  have P0 : 0 < P := by have := (abs_lt.mp aw).1; simp only [P]; linarith
  have minus : a - w < 0 := by have := (abs_lt.mp aw).2; linarith
  -- the zeros are `a ± w`, and only the one with the plus sign is nonnegative
  have zeros : ∀ P', 0 ≤ P' ∧ 2 * a * P' + c ^ 2 - P' ^ 2 = 0 ↔ P' = P := fun P' => by
    have fac : 2 * a * P' + c ^ 2 - P' ^ 2 = -((P' - (a + w)) * (P' - (a - w))) := by
      linear_combination -w2
    rw [fac, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨h, e | e⟩
      · exact e
      · linarith
    · rintro rfl; exact ⟨P0.le, Or.inl rfl⟩
  have sol := (solution_iff a c P).mpr ((zeros P).mpr rfl)
  have K : (mat 1)⁻¹ * (mat 1)ᵀ * mat P = mat P := by simp only [mat_inv, mat_transpose, mat_mul, one_mul]
  have neg : -mat P = mat (-P) := by ext i j; fin_cases i; fin_cases j; simp
  have ag : a + -P = -w := by simp only [P]; ring
  have q : ![x₀] ⬝ᵥ mat P *ᵥ ![x₀] = P * x₀ ^ 2 := by rw [mat_vec]; simp; ring
  have ric := (riccati (A := mat a) (B := mat 1) (C := mat c) (mat_transpose 1) posOne
    (stabilisable a) (detectable hc)).2 (mat P) sol
  obtain ⟨-, -, -, -, -, -, low⟩ := ric.2 ![x₀]
  have cus : Ctrl us := fb_ctrl (-P) (-w) x₀
  have opt : fb (mat a) (mat 1) (-((mat 1)⁻¹ * (mat 1)ᵀ * mat P)) ![x₀] = fun t => ![us t] := by
    rw [K, neg, fb_mat, ag]
  refine ⟨P0.le, zeros, cus, fun t ht => ?_, ?_, fun u hu => ?_⟩
  · have := fb_X a (-P) x₀ ht
    rwa [ag] at this
  · have := total_eq posOne ![x₀] (fb_control _ ![x₀])
      (opt_run (mat_transpose 1) posOne sol (detectable hc) ![x₀])
    rwa [opt, total_J a c x₀ cus, q] at this
  · rw [← total_J a c x₀ hu, ← q]
    exact low _ (ctrl hu)

/-- `x.ana.control.free-of-cost.solution`. For `c ≠ 0` the least value is `Px₀²` with
`P = a + √(a²+c²)`, attained by `u = -Px`, with the state `e^{-√(a²+c²)t}x₀`. For `c = 0`, `a > 0`
the control `0` costs nothing, its state is `e^{at}x₀`, the equation has the nonnegative solutions
`0` and `2a`, only `2a` gives a stable system, and the pair is not detectable. -/
theorem freeOfCost (a c x₀ : ℝ) :
    (c ≠ 0 →
      let w := √(a ^ 2 + c ^ 2)
      let P := a + w
      let us : ℝ → ℝ := fun t => -P * (Real.exp (t * -w) * x₀)
      0 ≤ P ∧ (∀ P', 0 ≤ P' ∧ 2 * a * P' + c ^ 2 - P' ^ 2 = 0 ↔ P' = P) ∧
      Ctrl us ∧ (∀ t, 0 ≤ t → X a x₀ us t = Real.exp (t * -w) * x₀) ∧
      J a c x₀ us = ENNReal.ofReal (P * x₀ ^ 2) ∧
      ∀ u, Ctrl u → ENNReal.ofReal (P * x₀ ^ 2) ≤ J a c x₀ u) ∧
    (0 < a →
      Ctrl (fun _ => 0) ∧ J a 0 x₀ (fun _ => 0) = 0 ∧
      (∀ t, X a x₀ (fun _ => 0) t = Real.exp (t * a) * x₀) ∧
      (x₀ ≠ 0 → Tendsto (fun t => |X a x₀ (fun _ => 0) t|) atTop atTop) ∧
      (∀ P, 0 ≤ P ∧ 2 * a * P - P ^ 2 = 0 ↔ P = 0 ∨ P = 2 * a) ∧
      ¬ Stable (mat (a - 0)) ∧ Stable (mat (a - 2 * a)) ∧
      (∀ t, 0 ≤ t → X a x₀ (fun t => -(2 * a) * (Real.exp (t * -a) * x₀)) t =
        Real.exp (t * -a) * x₀) ∧
      ¬ Detectable (mat a) (mat 0)) := by
  refine ⟨fun hc => costs hc x₀, fun ha => ?_⟩
  have st : ∀ t, X a x₀ (fun _ => 0) t = Real.exp (t * a) * x₀ := fun t => by simp [X]
  refine ⟨fun T => MemLp.zero', by simp [J], st, fun h => ?_, fun P => ?_, ?_, ?_, fun t ht => ?_,
    not_detectable ha⟩
  · simp only [st, abs_mul, Real.abs_exp]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha)).atTop_mul_const
      (abs_pos.mpr h)
  · rw [show 2 * a * P - P ^ 2 = P * (2 * a - P) by ring, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨-, e | e⟩
      · exact Or.inl e
      · exact Or.inr e.symm
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, Or.inl rfl⟩
      · exact ⟨by linarith, Or.inr rfl⟩
  · rw [stable_mat]; linarith
  · rw [stable_mat]; linarith
  · have := fb_X a (-(2 * a)) x₀ ht
    rwa [show a + -(2 * a) = -a by ring] at this

end Arche.Lessons.Control.FreeOfCost
