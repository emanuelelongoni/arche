import Mathlib
import Arche.Lessons.Spectral.Schur

noncomputable section
namespace Arche.Lessons.LieGroups.Derivative
open NormedSpace Filter
open scoped Topology

/-- The derivative of a directional derivative along a curve. -/
lemma second_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (h : ContDiff ℝ ⊤ f) (p v w : E)
    (r : ℝ → E) (t : ℝ) (hp : r t = p) (hg : HasDerivAt r v t) :
    HasDerivAt (fun u => fderiv ℝ f (r u) w) (fderiv ℝ (fderiv ℝ f) p v w) t := by
  subst hp
  have dg : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (r t)) (r t) :=
    (h.fderiv_right (m := ⊤) (by simp)).differentiable (by simp) _ |>.hasFDerivAt
  have a : HasFDerivAt (fun x => fderiv ℝ f x w) ((ContinuousLinearMap.apply ℝ F w).comp
      (fderiv ℝ (fderiv ℝ f) (r t))) (r t) :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp _ dg
  exact a.comp_hasDerivAt t hg

section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The bounded operator `Y ↦ XY - YX`. -/
def adL (X : R) : R →L[ℝ] R :=
  ContinuousLinearMap.mul ℝ R X - (ContinuousLinearMap.mul ℝ R).flip X

@[simp] lemma adL_apply (X Y : R) : adL X Y = X * Y - Y * X := rfl

lemma smul_iter (L : R →L[ℝ] R) (t : ℝ) (k : ℕ) (Y : R) :
    ((t • L) ^ k) Y = t ^ k • (L ^ k) Y := by
  induction k generalizing Y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ L, pow_succ t]
    change ((t • L) ^ k) (t • L Y) = _ • (L ^ k) (L Y)
    rw [ih, map_smul, smul_smul]

variable [CompleteSpace R]

lemma inv_exp (x : R) : exp x * exp (-x) = 1 ∧ exp (-x) * exp x = 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  constructor
  · rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  · rw [← exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

/-- Step 1. Both sides solve `Z' = [X, Z]` with `Z(0) = Y`. -/
theorem conjugation (X Y : R) (s : ℝ) :
    exp (s • X) * Y * exp (-(s • X)) = exp (s • adL X) Y := by
  have left (s : ℝ) : HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (s • -X))
      (adL X (exp (s • X) * Y * exp (s • -X))) s := by
    convert ((hasDerivAt_exp_smul_const' X s).mul_const Y).mul
      (hasDerivAt_exp_smul_const (-X) s) using 1
    rw [adL_apply]; noncomm_ring
  have right (s : ℝ) : HasDerivAt (fun s : ℝ => exp (s • adL X) Y)
      (adL X (exp (s • adL X) Y)) s :=
    ((ContinuousLinearMap.apply ℝ R Y).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (adL X) s))
  have e := ODE_solution_unique_univ (v := fun _ => adL X) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => (adL X).lipschitzWith.lipschitzOnWith) (fun t => ⟨left t, trivial⟩)
    (fun t => ⟨right t, trivial⟩) (by
      have z : (0 : ℝ) • adL X = 0 := ContinuousLinearMap.ext fun _ => by simp
      simp only [z, zero_smul, exp_zero, one_mul, mul_one]
      rfl)
  simpa using congrFun e s

/-- The map `(s, x) ↦ e^{sx}`. -/
def E (p : ℝ × R) : R := exp (p.1 • p.2)

lemma smoothExp : ContDiff ℝ ⊤ (exp : R → R) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

lemma smooth : ContDiff ℝ ⊤ (E : ℝ × R → R) := smoothExp.comp (contDiff_fst.smul contDiff_snd)

/-- The derivative of `e^{sX}` when `X` moves in the direction `V`. -/
def vary (X V : R) (s : ℝ) : R := fderiv ℝ (E : ℝ × R → R) (s, X) (0, V)

lemma vary_line (X V : R) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (s • (X + u • V))) (vary X V s) 0 := by
  have a : HasDerivAt (fun u : ℝ => (s, X + u • V)) ((0 : ℝ), V) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
    rw [one_smul] at h
    exact (hasDerivAt_const (0 : ℝ) s).prodMk h
  have d := (smooth (R := R)).differentiable (by simp) (s, X + (0 : ℝ) • V)
  have := d.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
  rw [zero_smul, add_zero] at this
  exact this

/-- The two derivatives of `e^{sX}` may be exchanged. -/
lemma mixed (X V : R) (s : ℝ) :
    HasDerivAt (vary X V) (V * exp (s • X) + X * vary X V s) s := by
  let g := fderiv ℝ (E : ℝ × R → R)
  have symm : fderiv ℝ g (s, X) (1, 0) (0, V) = fderiv ℝ g (s, X) (0, V) (1, 0) :=
    (smooth (R := R)).contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, V)
  have horizontal (x : R) : g (s, x) (1, 0) = x * exp (s • x) := by
    have a : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : R)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have h := ((smooth (R := R)).differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s a
    exact h.unique (hasDerivAt_exp_smul_const' x s)
  have a : HasDerivAt (fun u : ℝ => (s, X + u • V)) ((0 : ℝ), V) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
    rw [one_smul] at h
    exact (hasDerivAt_const (0 : ℝ) s).prodMk h
  have value : fderiv ℝ g (s, X) (0, V) (1, 0) = V * exp (s • X) + X * vary X V s := by
    have l := second_line E smooth (s, X) (0, V) (1, 0) _ 0 (by simp) a
    have l : HasDerivAt (fun u : ℝ => (X + u • V) * exp (s • (X + u • V)))
        (fderiv ℝ g (s, X) (0, V) (1, 0)) 0 :=
      l.congr_of_eventuallyEq (Eventually.of_forall fun u => (horizontal _).symm)
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
    have r := h.mul (vary_line X V s)
    have e := l.unique r
    simp only [id, one_smul, zero_smul, add_zero] at e
    exact e
  have b : HasDerivAt (fun u : ℝ => (u, X)) ((1 : ℝ), (0 : R)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s X)
  have l := second_line E smooth (s, X) (1, 0) (0, V) _ s rfl b
  exact l.congr_deriv (symm.trans value)

/-- Step 2: `F(s) = e^{-sX} ∂e^{sX}` has the derivative `e^{-s ad X}(V)`. -/
lemma transported (X V : R) (s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • -X) * vary X V s) (exp ((-s) • adL X) V) s := by
  have d := (hasDerivAt_exp_smul_const (-X) s).mul (mixed X V s)
  convert d using 1
  rw [← conjugation, neg_smul, neg_neg, smul_neg]
  noncomm_ring

/-- The coefficients of `(1 - e^{-z})/z`. -/
def c (k : ℕ) : ℝ := (-1) ^ k / (k + 1).factorial

/-- Step 2: integrate the series term by term. -/
theorem series (X V : R) :
    HasSum (fun k : ℕ => c k • (adL X ^ k) V) (exp (-X) * vary X V 1) := by
  have F0 : vary X V 0 = 0 := by
    have h := vary_line X V 0
    simp only [zero_smul] at h
    exact h.unique (hasDerivAt_const _ _)
  have cont : Continuous fun s : ℝ => exp ((-s) • adL X) V := by
    let _ := NormedAlgebra.restrictScalars ℚ ℝ (R →L[ℝ] R)
    exact (exp_continuous.comp (by fun_prop)).clm_apply continuous_const
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => transported X V s) (cont.intervalIntegrable _ _)
  simp only [F0, mul_zero, sub_zero, one_smul] at int
  rw [← int]
  have term (k : ℕ) : ∫ s in (0 : ℝ)..1, ((k.factorial : ℝ)⁻¹ * (-s) ^ k) • (adL X ^ k) V =
      c k • (adL X ^ k) V := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have np (s : ℝ) : (-s) ^ k = (-1) ^ k * s ^ k := neg_pow s k
    rw [intervalIntegral.integral_congr (g := fun s : ℝ =>
      (k.factorial : ℝ)⁻¹ * ((-1) ^ k * s ^ k)) fun s _ => by simp only [np s]]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      c, Nat.factorial_succ]
    push_cast
    field_simp
    simp
  simp_rw [← term]
  have summ := (norm_expSeries_summable' (𝕂 := ℝ) (adL X)).mul_right ‖V‖
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => ‖(k.factorial : ℝ)⁻¹ • adL X ^ k‖ * ‖V‖) (fun k => ?_) (fun k => ?_)
    (Eventually.of_forall fun _ _ => summ) (by simp) ?_
  · exact (by fun_prop : Continuous fun s : ℝ =>
      ((k.factorial : ℝ)⁻¹ * (-s) ^ k) • (adL X ^ k) V).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [mul_comm, mul_smul, norm_smul, norm_pow, norm_neg]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)).trans ?_
    · rw [Real.norm_of_nonneg hs.1.le]; exact hs.2
    · exact ((k.factorial : ℝ)⁻¹ • adL X ^ k).le_opNorm V
  · refine Eventually.of_forall fun s _ => ?_
    have h := (exp_series_hasSum_exp' (𝕂 := ℝ) ((-s) • adL X)).mapL
      (ContinuousLinearMap.apply ℝ R V)
    refine h.congr_fun fun k => ?_
    change _ = (k.factorial : ℝ)⁻¹ • (((-s) • adL X) ^ k) V
    rw [smul_iter, mul_smul]

/-- Step 2 as a formula for the derivative of the exponential. -/
theorem direction (X V : R) :
    HasSum (fun k : ℕ => c k • (adL X ^ k) V) (exp (-X) * fderiv ℝ exp X V) := by
  have h := vary_line X V 1
  simp only [one_smul] at h
  have a : HasDerivAt (fun u : ℝ => X + u • V) V 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
    rwa [one_smul] at h
  have d := (smoothExp (R := R)).differentiable (by simp) (X + (0 : ℝ) • V)
  have h' := d.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
  have e := h.unique h'
  rw [zero_smul, add_zero] at e
  rw [← e]
  exact series X V

end Algebra

/-! ### Step 3, for complex matrices -/

/-- The function `φ(z) = ∑ (-1)^k z^k / (k+1)!`. -/
def phi (z : ℂ) : ℂ := ∑' k : ℕ, (c k : ℂ) * z ^ k

lemma phi_sum (z : ℂ) : HasSum (fun k : ℕ => (c k : ℂ) * z ^ k) (phi z) := by
  refine (Summable.of_norm_bounded (NormedSpace.norm_expSeries_div_summable z) fun k => ?_).hasSum
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, div_eq_inv_mul]
  gcongr
  rw [c, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Real.norm_natCast]
  gcongr
  exact Nat.le_succ k

lemma phi_mul (z : ℂ) : z * phi z = 1 - Complex.exp (-z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-z)
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h1
  have h2 := ((phi_sum z).mul_left z).neg
  have e := h2.unique (h1.congr_fun fun k => ?_)
  · linear_combination -e
  · rw [c]; push_cast; rw [neg_pow z, pow_succ, pow_succ]; ring

/-- The zeros of `φ` are the numbers `2πik` with `k ≠ 0`. -/
lemma phi_zero (z : ℂ) : phi z = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ z = 2 * Real.pi * Complex.I * k := by
  by_cases hz : z = 0
  · subst hz
    have one : phi 0 = 1 := by
      refine (phi_sum 0).unique ?_
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 2 with k
      rcases k with _ | k <;> simp [c]
    rw [one]
    refine iff_of_false one_ne_zero ?_
    rintro ⟨k, hk, h⟩
    simp [hk, Real.pi_ne_zero, Complex.I_ne_zero] at h
  · have : phi z = 0 ↔ Complex.exp (-z) = 1 := by
      constructor
      · intro h
        have := phi_mul z
        rw [h, mul_zero] at this
        linear_combination this
      · intro h
        have := phi_mul z
        rw [h, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_left hz
    rw [this, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, h⟩
      refine ⟨-k, ?_, ?_⟩
      · rintro h0
        exact hz (by rw [neg_eq_zero.mp h0] at h; simpa using h)
      · push_cast; linear_combination -h
    · rintro ⟨k, _, h⟩
      exact ⟨-k, by push_cast; linear_combination -h⟩

open Matrix
open scoped Matrix.Norms.Operator

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-- A basis in which the matrix is triangular. -/
lemma triangular (X : M n) : ∃ U : (M n)ˣ, (U⁻¹.val * X * U.val).IsUpperTriangular := by
  obtain ⟨b, hb⟩ := Spectral.Schur.schur (Matrix.toEuclideanLin X)
  have fr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  let f := b.reindex (finCongr fr)
  have hf (i j : Fin n) (h : j < i) : inner ℂ (f i) (Matrix.toEuclideanLin X (f j)) = 0 := by
    have := hb ((finCongr fr).symm i) ((finCongr fr).symm j) (by simpa using h)
    simpa [LinearMap.toMatrix_apply, b.repr_apply_apply, f] using this
  let P : M n := Matrix.of fun i j => f j i
  have ent (A : M n) (i j : Fin n) :
      (Pᴴ * A * P) i j = inner ℂ (f i) (Matrix.toEuclideanLin A (f j)) := by
    have act (v : EuclideanSpace ℂ (Fin n)) (a : Fin n) :
        (Matrix.toEuclideanLin A v) a = ∑ x, A a x * v x := rfl
    simp only [Matrix.mul_apply, PiLp.inner_apply, act, P, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.inner_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [starRingEnd_apply]
    ring
  have one : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.one_apply, ← f.inner_eq_ite]
    simp only [Matrix.mul_apply, PiLp.inner_apply, P, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨⟨P, Pᴴ, mul_eq_one_comm.mp one, one⟩, fun i j h => ?_⟩
  exact (ent X i j).trans (hf i j h)

/-- `Y ↦ XY - YX` as a complex linear map. -/
def adC (X : M n) : M n →ₗ[ℂ] M n := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

lemma adC_pow (X Y : M n) (k : ℕ) : (adC X ^ k) Y = (adL X ^ k) Y := by
  induction k generalizing Y with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih _

/-- The order on the matrices with one entry `1`: by the row, and then against the column. -/
abbrev Pos (n : ℕ) := Fin n ×ₗ (Fin n)ᵒᵈ

def units (n : ℕ) : Module.Basis (Pos n) ℂ (M n) :=
  (Matrix.stdBasis ℂ (Fin n) (Fin n)).reindex
    ((Equiv.prodCongr (Equiv.refl _) OrderDual.toDual).trans toLex)

/-- Conjugation with an invertible matrix. -/
def conj (U : (M n)ˣ) : M n ≃ₗ[ℂ] M n where
  toFun Z := U.val * Z * U⁻¹.val
  invFun Z := U⁻¹.val * Z * U.val
  map_add' := by intros; noncomm_ring
  map_smul' := by intros; simp
  left_inv Z := by simp [mul_assoc]
  right_inv Z := by simp [mul_assoc]

/-- The coordinates in the conjugated basis. -/
lemma coordinates (U : (M n)ˣ) (Y : M n) (a d : Fin n) :
    ((units n).map (conj U)).repr Y (toLex (a, OrderDual.toDual d)) =
      (U⁻¹.val * Y * U.val) a d := by
  rfl

lemma unitsVector (a d : Fin n) :
    units n (toLex (a, OrderDual.toDual d)) = Matrix.single a d 1 := by
  simp [units, Matrix.stdBasis_eq_single]

/-- The matrix of `ad X` in this basis is triangular, with the differences on the diagonal. -/
lemma adMatrix (X : M n) (U : (M n)ˣ) (hU : (U⁻¹.val * X * U.val).IsUpperTriangular) :
    let b := (units n).map (conj U)
    let T := U⁻¹.val * X * U.val
    (LinearMap.toMatrix b b (adC X)).IsUpperTriangular ∧
    ∀ i j : Fin n, LinearMap.toMatrix b b (adC X) (toLex (i, OrderDual.toDual j))
      (toLex (i, OrderDual.toDual j)) = T i i - T j j := by
  intro b T
  have entry (a d i j : Fin n) : LinearMap.toMatrix b b (adC X) (toLex (a, OrderDual.toDual d))
      (toLex (i, OrderDual.toDual j)) =
      (if j = d then T a i else 0) - if i = a then T j d else 0 := by
    rw [LinearMap.toMatrix_apply, coordinates]
    have : U⁻¹.val * adC X (b (toLex (i, OrderDual.toDual j))) * U.val =
        T * Matrix.single i j 1 - Matrix.single i j 1 * T := by
      rw [Module.Basis.map_apply, unitsVector]
      change U⁻¹.val * (X * (U.val * _ * U⁻¹.val) - (U.val * _ * U⁻¹.val) * X) * U.val = _
      have e : U⁻¹.val * U.val = 1 := U.inv_mul
      calc _ = U⁻¹.val * X * U.val * Matrix.single i j 1 * (U⁻¹.val * U.val) -
          (U⁻¹.val * U.val) * Matrix.single i j 1 * (U⁻¹.val * X * U.val) := by noncomm_ring
        _ = _ := by rw [e, mul_one, one_mul]
    rw [this, Matrix.sub_apply]
    congr 1
    · simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    · simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  constructor
  · intro p q h
    obtain ⟨a, d⟩ := p
    obtain ⟨i, j⟩ := q
    change toLex (i, j) < toLex (a, d) at h
    refine (entry a (OrderDual.ofDual d) i (OrderDual.ofDual j)).trans ?_
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, h'⟩
    · rw [ite_eq_right h.ne]
      simp only [show T a i = 0 from hU h, ite_self, sub_zero]
    · have h' : OrderDual.ofDual d < OrderDual.ofDual j := h'
      rw [ite_eq_right h'.ne']
      simp only [show T (OrderDual.ofDual j) (OrderDual.ofDual d) = 0 from hU h', ite_self, sub_zero]
  · intro i j
    simpa using entry i j i j

/-- Step 2 for complex matrices and complex directions. -/
lemma directionC (X V : M n) :
    HasSum (fun k : ℕ => (c k : ℂ) • (adC X ^ k) V) (exp (-X) * fderiv ℂ exp X V) := by
  have d : DifferentiableAt ℂ (exp : M n → M n) X := (exp_analytic (𝕂 := ℂ) X).differentiableAt
  have e : fderiv ℝ (exp : M n → M n) X V = fderiv ℂ exp X V :=
    congrArg (fun L : M n →L[ℝ] M n => L V) (d.fderiv_restrictScalars ℝ)
  have h : HasSum (fun k : ℕ => c k • (adL X ^ k) V) (exp (-X) * fderiv ℂ exp X V) :=
    e ▸ direction X V
  refine h.congr_fun fun k => ?_
  rw [adC_pow]
  ext i j
  simp

lemma invM (X : M n) : exp X * exp (-X) = 1 ∧ exp (-X) * exp X = 1 := inv_exp X

/-- Step 3, part (c). -/
theorem invertible (X : M n) :
    Function.Bijective (fderiv ℂ exp X : M n → M n) ↔
      ∀ a ∈ spectrum ℂ X, ∀ d ∈ spectrum ℂ X, ∀ k : ℤ, k ≠ 0 →
        a - d ≠ 2 * Real.pi * Complex.I * k := by
  obtain ⟨U, hU⟩ := triangular X
  set T := U⁻¹.val * X * U.val with hT
  let b := (units n).map (conj U)
  obtain ⟨tri, dia⟩ := adMatrix X U hU
  set A := LinearMap.toMatrix b b (adC X) with hA
  let G : M n →ₗ[ℂ] M n := (LinearMap.mulLeft ℂ (exp (-X))).comp (fderiv ℂ exp X).toLinearMap
  have bij : Function.Bijective (fderiv ℂ exp X : M n → M n) ↔ Function.Bijective G := by
    have u : Function.Bijective fun Y : M n => exp (-X) * Y :=
      ⟨fun Y Z h => by
        have := congrArg (exp X * ·) h
        simpa only [← mul_assoc, (invM X).1, one_mul] using this,
       fun Y => ⟨exp X * Y, by simp only [← mul_assoc, (invM X).2, one_mul]⟩⟩
    exact (u.of_comp_iff' _).symm
  have ent (p q : Pos n) :
      HasSum (fun k : ℕ => (c k : ℂ) * (A ^ k) p q) (LinearMap.toMatrix b b G p q) := by
    rw [LinearMap.toMatrix_apply]
    have l := (directionC X (b q)).map (b.coord p)
      (b.coord p).continuous_of_finiteDimensional
    refine l.congr_fun fun k => ?_
    have pw : A ^ k = LinearMap.toMatrix b b (adC X ^ k) := LinearMap.toMatrix_pow b _ k
    have en : (A ^ k) p q = b.coord p ((adC X ^ k) (b q)) := by
      rw [pw, LinearMap.toMatrix_apply]; rfl
    rw [en, Function.comp_apply, map_smul, smul_eq_mul]
  have triG : (LinearMap.toMatrix b b G).IsUpperTriangular := by
    intro p q h
    refine (ent p q).unique ?_
    simp only [show ∀ k, (A ^ k) p q = 0 from fun k => tri.pow k h, mul_zero]
    exact hasSum_zero
  have diagPow (k : ℕ) : (A ^ k).diag = A.diag ^ k := by
    induction k with
    | zero => ext p; simp
    | succ k ih => rw [pow_succ, pow_succ, IsUpperTriangular.diag_mul (tri.pow k) tri, ih]
  have diagG (p : Pos n) : LinearMap.toMatrix b b G p p = phi (A p p) := by
    refine (ent p p).unique ?_
    have e (k : ℕ) : (A ^ k) p p = A p p ^ k := congrFun (diagPow k) p
    simp only [e]
    exact phi_sum _
  have spec (a : ℂ) : a ∈ spectrum ℂ X ↔ ∃ i, T i i = a := by
    have cp : X.charpoly = T.charpoly := by
      refine (charpoly_eq_of_mul_eq_mul (P := U⁻¹.val)
        ((isUnit_iff_isUnit_det _).mp U⁻¹.isUnit).ne_zero ?_).symm
      rw [hT, mul_assoc _ U.val, U.mul_inv, mul_one]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, cp, charpoly_of_isUpperTriangular _ hU,
      Polynomial.isRoot_prod]
    simp [sub_eq_zero, eq_comm]
  rw [bij, ← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, ← LinearMap.det_toMatrix b,
    det_of_isUpperTriangular triG, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff, diagG, ne_eq, phi_zero, not_exists, not_and]
  constructor
  · intro h a ha d hd k hk
    obtain ⟨i, rfl⟩ := (spec a).mp ha
    obtain ⟨j, rfl⟩ := (spec d).mp hd
    rw [← dia i j]
    exact h _ k hk
  · rintro h ⟨i, j⟩ k hk
    have := h _ ((spec _).mpr ⟨i, rfl⟩) _ ((spec _).mpr ⟨OrderDual.ofDual j, rfl⟩) k hk
    rwa [← dia i (OrderDual.ofDual j)] at this

/-- grp.lie.derivative.proof. Conjugation, the derivative along a curve, and invertibility. -/
theorem derivative :
    (∀ X Y : M n, exp X * Y * exp (-X) = exp (adL X) Y) ∧
    (∀ (X : ℝ → M n) (V : M n) (t : ℝ), HasDerivAt X V t →
      HasDerivAt (fun t => exp (X t))
        (exp (X t) * ∑' k : ℕ, ((-1) ^ k / (k + 1).factorial : ℝ) • (adL (X t) ^ k) V) t) ∧
    (∀ X : M n, Function.Bijective (fderiv ℂ exp X : M n → M n) ↔
      ∀ a ∈ spectrum ℂ X, ∀ d ∈ spectrum ℂ X, ∀ k : ℤ, k ≠ 0 →
        a - d ≠ 2 * Real.pi * Complex.I * k) := by
  refine ⟨fun X Y => ?_, fun X V t h => ?_, invertible⟩
  · have h := conjugation X Y 1
    rw [one_smul, one_smul] at h
    exact h
  · have d := (smoothExp (R := M n)).differentiable (by simp) (X t)
    have e := (direction (X t) V).tsum_eq
    have v : exp (X t) * ∑' k : ℕ, ((-1) ^ k / (k + 1).factorial : ℝ) • (adL (X t) ^ k) V =
        fderiv ℝ exp (X t) V := by
      refine (congrArg (exp (X t) * ·) e).trans ?_
      change exp (X t) * (exp (-X t) * fderiv ℝ exp (X t) V) = _
      rw [← mul_assoc, (invM (X t)).1, one_mul]
    exact (d.hasFDerivAt.comp_hasDerivAt t h).congr_deriv v.symm

end Arche.Lessons.LieGroups.Derivative

