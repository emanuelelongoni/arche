import Arche.Lessons.Brownian.SphereUnique
import Arche.Lessons.Approximation.Orthogonal

/-!
# Integrals over the sphere of functions of one scalar product

For a point `x` of the unit sphere `S` of `ℝⁿ`, `n ≥ 3`, and a polynomial `p`

`∫_S p(⟨x, y⟩) dy = c' ∫_{-1}^{1} p(t) (1 - t²)^((n-3)/2) dt` with `c' > 0` (`slice`).

This is used in `geo.packing.positive-polynomials.proof`, Step 2. Both sides are compared on the
powers of `t`: the odd ones give `0`, and for the others both sides satisfy
`(j + n) m_{j+2} = (j + 1) m_j`. On the interval this is an integration by parts, and on the sphere
one in the ball. The file also has the polynomials `P_k` of `geo.packing.positive-polynomials`.
-/

open MeasureTheory Metric Set Filter Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E S σ B)

namespace Arche.Lessons.Packing.Slices
noncomputable section

variable {n : ℕ}

/-! ### The weight on the interval -/

/-- The weight `(1 - t²)^((n-3)/2)`. -/
def weight (n : ℕ) (t : ℝ) : ℝ := (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)

lemma half_nonneg (hn : 3 ≤ n) : 0 ≤ ((n : ℝ) - 3) / 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma continuous_weight (hn : 3 ≤ n) : Continuous (weight n) :=
  (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).rpow_const fun _ => Or.inr (half_nonneg hn)

/-- The weight on `(-1, 1)`, in the form of `ana.approx.orthogonal`. -/
def W (hn : 3 ≤ n) : Approximation.Orthogonal.Weight where
  I := Ioo (-1) 1
  op := isOpen_Ioo
  ne := ⟨0, by norm_num⟩
  interval := ordConnected_Ioo
  w := weight n
  cont := (continuous_weight hn).continuousOn
  pos t ht := Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
  moments k := ((by have := continuous_weight hn; fun_prop :
    Continuous fun t : ℝ => |t| ^ k * weight n t).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma L_eq (hn : 3 ≤ n) (p : ℝ[X]) :
    (W hn).L p = ∫ t in (-1 : ℝ)..1, p.eval t * weight n t := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rfl

/-- `(j + n) m_{j+2} = (j + 1) m_j` for `m_j = ∫ t^j (1 - t²)^((n-3)/2) dt`. -/
lemma moment_step (hn : 3 ≤ n) (j : ℕ) :
    ((j : ℝ) + n) * (W hn).L (X ^ (j + 2)) = (j + 1) * (W hn).L (X ^ j) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have cw := continuous_weight hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 1 ≤ a := by simp only [a]; linarith
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ (j + 1) * (1 - t ^ 2) ^ a)
      (((j + 1 : ℕ) : ℝ) * t ^ j * (1 - t ^ 2) ^ a +
        t ^ (j + 1) * (-(2 * t) * a * (1 - t ^ 2) ^ (a - 1))) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := (hasDerivAt_pow (j + 1) t).mul (h1.rpow_const (p := a) (Or.inr ha))
    rw [Nat.add_sub_cancel] at h2
    exact h2
  have ea : a - 1 = ((n : ℝ) - 3) / 2 := by simp only [a]; ring
  have e0 : (0 : ℝ) ^ a = 0 := Real.zero_rpow (by linarith)
  have split (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (1 - t ^ 2) ^ a = weight n t * (1 - t ^ 2) := by
    have h : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [weight, ← ea, ← Real.rpow_add_one' h (by linarith)]
    congr 1; ring
  have cont : Continuous fun t : ℝ => ((j + 1 : ℕ) : ℝ) * t ^ j * (1 - t ^ 2) ^ a +
      t ^ (j + 1) * (-(2 * t) * a * (1 - t ^ 2) ^ (a - 1)) := by
    have c1 : Continuous fun t : ℝ => (1 - t ^ 2) ^ a :=
      (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).rpow_const fun _ => Or.inr (by linarith)
    have c2 : Continuous fun t : ℝ => (1 - t ^ 2) ^ (a - 1) :=
      (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).rpow_const fun _ => Or.inr (by linarith)
    fun_prop
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun t _ => hd t) (cont.intervalIntegrable _ _)
  have zero : (∫ t in (-1 : ℝ)..1, ((j + 1 : ℝ) * (t ^ j * weight n t) -
      (j + n) * (t ^ (j + 2) * weight n t))) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans (int.trans (by simp [e0]))
    rw [uIcc_of_le (by norm_num)] at ht
    rw [split t ht, ea, show (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = weight n t from rfl]
    simp only [a]
    push_cast
    ring
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at zero
  simp only [L_eq, eval_pow, eval_X]
  linarith

lemma moment_one (hn : 3 ≤ n) : (W hn).L X = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t => t * weight n t
  have e (t : ℝ) : -t * weight n (-t) = -(t * weight n t) := by simp [weight]
  simp only [e, intervalIntegral.integral_neg, neg_neg] at h
  rw [L_eq]
  simp only [eval_X]
  linarith

lemma moment_zero_pos (hn : 3 ≤ n) : 0 < (W hn).L 1 := by
  simpa using (W hn).square 1 one_ne_zero

/-! ### The sphere -/

/-- The surface measure does not change under rotations. -/
lemma rotate (L : E n ≃ₗᵢ[ℝ] E n) {g : E n → ℝ} (hg : Continuous g) :
    ∫ θ : S n, g (L θ) ∂σ n = ∫ θ : S n, g θ ∂σ n := by
  have h := congrArg (fun μ : Measure (E n) => ∫ y, g y ∂μ)
    (Brownian.SphereUnique.uniform_rotate L)
  rw [integral_map L.continuous.measurable.aemeasurable hg.aestronglyMeasurable,
    Brownian.SphereUnique.uniform, integral_map measurable_subtypeVal.aemeasurable
      (show Continuous fun y => g (L y) from hg.comp L.continuous).aestronglyMeasurable,
    integral_map measurable_subtypeVal.aemeasurable hg.aestronglyMeasurable,
    integral_smul_measure, integral_smul_measure] at h
  rcases eq_or_ne (σ n) 0 with h0 | h0
  · simp [h0]
  · refine smul_right_injective ℝ ?_ h
    exact (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr h0))).ne'

lemma power_integral (m : ℕ) : ∫ t in (0 : ℝ)..1, t ^ m = 1 / ((m : ℝ) + 1) := by
  rw [integral_pow]; simp

/-- `(j + n) M_{j+2} = (j + 1) M_j` for `M_j = ∫_S y_i^j dy`: integration by parts in the ball. -/
lemma sphere_step (hn : 3 ≤ n) (i : Fin n) (j : ℕ) :
    ((j : ℝ) + n) * ∫ θ : S n, θ.1 i ^ (j + 2) ∂σ n = (j + 1) * ∫ θ : S n, θ.1 i ^ j ∂σ n := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hc : ContDiff ℝ 1 fun y : E n => y i ^ (j + 1) := by fun_prop
  have key := Pde.MeanValue.ibp _ hc i
  have hD (y : E n) : Pde.MeanValue.D (fun y : E n => y i ^ (j + 1)) i y = (j + 1) * y i ^ j := by
    have h1 : HasFDerivAt (fun y : E n => y i) (EuclideanSpace.proj i : E n →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt
    rw [Pde.MeanValue.D, (h1.pow (j + 1)).fderiv]
    simp [Pde.MeanValue.e]
  have cw : Continuous (Pde.MeanValue.w (n := n)) := by unfold Pde.MeanValue.w; fun_prop
  simp only [hD] at key
  rw [Pde.MeanValue.polar _ (by fun_prop) one_pos, Pde.MeanValue.polar _ (by fun_prop) one_pos]
    at key
  have left (t : ℝ) : t ^ (n - 1) * Pde.MeanValue.surface (fun y : E n => y i * y i ^ (j + 1)) t =
      t ^ (n + j + 1) * ∫ θ : S n, θ.1 i ^ (j + 2) ∂σ n := by
    have e (θ : S n) : (t • θ.1) i * (t • θ.1) i ^ (j + 1) = t ^ (j + 2) * θ.1 i ^ (j + 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    simp only [Pde.MeanValue.surface, e, integral_const_mul]
    rw [← mul_assoc, ← pow_add]
    congr 2; omega
  have right (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : t ^ (n - 1) * Pde.MeanValue.surface
      (fun y : E n => (j + 1) * y i ^ j * Pde.MeanValue.w y) t =
      (t ^ (n + j - 1) - t ^ (n + j + 1)) * ((j + 1) / 2 * ∫ θ : S n, θ.1 i ^ j ∂σ n) := by
    rw [uIcc_of_le zero_le_one] at ht
    have e (θ : S n) : (j + 1) * (t • θ.1) i ^ j * Pde.MeanValue.w (t • θ.1) =
        t ^ j * (1 - t ^ 2) * ((j + 1) / 2) * θ.1 i ^ j := by
      have hθ : ‖t • θ.1‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one, Real.norm_of_nonneg ht.1]
      rw [Pde.MeanValue.w, hθ, min_eq_left ht.2]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    simp only [Pde.MeanValue.surface, e, integral_const_mul]
    rw [show n + j - 1 = (n - 1) + j by omega, show n + j + 1 = (n - 1) + j + 2 by omega]
    ring
  rw [intervalIntegral.integral_congr fun t _ => left t, intervalIntegral.integral_congr right,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), power_integral, power_integral] at key
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [Nat.cast_sub (by omega)] at key
  push_cast at key
  have h1 : (n : ℝ) + j ≠ 0 := by positivity
  have h2 : (n : ℝ) + j + 1 + 1 ≠ 0 := by positivity
  rw [show (n : ℝ) + j - 1 + 1 = n + j by ring] at key
  field_simp at key
  linarith

/-- The constant `c'`: the area of the sphere over `∫ (1 - t²)^((n-3)/2) dt`. -/
def ratio (hn : 3 ≤ n) : ℝ := (σ n).real univ / (W hn).L 1

lemma area_pos (hn : 3 ≤ n) : 0 < (σ n).real univ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

lemma ratio_pos (hn : 3 ≤ n) : 0 < ratio hn := div_pos (area_pos hn) (moment_zero_pos hn)

lemma coordinate_powers (hn : 3 ≤ n) (i : Fin n) (j : ℕ) :
    ∫ θ : S n, θ.1 i ^ j ∂σ n = ratio hn * (W hn).L (X ^ j) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [ratio, div_mul_cancel₀ _ (moment_zero_pos hn).ne']
  | one =>
    have h := rotate (LinearIsometryEquiv.neg ℝ : E n ≃ₗᵢ[ℝ] E n)
      (by fun_prop : Continuous fun y : E n => y i)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, integral_neg] at h
    simp only [pow_one, moment_one, mul_zero]
    linarith
  | more j ih _ =>
    have h1 := sphere_step hn i j
    have h2 := moment_step hn j
    rw [ih] at h1
    have : (j : ℝ) + n ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    rw [h1]
    linear_combination -(ratio hn) * h2

/-- `∫_S p(⟨x, y⟩) dy = c' ∫ p(t) (1 - t²)^((n-3)/2) dt` for each point `x` of the sphere. -/
theorem slice (hn : 3 ≤ n) {x : E n} (hx : ‖x‖ = 1) (p : ℝ[X]) :
    ∫ θ : S n, p.eval ⟪x, θ.1⟫ ∂σ n = ratio hn * (W hn).L p := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨L, hL⟩ := Brownian.SphereUnique.exists_rotation (x := EuclideanSpace.single i (1 : ℝ))
    (y := x) (by simp [hx])
  have hc : Continuous fun y : E n => p.eval ⟪x, y⟫ := by fun_prop
  rw [← rotate L hc]
  have e (θ : S n) : ⟪x, L θ.1⟫ = θ.1 i := by
    rw [← hL, L.inner_map_map, EuclideanSpace.inner_single_left]; simp
  simp only [e]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, map_add, mul_add]
    have int (p : ℝ[X]) : Integrable (fun θ : S n => p.eval (θ.1 i)) (σ n) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [integral_add (int p) (int q), hp (by fun_prop), hq (by fun_prop)]
  | monomial j a =>
    simp only [eval_monomial, integral_const_mul]
    rw [coordinate_powers hn, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    ring

/-! ### The polynomials `P_k` -/

/-- `P` is the polynomial `P_k` of `geo.packing.positive-polynomials`: it has the degree `k` and
the value `1` at `1`, and it is orthogonal to all polynomials of smaller degree for the weight
`(1 - t²)^((n-3)/2)` on `[-1, 1]`. -/
structure IsP (n k : ℕ) (P : ℝ[X]) : Prop where
  degree : P.degree = k
  one : P.eval 1 = 1
  orthogonal : ∀ p : ℝ[X], p.degree < k →
    ∫ t in (-1 : ℝ)..1, P.eval t * p.eval t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) = 0

lemma IsP.L_mul (hn : 3 ≤ n) {k : ℕ} {P : ℝ[X]} (hP : IsP n k P) {p : ℝ[X]} (hp : p.degree < k) :
    (W hn).L (P * p) = 0 := by
  rw [L_eq]
  simpa only [eval_mul, weight] using hP.orthogonal p hp

/-- A polynomial of degree at most `k` that is orthogonal to all polynomials of smaller degree is a
multiple of `P_k`. -/
lemma IsP.multiple (hn : 3 ≤ n) {k : ℕ} {P : ℝ[X]} (hP : IsP n k P) {q : ℝ[X]}
    (dq : q.degree < (k + 1 : ℕ)) (hq : ∀ p : ℝ[X], p.degree < k → (W hn).L (q * p) = 0) :
    q = C (q.eval 1) * P := by
  have nd : P.natDegree = k := natDegree_eq_of_degree_eq_some hP.degree
  have lead : P.coeff k ≠ 0 := by
    rw [← nd]; exact leadingCoeff_ne_zero.mpr fun h => by simpa [h] using hP.degree
  let c := q.coeff k / P.coeff k
  have low : (q - C c * P).degree < k := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, coeff_C_mul]
    rcases hj.eq_or_lt with rfl | lt
    · simp [c, div_mul_cancel₀ _ lead]
    · rw [(degree_lt_iff_coeff_zero _ _).mp dq j lt,
        coeff_eq_zero_of_natDegree_lt (nd.trans_lt lt), mul_zero, sub_zero]
  have zero : q - C c * P = 0 := by
    by_contra ne
    have := (W hn).square _ ne
    rw [sub_mul, map_sub, hq _ low, mul_assoc, ← smul_eq_C_mul, map_smul, hP.L_mul hn low] at this
    simp at this
  have e := sub_eq_zero.mp zero
  have : q.eval 1 = c := by rw [e, eval_mul, eval_C, hP.one, mul_one]
  rw [this]; exact e

/-- There is exactly one such polynomial for each `k`: by `ana.approx.orthogonal` there is a monic
one, and its zeros lie in `(-1, 1)`, so its value at `1` is not `0`. -/
theorem existsUnique_isP (hn : 3 ≤ n) (k : ℕ) : ∃! P, IsP n k P := by
  obtain ⟨p, hp, -⟩ := (W hn).existence k
  obtain ⟨s, -, h0, hs⟩ := (W hn).zeros hp
  have h1 : p.eval 1 ≠ 0 := fun h => absurd (hs 1 ((h0 1).mpr h)).2 (lt_irrefl _)
  have hP : IsP n k (C (p.eval 1)⁻¹ * p) := by
    refine ⟨?_, by simp [h1], fun q hq => ?_⟩
    · rw [degree_C_mul (inv_ne_zero h1), (W hn).deg hp]
    · have := hp.2.2 q hq
      have h2 : (W hn).L ((C (p.eval 1)⁻¹ * p) * q) = 0 := by
        rw [mul_assoc, ← smul_eq_C_mul, map_smul, this, smul_zero]
      rw [L_eq] at h2
      simpa only [eval_mul, weight] using h2
  refine ⟨_, hP, fun Q hQ => ?_⟩
  have := hP.multiple hn (q := Q) (by rw [hQ.degree]; exact_mod_cast k.lt_succ_self)
    fun q hq => hQ.L_mul hn hq
  rwa [hQ.one, C_1, one_mul] at this

end
end Arche.Lessons.Packing.Slices
