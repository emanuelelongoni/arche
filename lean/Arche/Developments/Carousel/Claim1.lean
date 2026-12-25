import Arche.Lessons.First.W5Operators.FalseExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.operators.exponential.carousel`, stated in the opening and
in the section "Steps at right angles".

`exp A` is the sum of the series `∑ Aᵏ/k!`, as in the certificate of `ana.operators.exponential`. The
turn of the plane by the angle `t` is the map that takes the point with the polar coordinates `r, α`
to the point with the polar coordinates `r, α + t`.
-/

namespace Arche.Developments.Carousel.Claim1

open Finset Real
open scoped Nat InnerProductSpace
open Arche.Lessons.First.W5Operators.Exponential (exp term hasSum_exp solves unique term_smul)

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The quarter turn to the left. -/
noncomputable def J : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem J_apply (v : Plane) : J v = !₂[-v 1, v 0] := rfl

theorem J_sq : J ^ 2 = -1 := by
  ext v i
  rw [pow_two]
  fin_cases i <;> simp [J_apply]

section Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : V →L[ℝ] V}

/-- Two quarter turns more turn the sign. -/
theorem pow_even (h : R ^ 2 = -1) (k : ℕ) : R ^ (2 * k) = (-1 : ℝ) ^ k • (1 : V →L[ℝ] V) := by
  rw [pow_mul, h]
  rcases k.even_or_odd with h | h <;> simp [h.neg_one_pow]

theorem pow_odd (h : R ^ 2 = -1) (k : ℕ) : R ^ (2 * k + 1) = (-1 : ℝ) ^ k • R := by
  rw [pow_succ, pow_even h, smul_mul_assoc, one_mul]

/-- For a map `R` with `R² = -1` the pieces in the direction of `x` give the cosine, those in the
direction of `Rx` the sine. -/
theorem hasSum_turn (h : R ^ 2 = -1) (t : ℝ) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • (t • R) ^ k) (cos t • 1 + sin t • R) := by
  refine HasSum.even_add_odd ?_ ?_
  · convert (Real.hasSum_cos t).smul_const (1 : V →L[ℝ] V) using 2 with k
    rw [smul_pow, pow_even h, smul_smul, smul_smul]
    congr 1
    ring
  · convert (Real.hasSum_sin t).smul_const R using 2 with k
    rw [smul_pow, pow_odd h, smul_smul, smul_smul]
    congr 1
    ring

/-- The series of `e^(tR)`, applied to a vector. -/
theorem hasSum_apply [CompleteSpace V] (t : ℝ) (x : V) :
    HasSum (fun k : ℕ => (t ^ k / k !) • (R ^ k) x) (exp (t • R) x) := by
  refine ((ContinuousLinearMap.apply ℝ V x).hasSum (hasSum_exp (t • R))).congr_fun fun k => ?_
  simp [term, smul_pow, smul_smul, div_eq_inv_mul]

end Series

theorem hasSum_J (t : ℝ) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • (t • J) ^ k) (cos t • 1 + sin t • J) :=
  hasSum_turn J_sq t

theorem exp_J (t : ℝ) : exp (t • J) = cos t • 1 + sin t • J :=
  (hasSum_exp (t • J)).unique (hasSum_J t)

theorem exp_J_apply (t : ℝ) (x : Plane) : exp (t • J) x = cos t • x + sin t • J x := by
  rw [exp_J]; rfl

theorem inner_J (v : Plane) : ⟪v, J v⟫_ℝ = 0 := by
  simp [J_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_J (v : Plane) : ‖J v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [J_apply, Fin.sum_univ_two, add_comm]

theorem norm_J_pow (k : ℕ) (v : Plane) : ‖(J ^ k) v‖ = ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, norm_J, ih]

/-- The `k`-th piece of the way, `t^k/k! J^k x`. -/
noncomputable def piece (t : ℝ) (x : Plane) (k : ℕ) : Plane := (t ^ k / k !) • (J ^ k) x

/-- Nobody but the centre is back before the full round. -/
theorem not_back {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) {x : Plane} (hx : x ≠ 0) :
    exp (t • J) x ≠ x := by
  intro h
  rw [exp_J_apply] at h
  have h2 := congrArg (fun y => ⟪x, y⟫_ℝ) h
  simp only [inner_add_right, inner_smul_right, inner_J, mul_zero, add_zero] at h2
  have h3 : ⟪x, x⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hx
  have h4 : cos t = 1 := mul_right_cancel₀ h3 (by rw [h2, one_mul])
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h4
  linarith

/-- The claim `m1`. -/
theorem certificate :
    -- the quarter turn, and its square
    (∀ x y : ℝ, J !₂[x, y] = !₂[-y, x]) ∧ J ^ 2 = -1 ∧
    -- the velocity `Jx` is at a right angle to `x` and has the same length
    (∀ x : Plane, ⟪x, J x⟫_ℝ = 0 ∧ ‖J x‖ = ‖x‖) ∧
    -- the series, and its sum
    (∀ t : ℝ, HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • (t • J) ^ k) (cos t • 1 + sin t • J) ∧
      exp (t • J) = cos t • 1 + sin t • J) ∧
    -- it is the turn by the angle `t`
    (∀ t r α : ℝ, exp (t • J) (!₂[r * cos α, r * sin α]) = !₂[r * cos (α + t), r * sin (α + t)]) ∧
    -- `x(t) = e^(tJ) x₀` has `x' = Jx` and `x(0) = x₀`, and it is the only such function
    (∀ (x₀ : Plane) (x : ℝ → Plane),
      ((∀ t, HasDerivAt x (J (x t)) t) ∧ x 0 = x₀) ↔ x = fun t => exp (t • J) x₀) ∧
    -- a full round, no earlier return of anybody outside the centre, half a round
    exp ((2 * π) • J) = 1 ∧
    (∀ t : ℝ, 0 < t → t < 2 * π → exp (t • J) ≠ 1 ∧ ∀ x : Plane, x ≠ 0 → exp (t • J) x ≠ x) ∧
    exp (π • J) = -1 ∧
    -- the pieces of the way: they add up to `e^(tJ) x`, each next one is a multiple `≥ 0` of the
    -- one before, turned by `J`, at a right angle to it, and the lengths are `t^k/k!`
    (∀ t : ℝ, 0 ≤ t → ∀ x : Plane, HasSum (piece t x) (exp (t • J) x) ∧ ∀ k : ℕ,
      piece t x (k + 1) = (t / (k + 1)) • J (piece t x k) ∧
      ⟪piece t x k, piece t x (k + 1)⟫_ℝ = 0 ∧ (‖x‖ = 1 → ‖piece t x k‖ = t ^ k / k !)) := by
  refine ⟨fun x y => by ext i; fin_cases i <;> simp [J_apply], J_sq,
    fun x => ⟨inner_J x, norm_J x⟩, fun t => ⟨hasSum_J t, exp_J t⟩, fun t r α => ?_,
    fun x₀ x => ?_, by rw [exp_J]; simp, fun t h0 h1 => ⟨fun h => ?_, fun x => not_back h0 h1⟩,
    by rw [exp_J]; simp, fun t ht x => ⟨hasSum_apply t x, fun k => ?_⟩⟩
  · rw [exp_J_apply]
    ext i
    fin_cases i
    · simp [J_apply, cos_add]; ring
    · simp [J_apply, sin_add]; ring
  · exact (Arche.Lessons.First.W5Operators.Exponential.exponential J).2.2.2 x₀ x
  · have hx : (!₂[1, 0] : Plane) ≠ 0 := fun h => by
      simpa using congrArg (fun y : Plane => y 0) h
    exact not_back h0 h1 hx (by rw [h]; rfl)
  · have step : piece t x (k + 1) = (t / (k + 1)) • J (piece t x k) := by
      rw [piece, piece, map_smul, smul_smul, pow_succ' J, mul_apply_eq_comp,
        Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
      ring
    refine ⟨step, by rw [step, inner_smul_right, inner_J, mul_zero], fun hx => ?_⟩
    rw [piece, norm_smul, norm_J_pow, hx, mul_one, Real.norm_of_nonneg (by positivity)]

end Arche.Developments.Carousel.Claim1
