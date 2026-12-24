import Arche.Lessons.Control.RegulatorSquare
import Arche.Lessons.Control.Continuation
/-! # The linear-quadratic regulator on a finite time (`ana.control.regulator.proof`)

Steps 1 and 2 are in `RegulatorSquare`; step 3 is here, with `Continuation`. -/
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Regulator
open Shared RegulatorSquare Continuation
variable {n m : ℕ} {T : ℝ}
variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {Q M : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- `S` solves the differential equation on `[0,∞)` and starts at `M`. -/
def IsS (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q M : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S 0 = M ∧ ∀ t, 0 ≤ t → HasDerivWithinAt S
    (Aᵀ * S t + S t * A + Q - S t * B * R⁻¹ * Bᵀ * S t) (Ici 0) t

lemma phi_smooth : ContDiff ℝ 1 (Phi A B Q R) := by
  have : Phi A B Q R = fun S => Aᵀ * S + S * A + Q - S * (B * R⁻¹ * Bᵀ) * S := by
    funext S; simp only [Phi, Matrix.mul_assoc]
  rw [this]
  fun_prop

/-- The quadratic form determines a symmetric matrix. -/
lemma polar {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (i j : Fin n) :
    S i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ S *ᵥ (Pi.single i 1 + Pi.single j 1) -
      Pi.single i 1 ⬝ᵥ S *ᵥ Pi.single i 1 - Pi.single j 1 ⬝ᵥ S *ᵥ Pi.single j 1) / 2 := by
  have e : ∀ a b : Fin n, (Pi.single a 1 : V n) ⬝ᵥ S *ᵥ Pi.single b 1 = S a b := fun a b => by
    simp
  have s : S j i = S i j := congrFun (congrFun hS i) j
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e, e, e, e, s]
  ring

section
variable (hQ : Qᵀ = Q) (hM : Mᵀ = M) (hR : Rᵀ = R) (posQ : ∀ x : V n, 0 ≤ x ⬝ᵥ Q *ᵥ x)
  (posM : ∀ x : V n, 0 ≤ x ⬝ᵥ M *ᵥ x) (posR : ∀ v : V m, v ≠ 0 → 0 < v ⬝ᵥ R *ᵥ v)

include hQ hR in
lemma phi_transpose (S : Matrix (Fin n) (Fin n) ℝ) : (Phi A B Q R S)ᵀ = Phi A B Q R Sᵀ := by
  have hRi : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR]
  simp only [Phi, transpose_sub, transpose_add, transpose_mul, transpose_transpose, hQ, hRi,
    Matrix.mul_assoc]
  rw [add_comm (Sᵀ * A)]

include hQ hM hR in
/-- The transposed function solves the same equation, so `S` is symmetric. -/
lemma symmetric {S : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : Sol (Phi A B Q R) M T S) :
    ∀ t ∈ Icc 0 T, (S t)ᵀ = S t := by
  have h' : Sol (Phi A B Q R) M T (fun t => (S t)ᵀ) := by
    refine ⟨(congrArg transpose h.1).trans hM, fun t ht => ?_⟩
    rw [← phi_transpose hQ hR]
    exact (LinearMap.toContinuousLinearMap
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap).hasFDerivAt.comp_hasDerivWithinAt
        t (h.2 t ht)
  exact fun t ht => (unique phi_smooth h' h) ht

/-- The cost of the control `0`. -/
def free (A : Matrix (Fin n) (Fin n) ℝ) (Q M : Matrix (Fin n) (Fin n) ℝ) (x₀ : V n) (t : ℝ) : ℝ :=
  cost A (0 : Matrix (Fin n) (Fin 1) ℝ) Q M 0 t x₀ (fun _ => 0)

lemma zero_control : IsControl T (fun _ : ℝ => (0 : V m)) :=
  IsControl.of_continuousOn continuousOn_const

lemma cost_zero (x₀ : V n) (t : ℝ) : cost A B Q M R t x₀ (fun _ => 0) = free A Q M x₀ t := by
  have : ∀ s, state A B (fun _ => (0 : V m)) x₀ s =
      state A (0 : Matrix (Fin n) (Fin 1) ℝ) (fun _ => 0) x₀ s := fun s => by simp [state]
  simp [free, cost, this]

include posQ posM posR in
lemma cost_nonneg (hT : 0 ≤ T) (x₀ : V n) (u : ℝ → V m) : 0 ≤ cost A B Q M R T x₀ u :=
  add_nonneg (intervalIntegral.integral_nonneg hT fun _ _ =>
    add_nonneg (posQ _) (R_nonneg posR _)) (posM _)

include hQ hM hR posR posQ posM in
/-- For a solution `S` on `[0,T]` the number `x₀ᵀS(T)x₀` lies between `0` and the cost of `0`. -/
lemma between (hT : 0 ≤ T) {S : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : Sol (Phi A B Q R) M T S)
    (x₀ : V n) : 0 ≤ x₀ ⬝ᵥ S T *ᵥ x₀ ∧ x₀ ⬝ᵥ S T *ᵥ x₀ ≤ free A Q M x₀ T := by
  obtain ⟨x, -, -, -, -, val, least⟩ := best hT h.2 h.1 (symmetric hQ hM hR h) hR posR x₀
  refine ⟨val ▸ cost_nonneg posQ posM posR hT x₀ _, ?_⟩
  rw [← cost_zero (B := B) (R := R)]
  exact (least _ zero_control).1

/-- The cost of the control `0` is bounded for bounded times. -/
lemma free_bounded (hT : 0 ≤ T) (x₀ : V n) : ∃ c, ∀ t ∈ Icc 0 T, |free A Q M x₀ t| ≤ c := by
  have cx := (statePrim A (0 : Matrix (Fin n) (Fin 1) ℝ) x₀ hT zero_control).continuousOn
  have i := (quad_int hT Q cx).add ((zero_control (m := 1)).dot hT
    (zero_control.mulVec (0 : Matrix (Fin 1) (Fin 1) ℝ)))
  have c1 := Prim.continuousOn (T := T) (f := fun t => ∫ s in (0:ℝ)..t, _) ⟨hT, i, fun t _ => by
    rw [intervalIntegral.integral_same, zero_add]⟩
  have c2 : ContinuousOn (fun t => state A (0 : Matrix (Fin n) (Fin 1) ℝ) (fun _ => 0) x₀ t ⬝ᵥ
      M *ᵥ state A (0 : Matrix (Fin n) (Fin 1) ℝ) (fun _ => 0) x₀ t) (Icc 0 T) := by
    have cM := cont_mulVec (continuousOn_const (c := M)) cx
    rw [continuousOn_iff_continuous_domRestrict] at *
    exact Continuous.dotProduct cx cM
  exact isCompact_Icc.exists_bound_of_continuousOn (c1.add c2)

include hQ hM hR posR posQ posM in
/-- The entries of all solutions on parts of `[0,T]` have one bound. -/
lemma bounded (hT : 0 ≤ T) : ∃ r, ∀ t ∈ Icc 0 T, ∀ S, Sol (Phi A B Q R) M t S → ‖S t‖ ≤ r := by
  choose c hc using fun x₀ : V n => free_bounded (A := A) (Q := Q) (M := M) hT x₀
  let e : Fin n → V n := fun i => Pi.single i 1
  refine ⟨∑ i, ∑ j, (c (e i + e j) + c (e i) + c (e j)) * ‖Matrix.single i j (1:ℝ)‖,
    fun t ht S hS => ?_⟩
  have q : ∀ x₀, 0 ≤ x₀ ⬝ᵥ S t *ᵥ x₀ ∧ x₀ ⬝ᵥ S t *ᵥ x₀ ≤ c x₀ := fun x₀ =>
    have b := between hQ hM hR posQ posM posR ht.1 hS x₀
    ⟨b.1, b.2.trans ((le_abs_self _).trans (hc x₀ t ht))⟩
  have ent : ∀ i j, |S t i j| ≤ c (e i + e j) + c (e i) + c (e j) := fun i j => by
    rw [polar (symmetric hQ hM hR hS t (right_mem_Icc.mpr ht.1)) i j, abs_le]
    have h1 := q (e i + e j)
    have h2 := q (e i)
    have h3 := q (e j)
    simp only [e] at h1 h2 h3 ⊢
    constructor <;> linarith
  conv_lhs => rw [Matrix.matrix_eq_sum_single (S t)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [show Matrix.single i j (S t i j) = S t i j • Matrix.single i j (1:ℝ) by simp, norm_smul]
  exact mul_le_mul_of_nonneg_right (ent i j) (norm_nonneg _)

include hQ hM hR posR posQ posM in
/-- `ana.control.regulator.proof`. Part (a): existence, uniqueness, symmetry and positivity of `S`.
Part (b), for this `S`: the formula for the cost, the least value, and the only control that attains
it, with the solution `x` of the equation with the feedback. -/
theorem regulator :
    ∃ S : ℝ → Matrix (Fin n) (Fin n) ℝ, IsS A B Q M R S ∧
      (∀ S', IsS A B Q M R S' → EqOn S' S (Ici 0)) ∧
      (∀ t, 0 ≤ t → (S t)ᵀ = S t ∧ ∀ x : V n, 0 ≤ x ⬝ᵥ S t *ᵥ x) ∧
      ∀ T, 0 < T → ∀ x₀ : V n,
        let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => R⁻¹ * Bᵀ * S (T - t)
        (∀ u, IsControl T u → cost A B Q M R T x₀ u = x₀ ⬝ᵥ S T *ᵥ x₀ +
          ∫ t in (0:ℝ)..T, (u t + K t *ᵥ state A B u x₀ t) ⬝ᵥ
            R *ᵥ (u t + K t *ᵥ state A B u x₀ t)) ∧
        ∃ x : ℝ → V n, x 0 = x₀ ∧
          (∀ t ∈ Icc 0 T, HasDerivWithinAt x ((A - B * K t) *ᵥ x t) (Icc 0 T) t) ∧
          IsControl T (fun t => -(K t *ᵥ x t)) ∧
          EqOn (state A B (fun t => -(K t *ᵥ x t)) x₀) x (Icc 0 T) ∧
          cost A B Q M R T x₀ (fun t => -(K t *ᵥ x t)) = x₀ ⬝ᵥ S T *ᵥ x₀ ∧
          ∀ u, IsControl T u → x₀ ⬝ᵥ S T *ᵥ x₀ ≤ cost A B Q M R T x₀ u ∧
            (cost A B Q M R T x₀ u = x₀ ⬝ᵥ S T *ᵥ x₀ ↔ ∀ᵐ t, t ∈ Icc 0 T → u t = -(K t *ᵥ x t)) := by
  obtain ⟨S, S0, dS⟩ := global (F := Phi A B Q R) (p := M) phi_smooth
    fun T hT => bounded hQ hM hR posQ posM posR hT
  have sol := restrict S0 dS
  refine ⟨S, ⟨S0, dS⟩, fun S' h' t ht => ?_, fun t ht => ?_, fun T hT x₀ => ⟨fun u hu => ?_, ?_⟩⟩
  · exact unique phi_smooth (restrict (F := Phi A B Q R) h'.1 h'.2 t) (sol t) ⟨ht, le_rfl⟩
  · exact ⟨symmetric hQ hM hR (sol t) t ⟨ht, le_rfl⟩,
      fun x => (between hQ hM hR posQ posM posR ht (sol t) x).1⟩
  · exact square hT.le (sol T).2 S0 (symmetric hQ hM hR (sol T)) hR (R_unit posR) x₀ hu
  · exact best hT.le (sol T).2 S0 (symmetric hQ hM hR (sol T)) hR posR x₀
end
end Arche.Lessons.Control.Regulator
