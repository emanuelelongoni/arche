import Arche.Lessons.First.W5Near.Maps
import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false

/-!
# Continuous linear maps are the bounded ones

The definition of `ana.operators.bounded`, for linear maps between spaces with given norms, and
`ana.operators.continuous.proof`.

The norms are functions `N : V → ℝ` and `N' : W → ℝ`, so that one space can carry two of them. For
normed spaces in the sense of Mathlib take `fun x => ‖x‖`. No theorem of Mathlib on the continuity of
linear maps is used. That `opNorm` agrees with Mathlib's norm of a continuous linear map is shown in
`opNorm_eq_norm`, and is not used for the theorem.
-/

namespace Arche.Lessons.First.W5Operators.Continuous

open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Near.Maps (IsLipschitz sequences)

section Definitions
variable {𝕜 V W : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- The number `C ≥ 0` serves: `‖T x‖ ≤ C ‖x‖` for all `x`. -/
def Serves (N : V → ℝ) (N' : W → ℝ) (T : V →ₗ[𝕜] W) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x, N' (T x) ≤ C * N x

/-- `T` is bounded: some number serves. -/
def Bounded (N : V → ℝ) (N' : W → ℝ) (T : V →ₗ[𝕜] W) : Prop := ∃ C, Serves N N' T C

/-- The norm of `T`: the supremum of `‖T x‖` for `‖x‖ ≤ 1`. -/
noncomputable def opNorm (N : V → ℝ) (N' : W → ℝ) (T : V →ₗ[𝕜] W) : ℝ :=
  sSup {r | ∃ x, N x ≤ 1 ∧ r = N' (T x)}

variable {N : V → ℝ} {N' : W → ℝ} {T : V →ₗ[𝕜] W}

/-- The norm is at most every number that serves. -/
theorem opNorm_le (hN : IsNorm 𝕜 N) {C : ℝ} (h : Serves N N' T C) : opNorm N N' T ≤ C := by
  refine csSup_le ⟨_, 0, by rw [hN.zero]; exact zero_le_one, rfl⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  exact (h.2 x).trans (mul_le_of_le_one_right h.1 hx)

/-- For bounded `T` the values on the unit ball are at most the norm. -/
theorem le_opNorm_of_ball (h : Bounded N N' T) {x : V} (hx : N x ≤ 1) :
    N' (T x) ≤ opNorm N N' T := by
  obtain ⟨C, h0, hC⟩ := h
  refine le_csSup ⟨C, ?_⟩ ⟨x, hx, rfl⟩
  rintro r ⟨y, hy, rfl⟩
  exact (hC y).trans (mul_le_of_le_one_right h0 hy)

/-- The norm serves: divide `x ≠ 0` by its length. -/
theorem opNorm_serves (hN : IsNorm 𝕜 N) (hN' : IsNorm 𝕜 N') (h : Bounded N N' T) :
    Serves N N' T (opNorm N N' T) := by
  refine ⟨(hN'.nonneg _).trans (le_opNorm_of_ball h (x := 0) (by simp [hN.zero])), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hN.zero, hN'.zero]
  · have pos := hN.pos hx
    have e : ‖(((N x)⁻¹ : ℝ) : 𝕜)‖ = (N x)⁻¹ := RCLike.norm_of_nonneg (inv_nonneg.2 pos.le)
    have a := le_opNorm_of_ball h (x := (((N x)⁻¹ : ℝ) : 𝕜) • x)
      (by rw [hN.smul, e, inv_mul_cancel₀ pos.ne'])
    rwa [map_smul, hN'.smul, e, inv_mul_le_iff₀ pos, mul_comm] at a

/-- The norm of a bounded map is the least number that serves (`ana.operators.bounded`). -/
theorem opNorm_isLeast (hN : IsNorm 𝕜 N) (hN' : IsNorm 𝕜 N') (h : Bounded N N' T) :
    IsLeast {C | Serves N N' T C} (opNorm N N' T) :=
  ⟨opNorm_serves hN hN' h, fun _ hC => opNorm_le hN hC⟩

/-- A number that serves, and is reached at some `x` of length at most `1`, is the norm. -/
theorem opNorm_eq (hN : IsNorm 𝕜 N) {C : ℝ} (h : Serves N N' T C) {x : V} (hx : N x ≤ 1)
    (e : N' (T x) = C) : opNorm N N' T = C :=
  le_antisymm (opNorm_le hN h) (e ▸ le_opNorm_of_ball ⟨C, h⟩ hx)

end Definitions

section Normed
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

variable (𝕜 V) in
/-- The norm of a normed space is a norm. -/
theorem isNorm_norm : IsNorm 𝕜 (fun x : V => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero.1, norm_smul, norm_add_le⟩

/-- `T` is bounded for the norms of `V` and `W`. -/
abbrev IsBounded (T : V →ₗ[𝕜] W) : Prop := Bounded (fun x => ‖x‖) (fun y => ‖y‖) T

/-- The norm of `T` for the norms of `V` and `W`. -/
noncomputable abbrev norm (T : V →ₗ[𝕜] W) : ℝ := opNorm (fun x => ‖x‖) (fun y => ‖y‖) T

/-- For continuous linear maps this is the norm of Mathlib. -/
theorem opNorm_eq_norm (T : V →L[𝕜] W) : norm (T : V →ₗ[𝕜] W) = ‖T‖ := by
  have h : Serves (fun x => ‖x‖) (fun y => ‖y‖) (T : V →ₗ[𝕜] W) ‖T‖ :=
    ⟨norm_nonneg T, T.le_opNorm⟩
  have h' := opNorm_serves (isNorm_norm 𝕜 V) (isNorm_norm 𝕜 W) ⟨_, h⟩
  exact le_antisymm (opNorm_le (isNorm_norm 𝕜 V) h) (T.opNorm_le_bound h'.1 h'.2)

/-- Step 1. If `T` is continuous at `0`, it is bounded: take the `δ` for `ε = 1` and scale `x ≠ 0`
to the length `δ/2`. -/
theorem bounded_of_continuousAt {T : V →ₗ[𝕜] W} (h : ContinuousAt T 0) : IsBounded T := by
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 h 1 one_pos
  simp only [dist_zero_right, map_zero] at H
  refine ⟨2 / δ, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖((δ / (2 * ‖x‖) : ℝ) : 𝕜)‖ = δ / (2 * ‖x‖) := RCLike.norm_of_nonneg (by positivity)
  have length : ‖((δ / (2 * ‖x‖) : ℝ) : 𝕜) • x‖ = δ / 2 := by
    rw [norm_smul, e]; field_simp
  have small := H (by rw [length]; linarith)
  rw [map_smul, norm_smul, e, div_mul_eq_mul_div, div_lt_one (by positivity)] at small
  change ‖T x‖ ≤ 2 / δ * ‖x‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- Step 2, first half. If `T` is bounded, it is a Lipschitz map with the constant `‖T‖`. -/
theorem lipschitz_of_bounded {T : V →ₗ[𝕜] W} (h : IsBounded T) :
    0 ≤ norm T ∧ ∀ x x', dist (T x) (T x') ≤ norm T * dist x x' := by
  have s := opNorm_serves (isNorm_norm 𝕜 V) (isNorm_norm 𝕜 W) h
  refine ⟨s.1, fun x x' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact s.2 (x - x')

/-- Step 2, second half. No smaller constant serves: take `x' = 0`. -/
theorem norm_le_lipschitz {T : V →ₗ[𝕜] W} {L : ℝ} (h0 : 0 ≤ L)
    (h : ∀ x x', dist (T x) (T x') ≤ L * dist x x') : norm T ≤ L :=
  opNorm_le (isNorm_norm 𝕜 V) ⟨h0, fun x => by simpa using h x 0⟩

/-- Certifies `ana.operators.continuous.proof`: continuous, continuous at `0`, bounded and Lipschitz
are equivalent, and then `‖T‖` is the least Lipschitz constant. -/
theorem continuous_iff_bounded (T : V →ₗ[𝕜] W) :
    [Continuous T, ContinuousAt T 0, IsBounded T, IsLipschitz T].TFAE ∧
      (IsBounded T → IsLeast {L : ℝ | 0 ≤ L ∧ ∀ x x', dist (T x) (T x') ≤ L * dist x x'}
        (norm T)) := by
  refine ⟨?_, fun h => ⟨lipschitz_of_bounded h, fun L hL => norm_le_lipschitz hL.1 hL.2⟩⟩
  -- Step 3. A Lipschitz map is continuous by `ana.near.sequences`, (d).
  tfae_have 4 → 1 := fun h =>
    have s := (sequences T).2.2.2
    continuous_iff_continuousAt.2 (s.2 (s.1 h))
  tfae_have 1 → 2 := fun h => h.continuousAt
  tfae_have 2 → 3 := bounded_of_continuousAt
  tfae_have 3 → 4 := fun h => ⟨norm T, lipschitz_of_bounded h⟩
  tfae_finish

end Normed

/-! ### A space with a given norm function as a normed space -/

section Given
variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {N : V → ℝ}

/-- The normed group with the norm `N`. -/
noncomputable abbrev normedGroup (h : IsNorm 𝕜 N) : NormedAddCommGroup V :=
  letI : Norm V := ⟨N⟩
  NormedAddCommGroup.ofCore (𝕜 := 𝕜)
    { norm_nonneg := h.nonneg
      norm_smul := h.smul
      norm_triangle := h.add_le
      norm_eq_zero_iff := fun v => ⟨h.eq_zero v, fun e => e ▸ h.zero⟩ }

/-- The normed space with the norm `N`. -/
noncomputable abbrev normedSpace (h : IsNorm 𝕜 N) :
    letI := normedGroup h
    NormedSpace 𝕜 V :=
  letI := normedGroup h
  { norm_smul_le := fun t v => (h.smul t v).le }

/-- The functional `f` is continuous for the distance `N (x - y)`. -/
def ContinuousFor (h : IsNorm 𝕜 N) (f : V →ₗ[𝕜] 𝕜) : Prop :=
  letI := normedGroup h
  Continuous f

/-- In terms of `ε` and `δ`. -/
theorem continuousFor_iff (h : IsNorm 𝕜 N) (f : V →ₗ[𝕜] 𝕜) : ContinuousFor h f ↔
    ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ x', N (x' - x) < δ → ‖f x' - f x‖ < ε := by
  let := normedGroup h
  refine Metric.continuous_iff.trans ?_
  simp only [dist_eq_norm]
  rfl

/-- A functional is continuous for the norm `N` if and only if it is bounded for `N`. -/
theorem continuousFor_iff_bounded (h : IsNorm 𝕜 N) (f : V →ₗ[𝕜] 𝕜) :
    ContinuousFor h f ↔ Bounded N (fun y => ‖y‖) f := by
  let := normedGroup h
  let := normedSpace h
  exact (continuous_iff_bounded f).1.out 1 3

end Given

end Arche.Lessons.First.W5Operators.Continuous
