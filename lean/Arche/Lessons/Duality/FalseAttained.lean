import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic
import Arche.Lessons.Duality.SequenceSpaces
import Arche.Lessons.Duality.Reflexive

/-! The norm of a continuous linear function need not be a value on the unit ball. The space is
`c₀` and the function is `x ↦ ∑ 2^{-n} x_n`. Coordinates are counted from `0`, so the weights are
`2^{-(n+1)}`. -/

namespace Arche.Lessons.Duality.FalseAttained

open Filter Topology Shared
open scoped ENNReal

/-- The refuted claim: every continuous linear function on a real Banach space `X ≠ 0` takes its
norm as a value on the closed unit ball. -/
def Claim : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    (f : StrongDual ℝ X), ∃ x, ‖x‖ ≤ 1 ∧ f x = ‖f‖

theorem hasSum_weights : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
    (1 / 2)
  norm_num at this
  simpa [pow_succ] using this

theorem norm_weight (n : ℕ) :
    ‖(1 / 2 : ℝ) ^ (n + 1)‖ ^ (1 : ℝ≥0∞).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity)]

/-- The summable sequence of the weights. -/
noncomputable def weights : ell 1 :=
  ⟨fun n => (1 / 2 : ℝ) ^ (n + 1), memℓp_gen (by
    simp only [norm_weight]
    exact hasSum_weights.summable)⟩

theorem norm_weights : ‖weights‖ = 1 := by
  have h := lp.hasSum_norm (p := 1) (by simp) weights
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h.unique (hasSum_weights.congr_fun fun n =>
    Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity))

/-- The function `f x = ∑ 2^{-(n+1)} x_n` on `c₀` has norm `1`, and `f x < 1` on the unit ball. -/
theorem example_c0 : ∃ f : StrongDual ℝ c0,
    (∀ x : c0, HasSum (fun n => (1 / 2 : ℝ) ^ (n + 1) * (x : ell ∞) n) (f x)) ∧ ‖f‖ = 1 ∧
      ∀ x : c0, ‖x‖ ≤ 1 → f x < 1 := by
  obtain ⟨Φ, hΦ, nΦ⟩ := SequenceSpaces.sequence_spaces.2.1
  have value (x : c0) : HasSum (fun n => (1 / 2 : ℝ) ^ (n + 1) * (x : ell ∞) n) (Φ weights x) :=
    (hΦ weights x).congr_fun fun n => mul_comm _ _
  refine ⟨Φ weights, value, by rw [nΦ, norm_weights], fun x hx => ?_⟩
  -- `1 - f x` is a sum of numbers `≥ 0`
  have sum : HasSum (fun n => (1 / 2 : ℝ) ^ (n + 1) * (1 - (x : ell ∞) n)) (1 - Φ weights x) :=
    (hasSum_weights.sub (value x)).congr_fun fun n => by ring
  have le (n : ℕ) : (x : ell ∞) n ≤ 1 :=
    (le_abs_self _).trans ((lp.norm_apply_le_norm ENNReal.top_ne_zero (x : ell ∞) n).trans hx)
  have nonneg (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 - (x : ell ∞) n) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (le n))
  refine lt_of_le_of_ne (sub_nonneg.1 (sum.nonneg nonneg)) fun h => ?_
  -- it is `0` only if all `x_n = 1`, which is not a sequence in `c₀`
  rw [h, sub_self, hasSum_zero_iff_of_nonneg nonneg] at sum
  obtain ⟨n, hn⟩ := exists_ne_one x
  have := congrFun sum n
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (by positivity)
  · exact hn (by linarith)

/-- What is true: in a reflexive space the ball is weakly compact and `f` is weakly continuous, so
the norm is a value on the ball. -/
theorem reflexive_case {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Function.Surjective (Reflexive.J X)) (f : StrongDual ℝ X) :
    ∃ x, ‖x‖ ≤ 1 ∧ f x = ‖f‖ := by
  have cont : Continuous fun z : WeakSpace ℝ X => WeakSpace.pairing ℝ X z f :=
    LinearMap.IsWeak.continuous_eval _ f
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := (Reflexive.reflexive_iff.1 h).exists_isMaxOn
    ⟨_, 0, by simp, rfl⟩ cont.continuousOn
  have hx : ‖x‖ ≤ 1 := by simpa using hx
  refine ⟨x, hx, le_antisymm ?_ (Reflexive.norm_le_of_ball f fun y hy => ?_)⟩
  · exact (le_abs_self _).trans ((f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg f) hx))
  · exact hmax ⟨y, by simpa using hy, rfl⟩

instance : Nontrivial c0 := by
  refine ⟨⟨unitSeq0 0, 0, fun h => ?_⟩⟩
  have : unitSeq ∞ 0 0 = 0 := congrArg (fun x : c0 => (x : ell ∞) 0) h
  simp [unit_apply] at this

/-- `ana.duality.false-attained.witness`. The claim is false for `c₀` and `∑ 2^{-(n+1)} x_n`. -/
theorem counterexample : ¬ Claim := by
  intro claim
  obtain ⟨f, -, hf, lt⟩ := example_c0
  obtain ⟨x, hx, e⟩ := claim c0 f
  rw [hf] at e
  exact (lt x hx).ne e

end Arche.Lessons.Duality.FalseAttained
