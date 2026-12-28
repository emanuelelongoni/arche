import Mathlib.Dynamics.Flow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! The step `x ↦ -x` of the line belongs to no flow: `top.orbits.false-every-step`. -/

namespace Arche.Lessons.Next.N14Orbits.FalseEveryStep

/-- No flow on the line has the step `x ↦ -x` at the time `1`. -/
lemma no_flow (φ : Flow ℝ ℝ) (h : ∀ x, φ 1 x = -x) : False := by
  -- the path of the point `1` leads from `1` to `-1`, so it passes through `0`
  have hc : Continuous fun t : ℝ => φ t 1 := φ.continuous continuous_id continuous_const
  have h0 : φ 0 1 = 1 := φ.map_zero_apply 1
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (φ 1 1) (φ 0 1) by rw [h, h0]; constructor <;> norm_num)
  have hs : φ s 1 = 0 := hs
  -- at the time `s` the point `-1` is at `0` too
  have hs' : φ s (-1) = 0 := by
    calc φ s (-1) = φ s (φ 1 1) := by rw [h]
      _ = φ 1 (φ s 1) := by rw [← φ.map_add, ← φ.map_add, add_comm]
      _ = 0 := by rw [hs, h, neg_zero]
  -- but `φ_s` is injective, because `φ_{-s}` is its inverse
  have hinj : Function.Injective (φ s) := by
    refine Function.LeftInverse.injective (g := φ (-s)) fun x => ?_
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have : (1 : ℝ) = -1 := hinj (hs.trans hs'.symm)
  norm_num at this

/-- Turning the plane about the origin, by half a full turn in the time `1`. -/
noncomputable def turning : Flow ℝ ℂ where
  toFun t z := Complex.exp (t * (Real.pi * Complex.I)) * z
  cont' := by
    change Continuous fun q : ℝ × ℂ => Complex.exp (q.1 * (Real.pi * Complex.I)) * q.2
    fun_prop
  map_add' s t z := by
    rw [← mul_assoc (Complex.exp _), ← Complex.exp_add, ← add_mul, Complex.ofReal_add]
  map_zero' z := by simp

/-- `top.orbits.false-every-step.witness`: the map `x ↦ -x` is a homeomorphism of the line and its
own inverse, and no flow has it as its step, so the claim is false. The straight ways from `x` to
`-x` all pass through `0` at the time `1/2`. In the plane `z ↦ -z` is the step of a flow. -/
theorem false_every_step :
    (¬ ∀ T : ℝ ≃ₜ ℝ, ∃ φ : Flow ℝ ℝ, ⇑T = φ 1) ∧
    (∃ T : ℝ ≃ₜ ℝ, (∀ x, T x = -x) ∧ (∀ x, T (T x) = x) ∧ ¬ ∃ φ : Flow ℝ ℝ, ⇑T = φ 1) ∧
    (∀ x : ℝ, (1 - 1 / 2) * x + 1 / 2 * -x = 0) ∧
    ∃ φ : Flow ℝ ℂ, (∀ t z, φ t z = Complex.exp (t * (Real.pi * Complex.I)) * z) ∧
      ∀ z, φ 1 z = -z := by
  have key : ¬ ∃ φ : Flow ℝ ℝ, ⇑(Homeomorph.neg ℝ) = φ 1 := by
    rintro ⟨φ, h⟩
    exact no_flow φ fun x => (congrFun h x).symm
  refine ⟨fun h => key (h _), ⟨Homeomorph.neg ℝ, fun x => rfl, fun x => neg_neg x, key⟩,
    fun x => by ring, turning, fun _ _ => rfl, fun z => ?_⟩
  change Complex.exp ((1 : ℝ) * (Real.pi * Complex.I)) * z = -z
  rw [Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I, neg_one_mul]

end Arche.Lessons.Next.N14Orbits.FalseEveryStep
