import Arche.Lessons.First.W5Operators.Volterra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.operators.bounded.hairs-breadth`, stated in the problem
"Integrate again and again". The space `V` of the continuous functions on `[0,1]`, with the largest
height as length, and the map `T` are those of the certificate `Volterra`; `ext f` is `f`, continued
to the line by its values at the ends, and `1` is the constant function.
-/

open Set Filter Topology MeasureTheory
open scoped Nat
open Arche.Lessons.First.W5Operators.Volterra

/-- If `|f| ≤ g` everywhere, then `|T f| ≤ T g`. -/
theorem abs_T_le {f g : V} (h : ∀ x, |f x| ≤ g x) (x : Icc (0 : ℝ) 1) : |T f x| ≤ T g x := by
  rw [T_apply, T_apply]
  have h' : ∀ s, ‖ext f s‖ ≤ ext g s := fun s => h _
  exact intervalIntegral.norm_integral_le_of_norm_le x.2.1
    (Eventually.of_forall fun s _ => h' s) (integrable_ext g _ _)

/-- `|(Tⁿ f)(x)| ≤ ‖f‖ xⁿ/n!`, by `n` steps from `|f(x)| ≤ ‖f‖`. -/
theorem abs_pow_le (f : V) (n : ℕ) (x : Icc (0 : ℝ) 1) :
    |(T ^ n) f x| ≤ ‖f‖ * ((x : ℝ) ^ n / n !) := by
  have step : ∀ n : ℕ, ∀ x, |(T ^ n) f x| ≤ (T ^ n) (‖f‖ • 1) x := by
    intro n
    induction n with
    | zero =>
      intro x
      change |f x| ≤ ‖f‖ * 1
      rw [mul_one]
      exact f.norm_coe_le_norm x
    | succ n ih =>
      intro x
      rw [pow_succ']
      exact abs_T_le ih x
  have := step n x
  rw [map_smul] at this
  change _ ≤ ‖f‖ * (T ^ n) 1 x at this
  rwa [pow_one_apply] at this

/-- `eˣ` on `[0,1]`. -/
noncomputable def expo : V := ⟨fun x => Real.exp x, by fun_prop⟩

/-- `eˣ = 1 + ∫₀ˣ eᵗ dt`. -/
theorem expo_eq : expo = 1 + T expo := by
  ext x
  have h : ∫ s in (0 : ℝ)..x, ext expo s = ∫ s in (0 : ℝ)..x, Real.exp s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le x.2.1] at hs
    exact ext_of_mem expo ⟨hs.1, hs.2.trans x.2.2⟩
  change Real.exp x = 1 + T expo x
  rw [T_apply, h, integral_exp, Real.exp_zero]
  ring

/-- The claim `m8`. -/
theorem certificate :
    -- the length and the map
    ((∀ (f : V) (C : ℝ), 0 ≤ C → (‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C)) ∧
      ∀ (f : V) (x : Icc (0 : ℝ) 1), T f x = ∫ s in (0 : ℝ)..x, ext f s) ∧
    -- the norm of `T` is 1
    ‖T‖ = 1 ∧
    -- `Tⁿ 1` is `xⁿ/n!`
    (∀ (n : ℕ) (x : Icc (0 : ℝ) 1), (T ^ n) 1 x = (x : ℝ) ^ n / n !) ∧
    -- the bound for every `f`
    (∀ (f : V) (n : ℕ) (x : Icc (0 : ℝ) 1), |(T ^ n) f x| ≤ ‖f‖ * ((x : ℝ) ^ n / n !)) ∧
    -- the norm of `Tⁿ`
    (∀ n : ℕ, ‖T ^ n‖ = 1 / (n ! : ℝ)) ∧
    -- the sum of the `Tⁿ 1` is `eˣ`, at every place and uniformly
    ((∀ x : Icc (0 : ℝ) 1, HasSum (fun n : ℕ => (T ^ n) 1 x) (Real.exp x)) ∧
      HasSum (fun n : ℕ => (T ^ n) (1 : V)) expo) ∧
    -- and `f = eˣ` satisfies `f = 1 + T f`
    ((∀ x : Icc (0 : ℝ) 1, expo x = Real.exp x) ∧ expo = 1 + T expo) := by
  have sum : HasSum (fun n : ℕ => (T ^ n) (1 : V)) expo := by
    have h := (solution.2.2.2 1 1).2 expo fun x => by
      rw [one_mul, ← T_apply]
      exact DFunLike.congr_fun expo_eq x
    simpa using h
  refine ⟨⟨fun f C hC => ContinuousMap.norm_le f hC, T_apply⟩, norm_T, pow_one_apply, abs_pow_le,
    fun n => ?_, ⟨fun x => ?_, sum⟩, fun _ => rfl, expo_eq⟩
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact norm_pow hn
  · exact sum.map (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x).continuous

end Arche.Developments.HairsBreadth.Claim8
