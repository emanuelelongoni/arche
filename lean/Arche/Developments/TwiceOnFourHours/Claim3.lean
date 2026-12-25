import Arche.Lessons.First.W2Sequences.Ends
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace Arche.Developments.TwiceOnFourHours.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.sequences.ends.twice-on-four-hours`, stated in the section
"Every map has two shadows": `0 → ℝ → S → S → 0` with the derivative in the middle is exact.
-/

open scoped ContDiff
open Function Arche.Lessons.First.W2Sequences.Ends

/-- The space `S` of all functions `ℝ → ℝ` that can be differentiated as often as one likes. -/
def S : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact ContDiff.add hf hg
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (fun x => c • f x)
    exact ContDiff.const_smul c hf

theorem S.differentiable (f : S) : Differentiable ℝ (f : ℝ → ℝ) :=
  (contDiff_infty_iff_deriv.1 f.2).1

/-- The derivative, as a linear map from `S` to `S`. -/
noncomputable def D : S →ₗ[ℝ] S where
  toFun f := ⟨deriv f, (contDiff_infty_iff_deriv.1 f.2).2⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    deriv_add (S.differentiable f x) (S.differentiable g x)
  map_smul' c f := Subtype.ext <| funext fun x => deriv_const_smul c (S.differentiable f x)

/-- A number, as a constant function. -/
def const : ℝ →ₗ[ℝ] S where
  toFun c := ⟨fun _ => c, by
    change ContDiff ℝ ∞ (fun _ : ℝ => c)
    exact contDiff_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every function in `S` has an antiderivative in `S`. -/
theorem surjective_D : Surjective D := by
  intro f
  have hc : Continuous (f : ℝ → ℝ) := (S.differentiable f).continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, (f : ℝ → ℝ) t) ((f : ℝ → ℝ) x) x :=
    fun x => hc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hD : deriv (fun x => ∫ t in (0 : ℝ)..x, (f : ℝ → ℝ) t) = f := funext fun x => (hd x).deriv
  refine ⟨⟨fun x => ∫ t in (0 : ℝ)..x, (f : ℝ → ℝ) t,
    contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩⟩, Subtype.ext hD⟩
  rw [hD]
  exact f.2

/-- Only the constant functions have the derivative `0`. -/
theorem ker_D (f : S) : D f = 0 ↔ ∃ c, const c = f := by
  constructor
  · intro h
    have h' : ∀ x, deriv (f : ℝ → ℝ) x = 0 := fun x => congrFun (congrArg Subtype.val h) x
    exact ⟨(f : ℝ → ℝ) 0, Subtype.ext <| funext fun x =>
      is_const_of_deriv_eq_zero (S.differentiable f) h' 0 x⟩
  · rintro ⟨c, rfl⟩
    exact Subtype.ext <| funext fun x => deriv_const x c

/-- The claim `m3`. -/
theorem certificate :
    -- what `S`, the derivative and the first map are
    (∀ f : ℝ → ℝ, f ∈ S ↔ ContDiff ℝ ∞ f) ∧
    (∀ (f : S) (x : ℝ), HasDerivAt (f : ℝ → ℝ) ((D f : ℝ → ℝ) x) x) ∧
    (∀ c x : ℝ, (const c : ℝ → ℝ) x = c) ∧
    -- the derivative is surjective, and only the constants become `0`
    Surjective D ∧
    (∀ f : S, D f = 0 ↔ ∃ c : ℝ, ∀ x, (f : ℝ → ℝ) x = c) ∧
    -- `0 → ℝ → S → S → 0` is exact
    (ExactAt (fromZero ℝ ℝ) const ∧ ExactAt const D ∧ ExactAt D (toZero ℝ S)) := by
  refine ⟨fun _ => Iff.rfl, fun f x => (S.differentiable f x).hasDerivAt, fun _ _ => rfl,
    surjective_D, fun f => (ker_D f).trans ⟨?_, ?_⟩, (exact_left _).2 ?_,
    Submodule.ext fun f => (ker_D f).symm, (exact_right _).2 surjective_D⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, fun _ => rfl⟩
  · rintro ⟨c, h⟩; exact ⟨c, Subtype.ext <| funext fun x => (h x).symm⟩
  · intro c c' h
    exact congrFun (congrArg Subtype.val h) 0

end Arche.Developments.TwiceOnFourHours.Claim3
