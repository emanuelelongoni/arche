import Arche.Developments.OpenPlaces.Claim1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Arche.Developments.OpenPlaces.Claim6
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Reading (word Letter)
open Arche.Developments.OpenPlaces.Claim1

/-!
Certificate for the claim `m6` of `dev.alg.laws.unique-reading.open-places`, stated in the problem "A
calculator that knows the derivative".

The keys are `+`, `·` and every real number as a symbol without places. A term in one variable is a
term over a set with one element.
-/

/-- The algebra of the pairs `(a, a')`. -/
noncomputable def pairs : Alg.{0, 0} (calculator ℝ) where
  carrier := ℝ × ℝ
  op
  | .plus, p => ((p (0 : Fin 2)).1 + (p (1 : Fin 2)).1, (p (0 : Fin 2)).2 + (p (1 : Fin 2)).2)
  | .times, p => ((p (0 : Fin 2)).1 * (p (1 : Fin 2)).1,
      (p (0 : Fin 2)).2 * (p (1 : Fin 2)).1 + (p (0 : Fin 2)).1 * (p (1 : Fin 2)).2)
  | .num c, _ => (c, 0)

/-- The terms in the variable `x`. -/
abbrev T1 := Term (calculator ℝ) Unit

/-- The variable `x`. -/
def tx : T1 := .var ()

/-- The function that a term describes. -/
noncomputable def function (t : T1) (r : ℝ) : ℝ := value (A := numbers ℝ) (fun _ => r) t

/-- The value of a term at a pair. -/
noncomputable def atPair (p : ℝ × ℝ) (t : T1) : ℝ × ℝ := value (A := pairs) (fun _ => p) t

/-- The rules for the derivative of a sum and of a product are the two keys. -/
theorem atPair_eq (t : T1) (r : ℝ) :
    (atPair (r, 1) t).1 = function t r ∧ HasDerivAt (function t) (atPair (r, 1) t).2 r := by
  induction t with
  | var z => exact ⟨rfl, hasDerivAt_id r⟩
  | app c t ih =>
    cases c with
    | plus =>
      have h0 := ih (0 : Fin 2)
      have h1 := ih (1 : Fin 2)
      exact ⟨congrArg₂ (· + ·) h0.1 h1.1, h0.2.add h1.2⟩
    | times =>
      have h0 := ih (0 : Fin 2)
      have h1 := ih (1 : Fin 2)
      refine ⟨congrArg₂ (· * ·) h0.1 h1.1, ?_⟩
      have h := h0.2.mul h1.2
      rw [← h0.1, ← h1.1] at h
      exact h
    | num c => exact ⟨rfl, hasDerivAt_const r c⟩

/-- The claim `m6`. -/
theorem certificate :
    -- the keys of the algebra of pairs
    ((∀ a a' b b' : ℝ, pairs.op Key.plus ![(a, a'), (b, b')] = (a + b, a' + b')) ∧
      (∀ a a' b b' : ℝ, pairs.op Key.times ![(a, a'), (b, b')] = (a * b, a' * b + a * b')) ∧
      ∀ (c : ℝ) (e : Fin 0 → ℝ × ℝ), pairs.op (Key.num c) e = (c, 0)) ∧
    -- the value of any term at `(r, 1)` is `(f(r), f'(r))`, and `f` has a derivative there
    (∀ (t : T1) (r : ℝ), DifferentiableAt ℝ (function t) r ∧
      atPair (r, 1) t = (function t r, deriv (function t) r)) ∧
    -- `t = · x + x 3` at `(2, 1)`
    (let t : T1 := tMul tx (tAdd tx (tNum 3));
      (word t).1 = [times, .inr (), plus, .inr (), num 3] ∧
        (∀ x, function t x = x * (x + 3)) ∧ (∀ x, function t x = x ^ 2 + 3 * x) ∧
        atPair (2, 1) (tAdd tx (tNum 3)) = (5, 1) ∧ atPair (2, 1) t = (10, 7) ∧
        function t 2 = 10 ∧ deriv (function t) 2 = 7) ∧
    -- the sine, by the chain rule
    ∀ (g : ℝ → ℝ) (r a a' : ℝ), g r = a → HasDerivAt g a' r →
      Real.sin (g r) = Real.sin a ∧ HasDerivAt (fun x => Real.sin (g x)) (a' * Real.cos a) r := by
  have main : ∀ (t : T1) (r : ℝ), DifferentiableAt ℝ (function t) r ∧
      atPair (r, 1) t = (function t r, deriv (function t) r) := fun t r =>
    ⟨(atPair_eq t r).2.differentiableAt, Prod.ext (atPair_eq t r).1 (atPair_eq t r).2.deriv.symm⟩
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩, main, ?_, ?_⟩
  · intro t
    have hf : ∀ x, function t x = x * (x + 3) := fun _ => rfl
    have h1 : atPair (2, 1) (tAdd tx (tNum 3)) = (5, 1) := by
      change ((2 + 3, 1 + 0) : ℝ × ℝ) = (5, 1)
      norm_num
    have h2 : atPair (2, 1) t = (10, 7) := by
      change ((2 * (2 + 3), 1 * (2 + 3) + 2 * (1 + 0)) : ℝ × ℝ) = (10, 7)
      norm_num
    have h3 := (main t 2).2.symm.trans h2
    refine ⟨?_, hf, fun x => by rw [hf]; ring, h1, h2, (Prod.ext_iff.1 h3).1, (Prod.ext_iff.1 h3).2⟩
    simp only [t, word_tMul, word_tAdd, word_tNum]
    rfl
  · rintro g r _ a' rfl h
    refine ⟨rfl, ?_⟩
    rw [mul_comm]
    exact h.sin

end Arche.Developments.OpenPlaces.Claim6
