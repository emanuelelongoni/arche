import Arche.Lessons.First.W2Laws.Preserved
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Lattice

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim6
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Laws.Preserved

/-!
Certificate for the claim `m6` of `dev.alg.laws.preserved.none-and-some`, on the functions from `ℝ` to `ℝ`.

The algebra of all functions is the product `prod fun _ : ℝ => ringAlg ℝ` of copies of `ℝ`, one for each
place, with the keys `+`, `-`, `0`, `·`, `1`.
-/

universe x

/-- The continuous functions, a part of the product. -/
def continuousPart : Subalg (prod fun _ : ℝ => ringAlg ℝ) where
  set := {f : ℝ → ℝ | Continuous f}
  closed
    | .add, _, h => Continuous.add (h (0 : Fin 2)) (h (1 : Fin 2))
    | .neg, _, h => Continuous.neg (h (0 : Fin 1))
    | .zero, _, _ => continuous_const (y := (0 : ℝ))
    | .mul, _, h => Continuous.mul (h (0 : Fin 2)) (h (1 : Fin 2))
    | .one, _, _ => continuous_const (y := (1 : ℝ))

/-- The continuous functions as a subring of all functions. -/
def continuousRing : Subring (ℝ → ℝ) where
  carrier := {f | Continuous f}
  add_mem' := Continuous.add
  mul_mem' := Continuous.mul
  neg_mem' := Continuous.neg
  zero_mem' := continuous_const
  one_mem' := continuous_const

/-- The claim `m6`. -/
theorem certificate :
    -- the continuous functions are closed under `+`, `-`, `·`, `0`, `1` in the product of copies of `ℝ`
    (continuousPart.set = {f : ℝ → ℝ | Continuous f}) ∧
    -- so every law that holds in `ℝ` holds for all functions and for the continuous ones
    (∀ (X : Type x) (t t' : Term ringSig X), Holds (ringAlg ℝ) t t' →
      Holds (prod fun _ : ℝ => ringAlg ℝ) t t' ∧ Holds continuousPart.alg t t') ∧
    -- and they form a commutative ring, with the sum and the product at each place
    (∃ _ : CommRing {f : ℝ → ℝ // Continuous f},
      (∀ (f g : {f : ℝ → ℝ // Continuous f}) (x : ℝ), (f + g).1 x = f.1 x + g.1 x ∧
        (f * g).1 x = f.1 x * g.1 x ∧ (-f).1 x = -f.1 x) ∧
      ∀ x : ℝ, (0 : {f : ℝ → ℝ // Continuous f}).1 x = 0 ∧
        (1 : {f : ℝ → ℝ // Continuous f}).1 x = 1) ∧
    -- `max(x, 0)` and `max(-x, 0)` are continuous, not the zero function, and have the product `0`
    ((Continuous fun x : ℝ => max x 0) ∧ (Continuous fun x : ℝ => max (-x) 0) ∧
      (fun x : ℝ => max x 0) ≠ (fun _ => 0) ∧ (fun x : ℝ => max (-x) 0) ≠ (fun _ => 0) ∧
      ∀ x : ℝ, max x 0 * max (-x) 0 = 0) ∧
    -- in `ℝ` itself a product is `0` only if a factor is
    (∀ x y : ℝ, x * y = 0 → x = 0 ∨ y = 0) ∧
    -- if `f(x)² = 0` for all `x`, then `f = 0`
    (∀ f : ℝ → ℝ, (∀ x, f x ^ 2 = 0) → f = fun _ => 0) ∧
    -- a continuous `f` has a continuous `g` with `fg = 1` exactly if `f` is nowhere `0`
    (∀ f : ℝ → ℝ, Continuous f →
      ((∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, f x * g x = 1) ↔ ∀ x, f x ≠ 0)) ∧
    -- `f(x) = x` is continuous, is not the zero function, and has no such `g`
    ((Continuous fun x : ℝ => x) ∧ (fun x : ℝ => x) ≠ (fun _ => 0) ∧
      ¬ ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, x * g x = 1) := by
  refine ⟨rfl, fun X t t' h => ⟨holds_prod fun _ => h, holds_sub (holds_prod fun _ => h) _⟩,
    ⟨inferInstanceAs (CommRing continuousRing), fun f g x => ⟨rfl, rfl, rfl⟩, fun x => ⟨rfl, rfl⟩⟩,
    ⟨continuous_id.max continuous_const, continuous_neg.max continuous_const, fun h => ?_, fun h => ?_,
      fun x => ?_⟩, fun x y => mul_eq_zero.mp, fun f h => funext fun x => pow_eq_zero_iff two_ne_zero |>.mp
      (h x), fun f hf => ⟨?_, fun h => ⟨fun x => (f x)⁻¹, hf.inv₀ h, fun x => mul_inv_cancel₀ (h x)⟩⟩,
    continuous_id, fun h => one_ne_zero (α := ℝ) (congrFun h 1), ?_⟩
  · have := congrFun h 1
    norm_num at this
  · have := congrFun h (-1)
    norm_num at this
  · rcases le_total x 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rintro ⟨g, _, hg⟩ x hx
    have := hg x
    rw [hx, zero_mul] at this
    exact zero_ne_one this
  · rintro ⟨g, _, hg⟩
    have := hg 0
    rw [zero_mul] at this
    exact zero_ne_one this

end Arche.Developments.NoneAndSome.Claim6
