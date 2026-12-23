import Mathlib
import Arche.Lessons.Knots.Bracket

namespace Arche.Lessons.Knots.Jones
open Arche.Lessons.Knots.Bracket Bracket.Resolution

abbrev Data := ℤ × Resolution
inductive Step : Data → Data → Prop
  | curl (w s t) : Step (w,t) (w + sign s,kink s t)
  | pair (w p q) : Step (w,p) (w,bigon p q)
  | slideMove (w s a b c d) : Step (w,slide s a b c) (w,slide s a b d)
  | swap (w a b c d) :
    Step (w,fork (fork a b) (fork c d)) (w,fork (fork a c) (fork b d))

abbrev Moves := Relation.EqvGen Step
variable {K : Type} [Field K] {x : K}

def X (x : K) (D : Data) := (-(x^3))^(-D.1) * eval x D.2

theorem signs {A : Type} {p q : Diagram.Patch A} (h : Diagram.Local p q) :
    weight p = weight q + (match p with
      | .curl s .. => sign s
      | _ => 0) := by
  cases h with
  | one => simp [weight]
  | two s => cases s <;> simp [weight,sign]
  | three => simp [weight]

/-- top.knots.jones.proof s1. Invariance on resolved moves.
Simultaneous orientation reversal leaves both entries unchanged. -/
theorem invariant (hx : x ≠ 0) {D E : Data} (h : Moves D E) : X x D = X x E := by
  induction h with
  | rel _ _ m =>
    cases m with
    | curl w s t =>
      simp only [X,one hx,← mul_assoc,← zpow_add₀ (neg_ne_zero.mpr (pow_ne_zero 3 hx))]
      rw [show -(w + sign s) + sign s = -w by abel]
    | pair => simp [X,two hx]
    | slideMove w s a b c d => simp only [X,three hx s a b c d]
    | swap => simp only [X,eval]; ring
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

def flip : Resolution → Resolution
  | leaf n => leaf n
  | fork a b => fork (flip b) (flip a)

theorem exchange (x : K) (t : Resolution) : eval x (flip t) = eval x⁻¹ t := by
  induction t with
  | leaf => simp [flip,eval,δ]; ring
  | fork a b i j => simp [flip,eval,i,j,add_comm]

/-- top.knots.jones.proof s2. Exchange the branches and negate writhe. -/
theorem mirror (x : K) (w : ℤ) (t : Resolution) :
    X x (-w, flip t) = X x⁻¹ (w,t) := by
  simp [X,exchange,inv_pow,← inv_neg,zpow_neg]

/-- top.knots.jones.proof s3. Eliminate the unoriented smoothing,
then divide through by the common writhe factor. -/
theorem skein (hx : x ≠ 0) (w : ℤ) (a b : Resolution) :
    x^4 * X x (w+1,fork a b) - (x⁻¹)^4 * X x (w-1,fork b a) =
      ((x⁻¹)^2 - x^2) * X x (w,a) := by
  have raw : x * eval x (fork a b) - x⁻¹ * eval x (fork b a) =
      (x^2 - (x⁻¹)^2) * eval x a := by
    simp only [eval]
    ring
  have h : -(x^3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hx)
  simp only [X,show -(w+1) = -w + (-1) by abel,show -(w-1) = -w + 1 by abel,
    zpow_add₀ h,zpow_neg_one,zpow_one]
  calc
    _ = -((-(x^3))^(-w)) * (x * eval x (fork a b) - x⁻¹ * eval x (fork b a)) := by
      field_simp
      ring
    _ = _ := by rw [raw]; ring

end Arche.Lessons.Knots.Jones
