import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Shared
open Set
abbrev I := Fin 3
abbrev Pt := ℝ × ℝ
abbrev Cell := I × I
def seg (i : I) := Icc (i.val:ℝ) (i.val+1:ℝ)
def knot (x : ℝ) := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3
structure Hill (f : ℝ → ℝ) : Prop where
  start : f 0 = 0
  finish : f 3 = 3
  one : f 1 ∈ Icc (1/4:ℝ) (11/4)
  two : f 2 ∈ Icc (1/4:ℝ) (11/4)
  affine : ∀ i : I, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ seg i, f x = a*x+b

noncomputable def lo (f : ℝ → ℝ) (i : I) := min (f i.val) (f (i.val+1))
noncomputable def hi (f : ℝ → ℝ) (i : I) := max (f i.val) (f (i.val+1))
noncomputable def bot (f g : ℝ → ℝ) (e : Cell) := max (lo f e.1) (lo g e.2)
noncomputable def top (f g : ℝ → ℝ) (e : Cell) := min (hi f e.1) (hi g e.2)
def onCell (f g : ℝ → ℝ) (p : Pt) (e : Cell) :=
  p.1 ∈ seg e.1 ∧ p.2 ∈ seg e.2 ∧ f p.1 = g p.2
def inc (f g : ℝ → ℝ) (p : Pt) (e : Cell) :=
  onCell f g p e ∧ (f p.1 = bot f g e ∨ f p.1 = top f g e)
noncomputable def edges (f g : ℝ → ℝ) : Finset Cell := by
  classical
  exact Finset.univ.filter fun e => bot f g e < top f g e

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Shared
