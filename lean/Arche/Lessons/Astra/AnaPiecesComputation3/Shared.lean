import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation3.Shared
open Set
noncomputable section

abbrev F := ℝ → ℝ → ℝ
abbrev I := Icc (0:ℝ) 1
def avg (f : F) := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y
def OnSq (f : F) := ContinuousOn (Function.uncurry f) (I ×ˢ I)
def PartialX (f dx : F) := ∀ x ∈ I, ∀ y ∈ I,
  HasDerivWithinAt (fun t => f t y) (dx x y) I x
def PartialY (f dy : F) := ∀ x ∈ I, ∀ y ∈ I,
  HasDerivWithinAt (f x) (dy x y) I y
def Trial (v dx dy : F) : Prop :=
  OnSq v ∧ OnSq dx ∧ OnSq dy ∧ PartialX v dx ∧ PartialY v dy ∧
  ∀ t ∈ I, v 0 t = 0 ∧ v 1 t = 0 ∧ v t 0 = 0 ∧ v t 1 = 0
def Flux (a b : F) : Prop :=
  OnSq a ∧ OnSq b ∧ ∃ dx dy : F, OnSq dx ∧ OnSq dy ∧ PartialX a dx ∧ PartialY b dy ∧
    ∀ x ∈ I, ∀ y ∈ I, dx x y + dy x y = -1

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Shared
