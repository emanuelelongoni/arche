import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Arche.SineCurve

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example : IsPreconnected (univ : Set X) ↔
    ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y :=
  twoColours

#print axioms twoColours

example {s : Set X} (hs : IsPreconnected s) (f : X → Y) (hf : ContinuousOn f s) :
    IsPreconnected (f '' s) := imageTest hs f hf

example (h : ∀ x y : X, Nonempty (Path x y)) : IsPreconnected (univ : Set X) :=
  byPaths h

#print axioms imageTest
#print axioms byPaths

open Real

example {y a : ℝ} (hy : y ∈ Icc (-1) 1) (ha : 0 < a) :
    ∃ x ∈ Ioo (0 : ℝ) a, sin x⁻¹ = y := nearWall hy ha

example : closure trace = trace ∪ ({0} : Set ℝ) ×ˢ Icc (-1) 1 := closeTrace

example : IsConnected curve := curveConnected

example : IsCompact curve := curveCompact

#print axioms nearWall
#print axioms closeTrace
#print axioms curveConnected
#print axioms curveCompact

example : curve = (fun x : ℝ => (x, sin x⁻¹)) '' Ioc 0 1 ∪
    ({0} : Set ℝ) ×ˢ Icc (-1) 1 := rfl

example (x : unitInterval → ℝ) (hx : Continuous x) (h₀ : x 0 = 0) (h₁ : x 1 ≠ 0) :
    ∃ s < (1 : unitInterval), x s = 0 ∧ ∀ t > s, x t ≠ 0 :=
  lastZero x hx h₀ h₁

example : ¬ JoinedIn curve (0, 0) (1, sin 1) := noCrossing

example : IsConnected curve ∧ IsCompact curve ∧ ¬ IsPathConnected curve :=
  continuum

example : Continuous (abs : ℝ → ℝ) ∧ IsConnected (univ : Set ℝ) ∧
    abs '' (univ : Set ℝ) = Ici (0 : ℝ) ∧ IsConnected (abs '' (univ : Set ℝ)) ∧
    IsConnected ({1} : Set ℝ) ∧ abs ⁻¹' ({1} : Set ℝ) = {-1, 1} ∧
    ¬ IsPreconnected (abs ⁻¹' ({1} : Set ℝ)) :=
  fold

#print axioms lastZero
#print axioms noCrossing
#print axioms continuum
#print axioms fold

example : full = (fun x : ℝ => (x, sin x⁻¹)) '' Ioi 0 ∪
    ({0} : Set ℝ) ×ˢ Icc (-1) 1 := rfl

example : IsConnected full ∧ ¬ IsPathConnected full ∧ ¬ IsCompact full := printed

example (c : ℝ → Bool) : c |(-1 : ℝ)| = c |(1 : ℝ)| := sameReport c

#print axioms printed
#print axioms sameReport

example (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsPreconnected (univ : Set X) ∧ ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y :=
  emptyTest X

example {p q : ℝ × ℝ} (h : JoinedIn curve p q) : JoinedIn full p q := carry h

example : curve ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1 := inBox

example : ¬ JoinedIn full (0, 0) (1, sin 1) := obstruction

example : (0, 0) ∈ curve ∧ (1, sin 1) ∈ curve := endpoints

example : IsConnected full := printedConnected

example : ¬ IsCompact full := escapes

#print axioms emptyTest
#print axioms carry
#print axioms inBox
#print axioms obstruction
#print axioms endpoints
#print axioms printedConnected
#print axioms escapes
