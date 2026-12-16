import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Rail

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

example (x u : E) (hu : u ≠ 0) (a : K) :
    inner K u (x - a • u) = 0 ↔ a = inner K u x / inner K u u :=
  coefficient x u hu a

example (x u : E) (hu : u ≠ 0) (q : E) (hq : ∃ t : K, q = t • u) :
    ‖x - q‖ ^ 2 = ‖x - project K u x‖ ^ 2 + ‖project K u x - q‖ ^ 2 ∧
    (q ≠ project K u x → ‖x - project K u x‖ < ‖x - q‖) ∧
    ((∀ t : K, ‖x - q‖ ≤ ‖x - t • u‖) ↔ inner K u (x - q) = 0) :=
  closest K x u hu q hq

example (t : ℝ) :
    (5 - 2*t)^2 + (-t)^2 = 5 + 5*(t-2)^2 ∧
    (t ≠ 2 → 5 < (5 - 2*t)^2 + (-t)^2) := floorCost t

#print axioms Arche.Rail.coefficient
#print axioms Arche.Rail.closest
#print axioms Arche.Rail.floorCost

example (P : E →ₗ[K] E) (S : Submodule K E)
    (lands : ∀ x, P x ∈ S) (perp : ∀ x, ∀ s ∈ S, inner K s (x - P x) = 0)
    (x y : E) :
    inner K y (P x) = inner K (P y) (P x) ∧
    inner K (P y) (P x) = inner K (P y) x ∧
    inner K y (P x) = inner K (P y) x :=
  adjoint K P S lands perp x y

example (x y u : E) (hu : u ≠ 0) :
    inner K y (project K u x) = inner K (project K u y) x :=
  slide K x y u hu

example (x r u : E) (a : K) :
    inner K (a • u) r = starRingEnd K a * inner K u r ∧
    inner K u (a • x) = a * inner K u x :=
  slots K x r u a

#print axioms Arche.Rail.adjoint
#print axioms Arche.Rail.slide
#print axioms Arche.Rail.slots
#print axioms Arche.Rail.probes


open Complex (I)

example :
    project ℝ !₂[(2 : ℝ), 1] !₂[(5 : ℝ), 0] = !₂[4, 2] ∧
    !₂[(5 : ℝ), 0] - !₂[(4 : ℝ), 2] = !₂[1, -2] ∧
    inner ℝ !₂[(2 : ℝ), 1] !₂[1, -2] = 0 ∧
    ‖!₂[(1 : ℝ), -2]‖ ^ 2 = 5 ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), (∃ t : ℝ, q = t • !₂[(2 : ℝ), 1]) →
      q ≠ !₂[4, 2] → ‖!₂[(5 : ℝ), 0] - !₂[(4 : ℝ), 2]‖ < ‖!₂[(5 : ℝ), 0] - q‖ :=
  hook

example :
    project ℂ !₂[1, I] !₂[(0 : ℂ), 2] = !₂[-I, 1] ∧
    inner ℂ !₂[1, I] (!₂[(0 : ℂ), 2] - I • !₂[1, I]) = -4 * I ∧
    inner ℂ !₂[1, I] (!₂[(0 : ℂ), 2] - I • !₂[1, I]) ≠ 0 ∧
    ∀ q : EuclideanSpace ℂ (Fin 2), (∃ t : ℂ, q = t • !₂[1, I]) →
      q ≠ !₂[-I, 1] → ‖!₂[(0 : ℂ), 2] - !₂[-I, 1]‖ < ‖!₂[(0 : ℂ), 2] - q‖ :=
  phase

#print axioms Arche.Rail.hook
#print axioms Arche.Rail.phase

example (v w z : ℝ × ℝ) (a : ℝ) :
    B v w = B w v ∧ B (a • v + z) w = a * B v w + B z w ∧
    B w (a • v + z) = a * B w v + B w z ∧ 0 ≤ B v v :=
  form v w z a

example :
    railPoint 1 ≠ (0 : ℝ × ℝ) ∧ (∀ v, B v (railPoint 1) = 0) ∧
    (∀ t s, B ((5, 0) - railPoint t) (railPoint s) = 0 ∧ price t = 25 ∧ price t ≤ price s) ∧
    railPoint 0 ≠ railPoint 1 ∧ price 0 = price 1 :=
  blind

#print axioms Arche.Rail.form
#print axioms Arche.Rail.blind

example (x u : E) (hu : u ≠ 0) :
    (∀ t : K, inner K (t • u) (x - project K u x) = 0) ∧
    ∀ q : E, (∃ t : K, q = t • u) →
      ((∀ t : K, ‖x - q‖ ≤ ‖x - t • u‖) ↔ q = project K u x) :=
  uniquePoint K x u hu

example :
    inner ℂ !₂[(0 : ℂ), 2] !₂[1, I] / inner ℂ !₂[1, I] !₂[1, I] = I :=
  swapped

example (a : ℝ) (x y : E) [InnerProductSpace ℝ E] :
    inner ℝ (a • x) y = a * inner ℝ x y :=
  realSlot a x y

#print axioms Arche.Rail.uniquePoint
#print axioms Arche.Rail.swapped
#print axioms Arche.Rail.realSlot

example (r u : E) :
    inner K u r = 0 ↔ ∀ t : K, inner K (t • u) r = 0 :=
  probes r u

example (x u : E) (hu : u ≠ 0) :
    inner K u (x - project K u x) = 0 :=
  residual K x u hu

example (x u : E) (hu : u ≠ 0) (t : K) :
    ‖x - t • u‖ ^ 2 = ‖x - project K u x‖ ^ 2 + ‖project K u x - t • u‖ ^ 2 :=
  penalty K x u hu t

example (x y u : E) (a : K) :
    project K u (x + y) = project K u x + project K u y ∧
    project K u (a • x) = a • project K u x :=
  ⟨map_add _ _ _, map_smul _ _ _⟩

example (t : ℝ) : meter (railPoint t) = 0 ∧ price t = 25 := hidden t

#print axioms Arche.Rail.residual
#print axioms Arche.Rail.penalty
#print axioms Arche.Rail.strict
#print axioms Arche.Rail.hidden
#print axioms Arche.Rail.project

example (P : E →ₗ[K] E) (S : Submodule K E)
    (lands : ∀ x, P x ∈ S) (perp : ∀ x, ∀ s ∈ S, inner K s (x - P x) = 0)
    (x y : E) :
    P (P x) = P x ∧ inner K (P y) (P x) = inner K y (P (P x)) ∧
    inner K y (P (P x)) = inner K y (P x) :=
  twice K P S lands perp x y

#print axioms Arche.Rail.twice
