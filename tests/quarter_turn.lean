import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Matrix Polynomial
open Arche.QuarterTurn

example (v : Fin 2 → ℝ) :
    (fun j => ((turn ℝ *ᵥ v) j : ℂ)) = turn ℂ *ᵥ (fun j => (v j : ℂ)) :=
  extendTick v

example (r : ℝ) : ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v := noReal r

example (z : ℂ) (v : Fin 2 → ℂ) :
    (v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      (z = Complex.I ∨ z = -Complex.I) ∧ v 0 ≠ 0 ∧ v 1 = z * v 0 :=
  allComplex z v

example (v : Plane ℂ) (h : turn ℂ *ᵥ v = Complex.I • v) :
    turn ℝ *ᵥ (fun j => (v j).re) = -(fun j => (v j).im) ∧
    turn ℝ *ᵥ (fun j => (v j).im) = (fun j => (v j).re) :=
  compareParts v h

example :
    (fun j => (![1, Complex.I] j).re) = ![(1 : ℝ), 0] ∧
    (fun j => (![1, Complex.I] j).im) = ![(0 : ℝ), 1] ∧
    turn ℝ *ᵥ east = -north ∧ turn ℝ *ᵥ north = east ∧
    ∀ v : Plane ℝ, v = v 0 • east + v 1 • north ∧
      turn ℝ *ᵥ v = v 1 • east - v 0 • north :=
  planeAgain

example (K : Type*) [Field K] :
    (turn K).charpoly = X ^ 2 + 1 ∧ minpoly K (turn K) = X ^ 2 + 1 :=
  ⟨clockDet K, clockMin K⟩

example : (turn ℂ).charpoly.IsRoot Complex.I ∧
    ¬ ∃ (r : ℝ) (v : Plane ℝ), v ≠ 0 ∧ turn ℝ *ᵥ v = r • v := falseReport

example : (1 : Two ℝ).charpoly = (X - 1) ^ 2 ∧ shear.charpoly = (X - 1) ^ 2 ∧
    ¬ ∃ P : (Two ℝ)ˣ, (↑P⁻¹ : Two ℝ) * 1 * ↑P = shear :=
  nine

example : minpoly ℝ (1 : Two ℝ) = X - 1 ∧ minpoly ℝ shear = (X - 1) ^ 2 :=
  ⟨identityMin, shearMin⟩

example (x z : ℂ) : ![x, z * x] = x • ![1, z] := multiple z x

example : (turn ℝ).charpoly.map (algebraMap ℝ ℂ) = (turn ℂ).charpoly := extendDet

example : east ≠ 0 ∧ (1 : Two ℝ) *ᵥ east = east ∧ shear *ᵥ east = east ∧
    (1 : Two ℝ).charpoly.rootMultiplicity 1 = 2 ∧ shear.charpoly.rootMultiplicity 1 = 2 :=
  repeated

example :
    (∀ r : ℝ, ¬ ∃ v : Plane ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    ∀ z : ℂ, (∃ v : Plane ℂ, v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      z = Complex.I ∨ z = -Complex.I :=
  fieldSpectra

example (v : Plane ℝ) : shear *ᵥ v = ![v 0 + v 1, v 1] ∧
    (shear - 1) *ᵥ v = ![v 1, 0] ∧ (shear - 1) ^ 2 = 0 :=
  ⟨move v, displacement v, squareZero⟩

example :
    minpoly ℝ (1 : Two ℝ) = X - 1 ∧ minpoly ℝ shear = (X - 1) ^ 2 ∧
    (1 : Two ℝ).charpoly = (X - 1) ^ 2 ∧ shear.charpoly = (X - 1) ^ 2 :=
  shortest

example :
    (turn ℝ).charpoly = X ^ 2 + 1 ∧ (turn ℂ).charpoly = X ^ 2 + 1 ∧
    minpoly ℝ (turn ℝ) = X ^ 2 + 1 ∧ minpoly ℂ (turn ℂ) = X ^ 2 + 1 ∧
    (turn ℂ).charpoly.IsRoot Complex.I ∧
    (¬ ∃ (r : ℝ) (v : Plane ℝ), v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    ∀ z : ℂ, (turn ℂ).charpoly.IsRoot z ↔
      (z = Complex.I ∨ z = -Complex.I) ∧
      ![1, z] ≠ (0 : Plane ℂ) ∧ turn ℂ *ᵥ ![1, z] = z • ![1, z] :=
  fieldReport

#print axioms Arche.QuarterTurn.extendTick
#print axioms Arche.QuarterTurn.noReal
#print axioms Arche.QuarterTurn.allComplex
#print axioms Arche.QuarterTurn.arrows
#print axioms Arche.QuarterTurn.clockDet
#print axioms Arche.QuarterTurn.clockMin
#print axioms Arche.QuarterTurn.falseReport
#print axioms Arche.QuarterTurn.nine
#print axioms Arche.QuarterTurn.shortest
#print axioms Arche.QuarterTurn.fieldReport
#print axioms Arche.QuarterTurn.multiple
#print axioms Arche.QuarterTurn.extendDet
#print axioms Arche.QuarterTurn.repeated
#print axioms Arche.QuarterTurn.fieldSpectra
#print axioms Arche.QuarterTurn.planeAgain
#print axioms Arche.QuarterTurn.identityMin
#print axioms Arche.QuarterTurn.shearMin
