import Arche.Lessons.Next.N1Circle.Ideals
import Arche.Drills.Items.ThreeWays

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Extension

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays
open scoped ComplexConjugate
open LaurentPolynomial (C)

theorem m2 (I : Ideal Trig) :
    (∀ h : A, ∃ x y : Trig, h = x + C Complex.I * y) ∧
    ∃ J : Ideal A,
      (∀ h : A, h ∈ J ↔ ∃ x ∈ I, ∃ y ∈ I, h = (x : A) + C Complex.I * y) ∧
      (∀ h ∈ J, bar h ∈ J ∧ ∀ t : ℝ, val t (bar h) = conj (val t h)) ∧
      (∀ z : Trig, (z : A) ∈ J ↔ z ∈ I) := by
  refine ⟨?_, Ideals.ext I, fun _ => Iff.rfl,
    fun h hh => ⟨Ideals.bar_mem_ext hh,fun t => val_bar t h⟩,fun _ => Ideals.coe_mem_ext⟩
  intro h
  obtain ⟨x,y,e,_⟩ := Ideals.parts h
  exact ⟨x,y,e⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Extension
