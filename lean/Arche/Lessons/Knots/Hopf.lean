import Mathlib
import Arche.Lessons.Knots.TwoTrefoils
import Arche.Lessons.Knots.Linking

namespace Arche.Lessons.Knots.Hopf
open Diagram Arche.Lessons.Knots.Bracket TwoTrefoils

def first : Wire Bool := ⟨true,0⟩
def second : Wire Bool := ⟨false,1⟩

/-- At the second intersection the tangent order reverses and the
overpass changes component. Each reversal negates the sign. -/
def rings (s : Bool) : Code Bool :=
  [.cross s first second second, .cross (!(!s)) second first first]

/-- x.top.knots.hopf.solution s1. Half the mixed sign sum. -/
theorem linking (s : Bool) :
    Linking.lk 0 1 (rings s) = if s then 1 else -1 := by
  cases s <;> norm_num [Linking.lk,Linking.total,Linking.signs,rings,Linking.trace,
    Linking.event,first,second,Linking.value]

/-- x.top.knots.hopf.solution s1. No chain reaches a diagram without
mixed crossings between these two components. -/
theorem nonsplit (s : Bool) {A : Type} (D : Code A)
    (h : Chain (rings s) D) : Linking.signs 0 1 D ≠ [] := by
  intro e
  have v := Linking.invariant 0 1 (by decide) h
  rw [linking,Linking.separated 0 1 D e] at v
  cases s <;> norm_num at v

variable {K : Type} [Field K] {x : K}

/-- x.top.knots.hopf.solution s2. The two mixed leaves each give one. -/
theorem four (hx : x ≠ 0) : eval x (braid 2 0) =
    x^2 * δ x + 2 + (x⁻¹)^2 * δ x := by
  simp [braid,eval]
  field_simp
  ring

/-- x.top.knots.hopf.solution s2. Compare with two disjoint circles. -/
theorem brackets (hx : x ≠ 0) :
    eval x (braid 2 0) = -(x^4) - (x⁻¹)^4 ∧
    eval x (.leaf 1) = -(x^2) - (x⁻¹)^2 := by
  constructor
  · rw [four hx]
    unfold δ
    field_simp
    ring
  · simp [eval,δ]

/-- Coefficients of the symmetric two-term polynomial with radius r. -/
def terms (r i : ℤ) : ℤ := (if i = r then -1 else 0) + (if i = -r then -1 else 0)

def width (f : ℤ → ℤ) (n : ℤ) : Prop :=
  ∃ l u, f l ≠ 0 ∧ f u ≠ 0 ∧ (∀ i, f i ≠ 0 → l ≤ i ∧ i ≤ u) ∧ u-l = n

theorem shifted (r : ℤ) (hr : 0 < r) (s k : ℤ) (hs : s ≠ 0) :
    width (fun i => s * terms r (i-k)) (2*r) := by
  refine ⟨k-r,k+r,?_,?_,?_,by omega⟩
  · simp [terms,show -r ≠ r by omega,hs]
  · simp [terms,show r ≠ -r by omega,hs]
  · intro i hi
    simp only [terms] at hi
    split_ifs at hi <;> omega

/-- x.top.knots.hopf.solution s2. No signed monomial shift of the
unlink's coefficients gives the Hopf coefficients. -/
theorem spans (s k : ℤ) (hs : s ≠ 0) :
    width (terms 4) 8 ∧ width (fun i => s * terms 2 (i-k)) 4 ∧
      terms 4 ≠ (fun i => s * terms 2 (i-k)) := by
  have a : width (terms 4) 8 := by
    simpa using shifted 4 (by decide) 1 0 (by decide)
  have b := shifted 2 (by decide) s k hs
  refine ⟨a,b,?_⟩
  intro e
  rw [← e] at b
  obtain ⟨l,u,hl,hu,_,w⟩ := a
  obtain ⟨p,q,_,_,bound,v⟩ := b
  have := bound l hl
  have := bound u hu
  omega

end Arche.Lessons.Knots.Hopf
