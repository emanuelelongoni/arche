import Arche.Lessons.EllipticCurves.TwoTorsion

/-! The three intersections of a line with a short cubic, used by
Reduction.lean and Torsion.lean. -/
namespace Arche.Lessons.EllipticCurves.Line
open WeierstrassCurve Affine TwoTorsion
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}

omit [DecidableEq K] in
lemma negate {x y : K} (h : (E a b).Nonsingular x y) :
    ∃ H : (E a b).Nonsingular x (-y), -Point.some x y h = Point.some x (-y) H := by
  have H := (nonsingular_neg (W' := E a b) x y).mpr h
  have e : (E a b).negY x y = -y := by simp [negY,E]
  simp only [Point.neg_some, e]
  rw [e] at H
  exact ⟨H,trivial⟩

/-- Two points that are not opposite lie on a line `y=mx+k`; the third
intersection completes the sum to zero, and `m,k` satisfy Vieta's formulas. -/
theorem third {x y z w : K} (h : (E a b).Nonsingular x y)
    (k : (E a b).Nonsingular z w) (hn : ¬ (x=z ∧ y = -w)) :
    ∃ m c u v, ∃ H : (E a b).Nonsingular u v,
      Point.some x y h + Point.some z w k + Point.some u v H = 0 ∧
      y=m*x+c ∧ w=m*z+c ∧ v=m*u+c ∧
      x+z+u=m^2 ∧ x*z+x*u+z*u=a-2*m*c ∧ x*z*u=c^2-b ∧
      (x=z → y=w ∧ y ≠ 0 ∧ m*(2*y)=3*x^2+a) := by
  have f := eqn.mp h.1
  have g := eqn.mp k.1
  obtain ⟨H,e⟩ := chord h k hn
  set m := if x=z then (3*x^2+a)/(2*y) else (y-w)/(x-z) with hm
  have facts : w=m*z+(y-m*x) ∧
      m*(m*(x+z)+2*(y-m*x))=x^2+x*z+z^2+a ∧
      (x=z → y=w ∧ y ≠ 0 ∧ m*(2*y)=3*x^2+a) := by
    by_cases q : x=z
    · subst z
      have yw : y=w := by
        have : (y-w)*(y+w)=0 := by linear_combination f-g
        rcases mul_eq_zero.mp this with t|t
        · exact sub_eq_zero.mp t
        · exact (hn ⟨rfl,eq_neg_of_add_eq_zero_left t⟩).elim
      subst w
      have two : 2*y ≠ 0 := fun t => hn ⟨rfl,by linear_combination t⟩
      have me : m*(2*y)=3*x^2+a := by
        rw [hm, ite_eq_left rfl]; exact div_mul_cancel₀ _ two
      exact ⟨by ring, by linear_combination me, fun _ => ⟨rfl,right_ne_zero_of_mul two,me⟩⟩
    · have d : x-z ≠ 0 := sub_ne_zero.mpr q
      have me : m*(x-z)=y-w := by
        rw [hm, ite_eq_right q]; exact div_mul_cancel₀ _ d
      refine ⟨by linear_combination me, ?_, fun t => (q t).elim⟩
      apply mul_left_cancel₀ d
      linear_combination f-g+(m*(x+z)+2*(y-m*x)-(y-w))*me
  obtain ⟨wl,slope,tan⟩ := facts
  obtain ⟨H',e'⟩ := negate H
  refine ⟨m,y-m*x,m^2-x-z,_,H',?_,by ring,wl,by ring,by ring,?_,?_,tan⟩
  · rw [e,← e', add_neg_cancel]
  · linear_combination slope
  · linear_combination x*slope-f

end Arche.Lessons.EllipticCurves.Line
