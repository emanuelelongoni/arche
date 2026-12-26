import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Maps

abbrev Plane := ℝ × ℝ

/-- All outputs lie on the line through (a,b), and the residual is
orthogonal to its direction. Thus they are its orthogonal projections. -/
def Projects (P : Plane → Plane) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x y : ℝ,
    (∃ t : ℝ, P (x,y) = (t*a,t*b)) ∧
    (x - (P (x,y)).1)*a + (y - (P (x,y)).2)*b = 0

theorem certificate :
    Projects (fun p => (p.1,0)) ∧
    Projects (fun p => ((p.1+p.2)/2,(p.1+p.2)/2)) ∧
    ¬ Projects (fun p => (p.1,p.1)) ∧
    ¬ Projects (fun p => (p.2,p.1)) ∧
    (∀ x y : ℝ, x-(x+y)/2 = (x-y)/2 ∧ y-(x+y)/2 = -(x-y)/2) ∧
    (∀ x y : ℝ, (x-x)*1+(y-x)*1 = y-x) ∧
    (∀ p : Plane, p.swap.swap = p) ∧
    (∃ p : Plane, p.swap.swap ≠ p.swap) := by
  refine ⟨⟨1,0,Or.inl one_ne_zero,fun x y => ⟨⟨x,by simp⟩,by simp⟩⟩,
    ⟨1,1,Or.inl one_ne_zero,fun x y =>
      ⟨⟨(x+y)/2,by simp⟩,by dsimp; ring⟩⟩, ?_, ?_,
    fun x y => by constructor <;> ring, fun x y => by ring,
    fun p => by simp, ⟨(1,0),by simp⟩⟩
  · rintro ⟨a,b,_,h⟩
    have hb := (h 0 1).2
    obtain ⟨t,ht⟩ := (h 1 0).1
    simp at hb
    simp [hb] at ht
  · rintro ⟨a,b,hn,h⟩
    have ha := (h 1 0).2
    obtain ⟨t,ht⟩ := (h 1 0).1
    simp at ha ht
    rcases ht.1 with h0 | h0
    · simp [h0] at ht
    · simp [h0] at ha
      simp [ha] at ht

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Maps
