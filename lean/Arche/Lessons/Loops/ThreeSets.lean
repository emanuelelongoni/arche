import Mathlib
import Arche.Lessons.Loops.BorsukUlam
noncomputable section
namespace Arche.Lessons.Loops.ThreeSets
open BorsukUlam Metric
open scoped Classical

private lemma distanceFn (A : Set S) (h : IsClosed A) :
    ∃ d : S → ℝ, Continuous d ∧ ∀ x, x ∈ A ↔ d x = 0 := by
  by_cases ha : A.Nonempty
  · exact ⟨_, continuous_infDist_pt A, fun _ => h.mem_iff_infDist_zero ha⟩
  · exact ⟨fun _ => 1, continuous_const, by simp [Set.not_nonempty_iff_eq_empty.mp ha]⟩

/-- x.top.loops.three-sets.solution -/
theorem three (A B D : Set S) (ha : IsClosed A) (hb : IsClosed B) (_hd : IsClosed D)
    (cover : A ∪ B ∪ D = Set.univ) :
    ∃ x, (x ∈ A ∧ opp x ∈ A) ∨ (x ∈ B ∧ opp x ∈ B) ∨ (x ∈ D ∧ opp x ∈ D) := by
  obtain ⟨a,ca,za⟩ := distanceFn A ha
  obtain ⟨b,cb,zb⟩ := distanceFn B hb
  obtain ⟨x,h⟩ := antipodes (fun x => ⟨a x,b x⟩) (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
  have ea : a x = a (opp x) := congrArg Complex.re h
  have eb : b x = b (opp x) := congrArg Complex.im h
  have all (y : S) : (y ∈ A ∨ y ∈ B) ∨ y ∈ D :=
    show y ∈ A ∪ B ∪ D by rw [cover]; trivial
  refine ⟨x, ?_⟩
  have hx := all x
  have hy := all (opp x)
  simp only [za, zb, ← ea, ← eb] at hx hy ⊢
  tauto
end Arche.Lessons.Loops.ThreeSets
