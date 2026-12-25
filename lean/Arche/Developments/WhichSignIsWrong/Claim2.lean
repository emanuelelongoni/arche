import Arche.Lessons.Heights.Loops

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim2

open Arche.Lessons.Heights Arche.Lessons.Heights.Basic

/-!
Certificate for the claim `m2` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"How many round trips must one test?".
-/

/-- The claim `m2`, for every graph, finite or not, connected or not. If the differences of any
heights `h` are subtracted from `d`, differences remain, and no sum along a closed walk changes. And
`d` and `d'` have the same sum along every closed walk if and only if `d' - d` comes from heights. -/
theorem certificate {V : Type*} (G : SimpleGraph V) {A : Type*} [AddCommGroup A]
    (d d' : V → V → A) (hd : IsDiff G d) (hd' : IsDiff G d') :
    (∀ h : V → A, IsDiff G (fun x y => d x y - (h y - h x)) ∧
      ∀ (x : V) (p : G.Walk x x), sum (fun x y => d x y - (h y - h x)) p = sum d p) ∧
    ((∀ (x : V) (p : G.Walk x x), sum d p = sum d' p) ↔
      FromHeights G fun x y => d' x y - d x y) := by
  refine ⟨fun h => ⟨fun x y e => ?_, fun x p => ?_⟩, fun H => ?_, fun H x p => ?_⟩
  · simp only [hd x y e]
    abel
  · rw [sum_sub, sum_of_heights (h := h) fun _ _ _ => rfl, sub_self, sub_zero]
  · refine Loops.step4 (fun x y e => ?_) fun x p => by rw [sum_sub, H x p, sub_self]
    simp only [hd x y e, hd' x y e]
    abel
  · have := Loops.closed H p
    rw [sum_sub, sub_eq_zero] at this
    exact this.symm

end Arche.Developments.WhichSignIsWrong.Claim2
