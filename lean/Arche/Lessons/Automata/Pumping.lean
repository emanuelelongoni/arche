import Mathlib

namespace Arche.Lessons.Automata.Pumping

variable {A Q : Type} [Fintype Q]

def copies (y : List A) : ℕ → List A
  | 0 => []
  | k+1 => copies y k ++ y

/-- logic.automata.pumping.proof. Repeat the loop between equal prefix states. -/
theorem cert (D : DFA A Q) (w : List A) (hw : w ∈ D.accepts)
    (len : Fintype.card Q ≤ w.length) :
    ∃ x y z, w = x ++ y ++ z ∧ (x ++ y).length ≤ Fintype.card Q ∧
      y ≠ [] ∧ ∀ k, x ++ copies y k ++ z ∈ D.accepts := by
  let f : Fin (Fintype.card Q + 1) → Q := fun j => D.eval (w.take j.val)
  obtain ⟨i,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨j,l,lt,h⟩ : ∃ j l, j < l ∧ f j = f l := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,t,a,eq⟩
    · exact ⟨t,i,a,eq.symm⟩
  have jl : j.val < l.val := lt
  let x := w.take j.val
  let y := (w.take l.val).drop j.val
  let z := w.drop l.val
  have xy : x ++ y = w.take l.val := by
    simpa [List.take_take, min_eq_left jl.le, min_eq_right jl.le, x, y] using
      List.take_append_drop j.val (w.take l.val)
  have split : x ++ y ++ z = w := by rw [xy]; exact List.take_append_drop _ _
  refine ⟨x,y,z,split.symm, by rw [xy,List.length_take]; omega, ?_, ?_⟩
  · intro e
    have := congrArg List.length e
    simp [y] at this
    omega
  · have loop : D.evalFrom (D.eval x) y = D.eval x := by
      change D.eval x = D.eval (w.take l.val) at h
      rw [← xy, DFA.eval, DFA.evalFrom_of_append] at h
      exact h.symm
    have repeatLoop (k) : D.evalFrom (D.eval x) (copies y k) = D.eval x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [copies, DFA.evalFrom_of_append, ih, loop]
    intro k
    rw [← split, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append,
      DFA.evalFrom_of_append] at hw
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    unfold DFA.eval at loop repeatLoop
    rwa [repeatLoop, ← loop]

end Arche.Lessons.Automata.Pumping
