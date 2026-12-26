import Arche.Lessons.GroupProofs.FreeWords2.Shared
import Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Uniqueness of the reduced form: a word is a walk in the tree of reduced words, and a
cancellation is a step out and back. The file defines the graph and the step along an edge; that the
graph is a tree is not used here. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.WalkInTree

open FreeGroup FreeWords1.Shared FreeWords1.ReducedProduct Shared

variable {X : Type*}

/-- There is an edge between `r` and `s` that reads `y` when traversed from `r` to `s`: either
`s = r y`, or `r = s y⁻¹`. -/
def Reads (r : ReducedWord X) (y : X × Bool) (s : ReducedWord X) : Prop :=
  s.1 = r.1 ++ [y] ∨ r.1 = s.1 ++ [bar y]

/-- The graph of reduced words: two of them are joined when one is obtained from the other by adding
one letter at the right-hand end. -/
def graph (X : Type*) : SimpleGraph (ReducedWord X) where
  Adj r s := (∃ y, s.1 = r.1 ++ [y]) ∨ ∃ y, r.1 = s.1 ++ [y]
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro r (⟨y, h⟩ | ⟨y, h⟩) <;> simpa using congrArg List.length h⟩

theorem adj_iff {r s : ReducedWord X} : (graph X).Adj r s ↔ ∃ y, Reads r y s := by
  constructor
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · exact ⟨y, .inl h⟩
    · exact ⟨bar y, .inr (by rw [bar_bar, h])⟩
  · rintro ⟨y, h | h⟩
    · exact .inl ⟨y, h⟩
    · exact .inr ⟨_, h⟩

theorem isReduced_concat {r : List (X × Bool)} {y : X × Bool} :
    IsReduced (r ++ [y]) ↔ IsReduced r ∧ r.getLast? ≠ some (bar y) := by
  rw [isReduced_append]
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', IsReduced.singleton,
    true_and]
  refine and_congr_right fun _ => ⟨fun h e => h _ e (bar_bar y).symm, fun h a ha e => h ?_⟩
  rw [ha, e, bar_bar]

open Classical in
/-- The word `r · y`: it is `r'` if `r = r' y⁻¹`, and `r y` otherwise. -/
noncomputable def move (r : ReducedWord X) (y : X × Bool) : ReducedWord X :=
  if h : r.1.getLast? = some (bar y) then ⟨r.1.dropLast, r.2.infix (List.dropLast_prefix _).isInfix⟩
  else ⟨r.1 ++ [y], isReduced_concat.mpr ⟨r.2, h⟩⟩

theorem move_cancel {r r' : ReducedWord X} {y : X × Bool} (h : r.1 = r'.1 ++ [bar y]) :
    move r y = r' := by
  have h' : r.1.getLast? = some (bar y) := by rw [h, List.getLast?_concat]
  exact (dite_eq_left h').trans (Subtype.ext (by simp [h]))

theorem move_append {r : ReducedWord X} {y : X × Bool} (h : r.1.getLast? ≠ some (bar y)) :
    (move r y).1 = r.1 ++ [y] :=
  congrArg Subtype.val (dite_eq_right h)

/-- `r · y` is joined to `r` by an edge that reads `y` from `r`. -/
theorem reads_move (r : ReducedWord X) (y : X × Bool) : Reads r y (move r y) := by
  by_cases h : r.1.getLast? = some (bar y)
  · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp h
    have red := r.2
    rw [ht, isReduced_concat] at red
    rw [move_cancel (r' := ⟨t, red.1⟩) ht]
    exact .inr ht
  · exact .inl (move_append h)

/-- Going out and coming back. -/
theorem move_move (r : ReducedWord X) (y : X × Bool) : move (move r y) (bar y) = r := by
  by_cases h : r.1.getLast? = some (bar y)
  · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp h
    have red := r.2
    rw [ht, isReduced_concat] at red
    rw [move_cancel (r' := ⟨t, red.1⟩) ht]
    exact Subtype.ext ((move_append red.2).trans ht.symm)
  · exact move_cancel (by rw [move_append h, bar_bar])

/-- The end `E(w)` of the walk of `w`, which starts at the empty word. -/
noncomputable def walkEnd (w : List (X × Bool)) : ReducedWord X := w.foldl move eps

theorem walkEnd_concat (w : List (X × Bool)) (y : X × Bool) :
    walkEnd (w ++ [y]) = move (walkEnd w) y := by simp [walkEnd]

/-- The walk of a reduced word goes straight out to the word. -/
theorem walkEnd_reduced (w : List (X × Bool)) (h : IsReduced w) : (walkEnd w).1 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton p y ih =>
    obtain ⟨hp, ne⟩ := isReduced_concat.mp h
    have e := ih hp
    rw [walkEnd_concat, move_append (by rwa [e]), e]

/-- Deleting an inverse pair cuts a step out and back from the walk. -/
theorem walkEnd_step {w v : List (X × Bool)} (h : Red.Step w v) : walkEnd w = walkEnd v := by
  obtain ⟨p, y, q, rfl, rfl⟩ := step_iff.mp h
  simp only [walkEnd, List.foldl_append, List.foldl_cons, move_move]

theorem walkEnd_red {w v : List (X × Bool)} (h : Red w v) : walkEnd w = walkEnd v := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (walkEnd_step s)

/-- The walk of `w` as a walk in the graph; it has one step for each letter. -/
theorem exists_walk (w : List (X × Bool)) :
    ∃ p : (graph X).Walk eps (walkEnd w), p.length = w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl⟩
  | append_singleton w y ih =>
    obtain ⟨p, hp⟩ := ih
    rw [walkEnd_concat]
    exact ⟨p.concat (adj_iff.mpr ⟨y, reads_move _ y⟩), by simp [hp]⟩

/-- `grp.free.reduced-words.proof-walk-in-the-tree`: every word reduces to exactly one reduced word.
The second part says how it is found: every word `w` has a walk in the graph from the empty word, with
one step for each letter, and its end is the reduced form of `w`. -/
theorem unique_by_walk : UniqueReducedForm X ∧
    ∀ w : List (X × Bool), Red w (walkEnd w).1 ∧
      ∃ p : (graph X).Walk eps (walkEnd w), p.length = w.length := by
  have key : ∀ w μ : List (X × Bool), Red w μ → IsReduced μ → μ = (walkEnd w).1 :=
    fun w μ h r => by rw [walkEnd_red h, walkEnd_reduced μ r]
  refine ⟨.of_atMostOne ReductionOrder.exists_reduced fun w μ₁ μ₂ h₁ h₂ r₁ r₂ =>
    (key w μ₁ h₁ r₁).trans (key w μ₂ h₂ r₂).symm, fun w => ⟨?_, exists_walk w⟩⟩
  obtain ⟨μ, h, r⟩ := ReductionOrder.exists_reduced w
  rwa [← key w μ h r]

end Arche.Lessons.GroupProofs.FreeWords2.WalkInTree
