import Arche.Lessons.Automata.Higman
import Arche.Lessons.Automata.Subwords

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.NoBad

open Arche.Lessons.Automata.Subwords Arche.Lessons.Automata

variable {α : Type}

/-- Waiting for the first letter uses one new state. -/
private lemma wait [DecidableEq α] {Q : Type} (a : α) (M : DFA α Q)
    (u : List α) (h : M.accepts = cone u) : (waitFor a M).accepts = cone (a :: u) := by
  let D := waitFor a M
  have rest (q : Q) (w : List α) : D.evalFrom (some q) w = some (M.evalFrom q w) := by
    induction w generalizing q with
    | nil => rfl
    | cons b w ih => exact ih (M.step q b)
  ext w
  change D.evalFrom none w ∈ D.accept ↔ List.Sublist (a :: u) w
  induction w with
  | nil => simp [D,waitFor]
  | cons b w ih =>
    rw [DFA.evalFrom_cons, List.cons_sublist_cons']
    by_cases hab : a = b
    · subst b
      rw [show D.step none a = some M.start by simp [D,waitFor], rest]
      have h' : (M.evalFrom M.start w ∈ M.accept) ↔ u.Sublist w := by
        change w ∈ M.accepts ↔ w ∈ cone u
        rw [h]
      have weaken : List.Sublist (a :: u) w → List.Sublist u w :=
        fun e => (List.sublist_cons_self _ _).trans e
      simp [D,waitFor,h',or_iff_right_of_imp weaken]
    · rw [show D.step none b = none by simp [D,waitFor,hab],ih]
      simp [hab]

private lemma size (u : List α) :
    ∃ Q : Type, ∃ _ : Fintype Q, ∃ D : DFA α Q,
      Fintype.card Q = u.length + 1 ∧ D.accepts = cone u := by
  classical
  induction u with
  | nil =>
    refine ⟨Unit,inferInstance,⟨fun _ _ => (),(),Set.univ⟩,by simp,?_⟩
    exact Language.ext (fun v => iff_of_true trivial (List.nil_sublist _))
  | cons a u ih =>
    obtain ⟨Q,hQ,D,n,e⟩ := ih
    exact ⟨Option Q,inferInstance,waitFor a D,by simp [n],wait a D u e⟩

/-- Higman's good pair, a finite family of minimal words from the language
covering it, and recognition of the upward closure by finite disjunction. -/
theorem certificate [Finite α] :
    (∀ f : ℕ → List α, ∃ i j, i < j ∧ (f i).Sublist (f j)) ∧
    (∀ u : List α, ∃ Q : Type, ∃ _ : Fintype Q, ∃ D : DFA α Q,
      Fintype.card Q = u.length + 1 ∧ D.accepts = cone u) ∧
    ∀ L : Language α, ∃ S : Set (List α), S.Finite ∧
      (∀ u ∈ S, u ∈ L ∧ ∀ v ∈ L, List.Sublist v u → v = u) ∧
      (∀ v ∈ L, ∃ u ∈ S, List.Sublist u v) ∧
      (∀ w, (∃ v ∈ L, List.Sublist v w) ↔ ∃ u ∈ S, List.Sublist u w) ∧
      Language.IsRegular {w | ∃ v ∈ L, List.Sublist v w} := by
  refine ⟨Higman.good,size,fun L => ?_⟩
  have fin : (minima L).Finite := Higman.higman.2 {w | w ∈ L}
  have eq (w : List α) : (∃ v ∈ L, List.Sublist v w) ↔ ∃ u ∈ minima L, List.Sublist u w := by
    constructor
    · rintro ⟨v,hv,sub⟩
      obtain ⟨u,hu,le⟩ := below v hv
      exact ⟨u,hu,le.trans sub⟩
    · rintro ⟨u,hu,sub⟩
      exact ⟨u,hu.1,sub⟩
  refine ⟨minima L,fin,fun _ h => h,fun v hv => below v hv,eq,?_⟩
  have e : ({w | ∃ v ∈ L, List.Sublist v w} : Language α) = cones (minima L) :=
    Language.ext eq
  rw [e]
  exact unionRegular fin

end Arche.Lessons.Astra.ClaimsFiniteMemory1.NoBad
