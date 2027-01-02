import Arche.Lessons.Automata.Halves

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.FirstHalf
open Arche.Lessons.Automata.Halves

private lemma run {α Q : Type} (M : DFA α Q) (u : List α) :
    u ∈ (machine M).accepts ↔ ∃ v : List α, v.length = u.length ∧ u ++ v ∈ M.accepts := by
  rw [DFA.mem_accepts, state]
  change (∃ v : List α, v.length = u.length ∧ M.evalFrom (M.eval u) v ∈ M.accept) ↔ _
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]

/-- While reading the first half, keep both the current state and the set of
states from which a continuation of exactly the current length can succeed. -/
theorem certificate {α : Type} {L : Language α} (h : L.IsRegular) :
    Language.IsRegular {u | ∃ v : List α, v.length = u.length ∧ u ++ v ∈ L} ∧
    ∀ {Q : Type} [Fintype Q] (M : DFA α Q), M.accepts = L →
      Nat.card (Q × Set Q) = Fintype.card Q * 2 ^ Fintype.card Q ∧
      ∀ u, (machine M).eval u =
        (M.eval u, {q | ∃ v : List α, v.length = u.length ∧ M.evalFrom q v ∈ M.accept}) ∧
        (u ∈ (machine M).accepts ↔ ∃ v : List α, v.length = u.length ∧ u ++ v ∈ L) := by
  classical
  constructor
  · obtain ⟨Q,hQ,M,rfl⟩ := h
    exact ⟨Q × Set Q,inferInstance,machine M,Language.ext (run M)⟩
  intro Q hQ M hM
  rw [← hM]
  refine ⟨?_,fun u => ⟨state M u,run M u⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_set]

end Arche.Lessons.Astra.ClaimsFiniteMemory1.FirstHalf
