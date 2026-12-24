import Mathlib

namespace Arche.Lessons.Automata.Halves

variable {α Q : Type} (M : DFA α Q)

def possible (n : ℕ) : Set Q :=
  {q | ∃ v : List α, v.length = n ∧ M.evalFrom q v ∈ M.accept}

def pre (S : Set Q) : Set Q := {q | ∃ b, M.step q b ∈ S}

lemma zero : possible M 0 = M.accept := by
  ext q
  simp [possible, DFA.evalFrom_nil]

lemma succ (n : ℕ) : possible M (n+1) = pre M (possible M n) := by
  ext q
  constructor
  · rintro ⟨_ | ⟨b,v⟩, h, ha⟩
    · simp at h
    exact ⟨b,v,Nat.succ.inj h,ha⟩
  · rintro ⟨b,v,h,ha⟩
    exact ⟨b :: v,by simp [h],ha⟩

def machine : DFA α (Q × Set Q) where
  start := (M.start,M.accept)
  step p a := (M.step p.1 a, pre M p.2)
  accept := {p | p.1 ∈ p.2}

lemma state (u : List α) :
    (machine M).eval u = (M.eval u, possible M u.length) := by
  induction u using List.reverseRecOn with
  | nil => rw [List.length_nil, zero]; rfl
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih, DFA.eval_append_singleton,
      List.length_append, List.length_singleton, succ]
    rfl

/-- x.logic.automata.halves.solution -/
theorem halves {L : Language α} (h : L.IsRegular) :
    Language.IsRegular {u | ∃ v : List α, v.length = u.length ∧ u ++ v ∈ L} := by
  classical
  obtain ⟨Q, hQ, M, rfl⟩ := h
  refine ⟨Q × Set Q, inferInstance, machine M, ?_⟩
  ext u
  rw [DFA.mem_accepts, state]
  change (∃ v : List α, v.length = u.length ∧ M.evalFrom (M.eval u) v ∈ M.accept) ↔
    ∃ v : List α, v.length = u.length ∧ u ++ v ∈ M.accepts
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]

end Arche.Lessons.Automata.Halves
