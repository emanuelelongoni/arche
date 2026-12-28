import Mathlib.Computability.DFA
import Mathlib.SetTheory.Cardinal.Finite

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Undo

universe u v w

variable {α : Type u} {X : Type v} (move : α → Equiv.Perm X) (start : X)

def run (x : X) (u : List α) : X := u.foldl (fun p a => move a p) x

def back : Language α := {u | run move start u = start}

private theorem append (x : X) (u v : List α) :
    run move x (u ++ v) = run move (run move x u) v := List.foldl_append

private theorem reversible (undo : ∀ a, ∃ v, ∀ x, run move (move a x) v = x)
    (u : List α) : ∃ v, ∀ x, run move (run move x u) v = x := by
  induction u with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons a u ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨z, hz⟩ := undo a
    refine ⟨v ++ z, fun x => ?_⟩
    change run move (run move (move a x) u) (v ++ z) = x
    rw [append, hv, hz]

private theorem injective (v : List α) : Function.Injective (fun x => run move x v) := by
  induction v with
  | nil => exact Function.injective_id
  | cons a v ih => exact ih.comp (move a).injective

private theorem lower (undo : ∀ a, ∃ v, ∀ x, run move (move a x) v = x)
    {σ : Type w} (M : DFA α σ) (h : M.accepts = back move start) :
    ∃ f : Set.range (run move start) → σ, Function.Injective f := by
  choose word hw using (fun p : Set.range (run move start) =>
    show ∃ u, run move start u = p.val from p.property)
  refine ⟨fun p => M.eval (word p), ?_⟩
  intro p q eq
  obtain ⟨v, hv⟩ := reversible move undo (word p)
  have yes : word p ++ v ∈ M.accepts := by
    rw [h]
    change run move start (word p ++ v) = start
    rw [append, hv]
  have yes' : word q ++ v ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at yes ⊢
    change M.evalFrom (M.eval (word q)) v ∈ M.accept
    change M.eval (word p) = M.eval (word q) at eq
    rw [← eq]
    exact yes
  rw [h] at yes'
  change run move start (word q ++ v) = start at yes'
  rw [append] at yes'
  apply Subtype.ext
  rw [← hw p, ← hw q]
  exact injective move v ((hv start).trans yes'.symm)

private theorem upper :
    ∃ M : DFA α (Set.range (run move start)), M.accepts = back move start := by
  let M : DFA α (Set.range (run move start)) := {
    start := ⟨start, [], rfl⟩
    step := fun p a => ⟨move a p.val, by
      obtain ⟨u, hu⟩ := p.property
      refine ⟨u ++ [a], ?_⟩
      rw [append, hu]
      rfl⟩
    accept := {p | p.val = start} }
  have follows (p : Set.range (run move start)) (u : List α) :
      (M.evalFrom p u).val = run move p.val u := by
    induction u generalizing p with
    | nil => rfl
    | cons a u ih => exact ih (M.step p a)
  refine ⟨M, ?_⟩
  ext u
  change (M.evalFrom M.start u).val = start ↔ run move start u = start
  rw [follows]

theorem certificate (undo : ∀ a, ∃ v, ∀ x, run move (move a x) v = x) :
    ((back move start).IsRegular ↔ (Set.range (run move start)).Finite) ∧
    (∃ M : DFA α (Set.range (run move start)), M.accepts = back move start) ∧
    ∀ (σ : Type w) [Finite σ] (M : DFA α σ), M.accepts = back move start →
      Nat.card (Set.range (run move start)) ≤ Nat.card σ := by
  refine ⟨⟨?_, ?_⟩, upper move start, ?_⟩
  · rintro ⟨σ, inst, M, h⟩
    obtain ⟨f, hf⟩ := lower move start undo M h
    exact Finite.of_injective f hf
  · intro h
    exact Language.isRegular_iff.mpr ⟨_, h.fintype, upper move start⟩
  · intro σ inst M h
    obtain ⟨f, hf⟩ := lower move start undo M h
    exact Nat.card_le_card_of_injective f hf

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Undo
