import Mathlib

namespace Arche.Lessons.Automata.DoubleReversal

variable {A Q : Type} (M : NFA A Q)

abbrev Reach := Set.range M.toDFA.eval

def trim : DFA A (Reach M) where
  start := ⟨_,[],rfl⟩
  step s a := ⟨M.stepSet s.val a,by
    obtain ⟨w,h⟩ := s.property
    exact ⟨w ++ [a],by rw [DFA.eval_append_singleton,h]; rfl⟩⟩
  accept := {s | s.val ∈ M.toDFA.accept}

lemma traceRun (s : Reach M) (w : List A) :
    ((trim M).evalFrom s w).val = M.evalFrom s.val w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih ((trim M).step s a)

lemma reachable : Function.Surjective (trim M).eval := by
  rintro ⟨S,w,rfl⟩
  exact ⟨w,Subtype.ext (traceRun M _ w)⟩

lemma accepts : (trim M).accepts = M.accepts := by
  apply Language.ext
  intro w
  change (∃ q ∈ ((trim M).evalFrom (trim M).start w).val, q ∈ M.accept) ↔ _
  rw [traceRun,NFA.mem_accepts]
  exact ⟨fun ⟨q,h,g⟩ => ⟨q,g,h⟩,fun ⟨q,h,g⟩ => ⟨q,g,h⟩⟩

variable (B : DFA A Q)

lemma backwards (S : Set Q) (w : List A) (q : Q) :
    q ∈ B.toNFA.reverse.evalFrom S w ↔ B.evalFrom q w.reverse ∈ S := by
  induction w using List.reverseRecOn generalizing q with
  | nil => rfl
  | append_singleton w a ih =>
    rw [NFA.evalFrom_append,NFA.evalFrom_singleton,NFA.mem_stepSet,
      List.reverse_append,List.reverse_singleton,List.singleton_append,DFA.evalFrom_cons]
    change (∃ p ∈ _, p = B.step q a) ↔ _
    simpa only [exists_eq_right] using ih (B.step q a)

abbrev dual := trim B.toNFA.reverse

lemma test (s : Reach B.toNFA.reverse) (w : List A) :
    w ∈ (dual B).acceptsFrom s ↔ B.eval w.reverse ∈ s.val := by
  change (∃ p ∈ ((dual B).evalFrom s w).val, p = B.start) ↔ _
  rw [exists_eq_right,traceRun,backwards]
  rfl

lemma distinguish (reach : Function.Surjective B.eval) :
    Function.Injective (dual B).acceptsFrom := by
  intro s t e
  apply Subtype.ext
  ext q
  obtain ⟨w,rfl⟩ := reach q
  simpa only [List.reverse_reverse] using
    ((test B s w.reverse).symm.trans (by rw [e]; simpa only [List.reverse_reverse] using test B t w.reverse))

lemma minimal [Finite Q] (reach : Function.Surjective B.eval)
    {P : Type} [Finite P] (D : DFA A P) (eq : D.accepts = (dual B).accepts) :
    Nat.card (Reach B.toNFA.reverse) ≤ Nat.card P := by
  let u := Function.surjInv (reachable B.toNFA.reverse)
  have run (s) : (dual B).eval (u s) = s :=
    Function.surjInv_eq (reachable B.toNFA.reverse) s
  apply Nat.card_le_card_of_injective (fun s => D.eval (u s))
  intro s t h
  change D.eval (u s) = D.eval (u t) at h
  apply distinguish B reach
  apply Language.ext
  intro v
  have E (r) : v ∈ (dual B).acceptsFrom r ↔ D.evalFrom (D.eval (u r)) v ∈ D.accept := by
    change _ ↔ D.evalFrom (D.evalFrom D.start _) _ ∈ _
    rw [← DFA.evalFrom_of_append]
    change _ ↔ u r ++ v ∈ D.accepts
    rw [eq,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append]
    change _ ↔ (dual B).evalFrom ((dual B).eval (u r)) v ∈ _
    rw [run]; rfl
  rw [E,E,h]

/-- logic.automata.double-reversal.proof. Reverse and determinise twice,
keeping just the reachable subsets after each reversal. -/
theorem cert [Finite Q] :
    (dual (trim M.reverse)).accepts = M.accepts ∧
    ∀ (P : Type) [Finite P] (D : DFA A P), D.accepts = M.accepts →
      Nat.card (Reach (trim M.reverse).toNFA.reverse) ≤ Nat.card P := by
  have eq : (dual (trim M.reverse)).accepts = M.accepts := by
    apply Language.ext
    intro w
    rw [dual,accepts,NFA.mem_accepts_reverse,DFA.toNFA_correct,accepts,
      NFA.mem_accepts_reverse,List.reverse_reverse]
  exact ⟨eq,fun _ _ D h => minimal _ (reachable M.reverse) D (h.trans eq.symm)⟩

end Arche.Lessons.Automata.DoubleReversal
