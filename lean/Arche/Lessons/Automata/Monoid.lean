import Mathlib

namespace Arche.Lessons.Automata.Monoid

variable {A : Type}

/-- logic.automata.monoid.proof. Word homomorphisms written with their two laws. -/
theorem cert (L : Language A) :
    L.IsRegular ↔ ∃ M : Type, ∃ _ : Monoid M, Finite M ∧
      ∃ (h : List A → M) (P : Set M), h [] = 1 ∧
        (∀ u v, h (u ++ v) = h u * h v) ∧ ∀ u, u ∈ L ↔ h u ∈ P := by
  constructor
  · rintro ⟨Q,inst,D,rfl⟩
    let M := (Function.End Q)ᵐᵒᵖ
    let h : List A → M := fun w => MulOpposite.op (fun q => D.evalFrom q w)
    refine ⟨M, inferInstance, @Finite.of_injective M (Q → Q) _ (fun f : M => (f.unop : Q → Q)) MulOpposite.unop_injective, h, {f | f.unop D.start ∈ D.accept},
      rfl, ?_, fun _ => Iff.rfl⟩
    intro u v
    apply MulOpposite.unop_injective
    funext q
    exact D.evalFrom_of_append q u v
  · rintro ⟨M,inst,fin,h,P,e,m,recog⟩
    let D : DFA A M := ⟨fun q a => q * h [a], 1, P⟩
    have run (w : List A) : D.eval w = h w := by
      induction w using List.reverseRecOn with
      | nil => exact e.symm
      | append_singleton w a ih => rw [DFA.eval_append_singleton, ih, m]
    refine ⟨M, Fintype.ofFinite M, D, Language.ext fun w => ?_⟩
    rw [DFA.mem_accepts, run, recog]

end Arche.Lessons.Automata.Monoid
