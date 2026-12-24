import Mathlib

namespace Arche.Lessons.Automata.FalseSameSize

open List

def kth (k : ℕ) : Language Bool := {w | w.reverse[k-1]? = some true}

def guess (k : ℕ) : NFA Bool (Fin (k+1)) where
  start := {0}
  accept := {Fin.last k}
  step p a := {q | (p.val = 0 ∧ q.val = 0) ∨
    (q.val = p.val + 1 ∧ (p.val = 0 → a = true))}

lemma active (k) (w : List Bool) (q : Fin (k+1)) :
    q ∈ (guess k).eval w ↔ q.val = 0 ∨ w.reverse[q.val-1]? = some true := by
  induction w using List.reverseRecOn generalizing q with
  | nil => simp [guess, NFA.eval]
  | append_singleton w a ih =>
    rw [NFA.eval_append_singleton,NFA.mem_stepSet,reverse_append,reverse_singleton]
    constructor
    · rintro ⟨p,h,(⟨_,e⟩|⟨e,g⟩)⟩
      · exact Or.inl e
      right
      rw [e,Nat.add_sub_cancel]
      rcases (ih p).mp h with z|s
      · rw [z,g z]; rfl
      · by_cases z : p.val = 0
        · rw [z,g z]; rfl
        rw [show p.val = p.val-1+1 by omega]
        exact s
    · intro h
      by_cases z : q.val = 0
      · exact ⟨0,(ih _).mpr (.inl rfl),.inl ⟨rfl,z⟩⟩
      let p : Fin (k+1) := ⟨q.val-1,by omega⟩
      have e : q.val = p.val+1 := by simp [p]; omega
      have s := h.resolve_left z
      rw [e,Nat.add_sub_cancel] at s
      refine ⟨p,(ih _).mpr ?_,.inr ⟨e,?_⟩⟩
      · by_cases t : p.val = 0
        · exact .inl t
        rw [show p.val = p.val-1+1 by omega] at s
        exact .inr s
      · intro t
        simpa [t] using s

lemma recognizes (k) (hk : 1 ≤ k) : (guess k).accepts = kth k := by
  apply Language.ext
  intro w
  change (∃ q ∈ ({Fin.last k} : Set _), q ∈ (guess k).eval w) ↔ _
  simp only [Set.mem_singleton_iff,exists_eq_left,active,Fin.val_last]
  exact or_iff_right (by omega)

def word {k : ℕ} (u : Fin k → Bool) := ofFn u

lemma probe {k} (u : Fin k → Bool) (j : Fin k) :
    word u ++ replicate j.val false ∈ kth k ↔ u j = true := by
  let w := word u ++ replicate j.val false
  have len : w.length = k+j.val := by simp [w,word]
  change w.reverse[k-1]? = some true ↔ _
  rw [getElem?_eq_getElem (by simp [len]; omega), getElem_reverse]
  simp only [Option.some.injEq]
  simp only [show w.length - 1 - (k-1) = j.val by omega]
  simp [w,word,getElem_append_left]

lemma bound {k} {Q : Type} [Fintype Q] (D : DFA Bool Q) (h : D.accepts = kth k) :
    2^k ≤ Fintype.card Q := by
  have inj : Function.Injective (fun u : Fin k → Bool => D.eval (word u)) := by
    intro u v e
    funext j
    have t : u j = true ↔ v j = true := by
      rw [← probe,← probe,← h,DFA.mem_accepts,DFA.mem_accepts]
      change D.eval (word u) = D.eval (word v) at e
      unfold DFA.eval at *
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,e]
    cases hu : u j <;> cases hv : v j <;> simp_all
  simpa using Fintype.card_le_of_injective _ inj

lemma growth (c : ℕ) : c*(2*c+2+1) < 2^(2*c+2) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [show 2*(c+1)+2 = 2*c+2+2 by omega, pow_add]
    by_cases h : c = 0
    · subst c; decide
    nlinarith [show 1 ≤ c by omega]

/-- logic.automata.false-same-size.witness. The k+1 state family beats each
linear bound, with two to the k distinguishable prefixes. -/
theorem family (c : ℕ) : ∃ k ≥ 1, (guess k).accepts = kth k ∧
    c*(k+1) < 2^k ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (guess k).accepts → 2^k ≤ Fintype.card Q := by
  let k := 2*c+2
  have hk : 1 ≤ k := by unfold k; omega
  exact ⟨k,hk,recognizes k hk,growth c,fun _ _ D h => bound D (h.trans (recognizes k hk))⟩

/-- logic.automata.false-same-size.witness. No real constant bounds
the deterministic state count by a linear multiple of the NFA size. -/
theorem cert (c : ℝ) : ∃ k ≥ 1, (guess k).accepts = kth k ∧
    Fintype.card (Fin (k+1)) = k+1 ∧ c*(k+1) < (2:ℝ)^k ∧
    ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (guess k).accepts → 2^k ≤ Fintype.card Q := by
  obtain ⟨d,hd⟩ := exists_nat_gt c
  obtain ⟨k,hk,h,g,b⟩ := family d
  refine ⟨k,hk,h,Fintype.card_fin _,?_,b⟩
  have t : (d : ℝ)*((k : ℝ)+1) < 2^k := by exact_mod_cast g
  exact lt_trans (mul_lt_mul_of_pos_right hd (by positivity)) t

end Arche.Lessons.Automata.FalseSameSize
