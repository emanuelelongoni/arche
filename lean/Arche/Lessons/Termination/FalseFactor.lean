import Arche.Lessons.Automata.Higman

namespace Arche.Lessons.Termination.FalseFactor

/-- `u` occurs in `v` as a connected piece: `v = p u q`. -/
def Factor {S : Type} (u v : List S) : Prop := ∃ p q, v = p ++ u ++ q

/-- The claim for one alphabet: a quasi-order for which every sequence of words is good. -/
def Claim (S : Type) : Prop :=
  (∀ u : List S, Factor u u) ∧ (∀ u v w : List S, Factor u v → Factor v w → Factor u w) ∧
    ∀ w : ℕ → List S, ∃ i j, i < j ∧ Factor (w i) (w j)

inductive Letter
  | a
  | b
  deriving DecidableEq, Fintype

open Letter

/-- The word `b aⁿ b`. -/
def word (n : ℕ) : List Letter := b :: (List.replicate n a ++ [b])

lemma count_b (n : ℕ) : (word n).count b = 2 := by
  simp [word, List.count_replicate]

lemma word_injective : Function.Injective word := by
  intro m n h
  have := congrArg List.length h
  simpa [word] using this

/-- Different words of the family do not contain each other. -/
lemma not_factor {m n : ℕ} (hmn : m ≠ n) : ¬ Factor (word m) (word n) := by
  rintro ⟨p, q, h⟩
  -- Both words have two letters `b`, so none is left for `p` and `q`.
  have count := congrArg (List.count b) h
  rw [List.count_append, List.count_append, count_b, count_b] at count
  have hp : b ∉ p := List.count_eq_zero.mp (by omega)
  have hq : b ∉ q := List.count_eq_zero.mp (by omega)
  -- The word begins with `b`, so `p` is empty.
  have p0 : p = [] := by
    cases p with
    | nil => rfl
    | cons x p =>
      have : b = x := (List.cons.inj h).1
      exact (hp (this ▸ List.mem_cons_self)).elim
  -- The word ends with `b`, so `q` is empty.
  have q0 : q = [] := by
    rcases List.eq_nil_or_concat q with rfl | ⟨q, x, rfl⟩
    · rfl
    · have e : (b :: List.replicate n a) ++ [b] = (p ++ word m ++ q) ++ [x] := by
        simpa [word] using h
      have : b = x := List.singleton_inj.mp (List.append_inj_right' e rfl)
      exact (hq (by simp [this])).elim
  subst p0 q0
  exact hmn (word_injective (by simpa using h.symm))

/-- logic.termination.false-factor.witness. The sequence `b aⁿ b`, `n ≥ 1`, is bad, so the claim
is false for two letters and hence as a claim about all finite alphabets. In every sequence of
words over a finite alphabet some word arises from a later one by deleting letters, and here the
first word arises so from the second. -/
theorem witness :
    (∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → ¬ Factor (word m) (word n)) ∧
    (¬ ∃ i j, i < j ∧ Factor (word (i + 1)) (word (j + 1))) ∧
    ¬ Claim Letter ∧
    (¬ ∀ (S : Type) [Finite S], Claim S) ∧
    (∀ (S : Type) [Finite S] (w : ℕ → List S), ∃ i j, i < j ∧ (w i).Sublist (w j)) ∧
    (word 1).Sublist (word 2) := by
  have bad : ¬ ∃ i j, i < j ∧ Factor (word (i + 1)) (word (j + 1)) := by
    rintro ⟨i, j, hij, h⟩
    exact not_factor (by omega) h
  have two : ¬ Claim Letter := fun h => bad (h.2.2 fun i => word (i + 1))
  exact ⟨fun _ _ _ _ => not_factor, bad, two, fun h => two (h Letter),
    fun _ _ w => Automata.Higman.higman.1 w, by decide⟩

end Arche.Lessons.Termination.FalseFactor
