import Mathlib.Computability.NFA
import Mathlib.Tactic

namespace Arche.Lessons.Next.N13Memory.FalseExchange

/-- Exchange the accepting and the other states of a nondeterministic automaton. -/
def exchange {A Q : Type*} (N : NFA A Q) : NFA A Q where
  step := N.step
  start := N.start
  accept := N.acceptᶜ

/-- The automaton of the witness: the letter `a` is `()`, the state `p` is `false`, the state `q` is
`true`; the arrows are `p → p` and `p → q`. -/
def guess : NFA Unit Bool where
  step s _ := {_t | s = false}
  start := {false}
  accept := {true}

/-- The paths from `p` with a given word: every word leads back to `p`. -/
lemma to_p (w : List Unit) : Nonempty (guess.Path false false w) := by
  induction w with
  | nil => exact ⟨.nil _⟩
  | cons a w ih => exact ih.map fun t => .cons false _ _ a w rfl t

/-- Every nonempty word also leads from `p` to `q`. -/
lemma to_q (n : ℕ) : Nonempty (guess.Path false true (List.replicate (n + 1) ())) := by
  induction n with
  | zero => exact ⟨.cons true _ _ () [] rfl (.nil _)⟩
  | succ n ih => exact ih.map fun t => .cons false _ _ () _ rfl t

/-- A path of an automaton is a path after the exchange, and conversely. -/
lemma same_paths {A Q : Type*} (N : NFA A Q) (s t : Q) (w : List A) :
    Nonempty ((exchange N).Path s t w) ↔ Nonempty (N.Path s t w) := by
  rw [← NFA.mem_evalFrom_iff_nonempty_path, ← NFA.mem_evalFrom_iff_nonempty_path]
  rfl

/-- The automaton accepts exactly the words `aⁿ` with `n ≥ 1`. -/
lemma before (n : ℕ) : List.replicate n () ∈ guess.accepts ↔ 1 ≤ n := by
  rw [NFA.accepts_iff_exists_path]
  constructor
  · rintro ⟨s, hs, t, ht, ⟨path⟩⟩
    cases n with
    | zero =>
      cases path
      cases hs
      cases ht
    | succ n => omega
  · intro h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact ⟨false, rfl, true, rfl, to_q m⟩

/-- After the exchange `p` is the only accepting state. -/
lemma only_p : (exchange guess).accept = {false} := by
  ext s
  cases s <;> simp [exchange, guess]

/-- The new automaton accepts all words `aⁿ` with `n ≥ 0`. -/
lemma after (n : ℕ) : List.replicate n () ∈ (exchange guess).accepts := by
  rw [NFA.accepts_iff_exists_path]
  exact ⟨false, rfl, false, by simp [only_p], (same_paths _ _ _ _).2 (to_p _)⟩

lemma word (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-- The complement of the first language contains only the empty word. -/
lemma outside (w : List Unit) : w ∉ guess.accepts ↔ w = [] := by
  rw [word w, before]
  cases w <;> simp

/-- Certifies `logic.finite.false-exchange.witness`: the two languages, the complement, and so the
claim fails for finite nondeterministic automata. -/
theorem false_exchange :
    (∀ n, List.replicate n () ∈ guess.accepts ↔ 1 ≤ n) ∧
    (exchange guess).accept = {false} ∧
    (∀ n, List.replicate n () ∈ (exchange guess).accepts) ∧
    (∀ w, w ∉ guess.accepts ↔ w = []) ∧
    ¬ ∀ (A Q : Type) [Finite A] [Finite Q] (N : NFA A Q) (w : List A),
      w ∈ (exchange N).accepts ↔ w ∉ N.accepts := by
  refine ⟨before, only_p, after, outside, fun claim => ?_⟩
  have := (outside _).1 ((claim Unit Bool guess [()]).1 (after 1))
  exact absurd this (by simp)

/-- The section "What is true". Not accepted means that all paths are bad; after the exchange the
question is whether some path is bad; in a deterministic automaton there is one path from the
initial state for each word, and the exchange is right; so it is right after the guessing has been
removed. -/
theorem what_is_true {A Q : Type*} :
    (∀ (N : NFA A Q) (w : List A), w ∉ N.accepts ↔
      ∀ s ∈ N.start, ∀ t, Nonempty (N.Path s t w) → t ∉ N.accept) ∧
    (∀ (N : NFA A Q) (w : List A), w ∈ (exchange N).accepts ↔
      ∃ s ∈ N.start, ∃ t, Nonempty (N.Path s t w) ∧ t ∉ N.accept) ∧
    (∀ (D : DFA A Q) (w : List A), ∃! t, Nonempty (D.toNFA.Path D.start t w)) ∧
    (∀ (D : DFA A Q) (w : List A), w ∈ (exchange D.toNFA).accepts ↔ w ∉ D.accepts) ∧
    (∀ (N : NFA A Q) (w : List A), w ∈ (exchange N.toDFA.toNFA).accepts ↔ w ∉ N.accepts) := by
  have bad {R : Type _} (N : NFA A R) (w : List A) : w ∈ (exchange N).accepts ↔
      ∃ s ∈ N.start, ∃ t, Nonempty (N.Path s t w) ∧ t ∉ N.accept := by
    rw [NFA.accepts_iff_exists_path]
    constructor
    · rintro ⟨s, hs, t, ht, path⟩
      exact ⟨s, hs, t, (same_paths N s t w).1 path, ht⟩
    · rintro ⟨s, hs, t, path, ht⟩
      exact ⟨s, hs, t, ht, (same_paths N s t w).2 path⟩
  have one {R : Type _} (D : DFA A R) (w : List A) (t : R) :
      Nonempty (D.toNFA.Path D.start t w) ↔ t = D.eval w := by
    rw [← NFA.mem_evalFrom_iff_nonempty_path, DFA.toNFA_evalFrom_match]
    rfl
  have right {R : Type _} (D : DFA A R) (w : List A) :
      w ∈ (exchange D.toNFA).accepts ↔ w ∉ D.accepts := by
    rw [bad, DFA.mem_accepts]
    constructor
    · rintro ⟨s, rfl, t, path, ht⟩
      rwa [(one D w t).1 path] at ht
    · intro h
      exact ⟨D.start, rfl, D.eval w, (one D w _).2 rfl, h⟩
  refine ⟨fun N w => ?_, bad, fun D w => ?_, right, fun N w => ?_⟩
  · rw [NFA.accepts_iff_exists_path]
    constructor
    · exact fun h s hs t path ht => h ⟨s, hs, t, ht, path⟩
    · rintro h ⟨s, hs, t, ht, path⟩
      exact h s hs t path ht
  · exact ⟨D.eval w, (one D w _).2 rfl, fun t h => (one D w t).1 h⟩
  · rw [right, NFA.toDFA_correct]

end Arche.Lessons.Next.N13Memory.FalseExchange
