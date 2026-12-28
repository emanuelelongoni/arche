import Mathlib.Computability.MyhillNerode
import Mathlib.Tactic

namespace Arche.Lessons.Next.N13Memory.WhichRegular

abbrev Word := List (Fin 2)

/-- (a) The words that are the same when read backwards. -/
def P : Language (Fin 2) := {w | w.reverse = w}

/-- The number of places at which `x` stands directly in front of `y`. -/
def places (x y : Fin 2) (w : Word) : ℕ := (w.zip w.tail).count (x, y)

/-- (b) The words in which `01` occurs as often as `10`. -/
def B : Language (Fin 2) := {w | places 0 1 w = places 1 0 w}

/-- (c) The words with as many `0` as `1`. -/
def E : Language (Fin 2) := {w | w.count 0 = w.count 1}

/-- Myhill and Nerode: words with pairwise different futures, one for each number,
exclude a finite automaton. -/
lemma infinitely_many {L : Language (Fin 2)} (f : ℕ → Word)
    (h : Function.Injective fun n => L.leftQuotient (f n)) : ¬ L.IsRegular := fun r =>
  Set.infinite_range_of_injective h (r.finite_range_leftQuotient.subset (by
    rintro _ ⟨n, rfl⟩
    exact ⟨f n, rfl⟩))

/-- `0^n 1 0^m` is the same backwards if and only if `m = n`. -/
lemma palindrome (n m : ℕ) :
    List.replicate n 0 ++ [1] ++ List.replicate m 0 ∈ P ↔ m = n := by
  change (_ : Word).reverse = _ ↔ _
  constructor
  · intro h
    have := congrArg (List.idxOf (1 : Fin 2)) h
    simpa [List.idxOf_append, List.mem_replicate] using this
  · rintro rfl
    simp

/-- Step 1. -/
lemma P_not_regular : ¬ P.IsRegular := by
  refine infinitely_many (fun n => List.replicate n 0 ++ [1]) fun m n e => ?_
  have own : List.replicate n 0 ∈ P.leftQuotient (List.replicate n 0 ++ [1]) :=
    (palindrome n n).mpr rfl
  have e' : P.leftQuotient (List.replicate m 0 ++ [1]) =
      P.leftQuotient (List.replicate n 0 ++ [1]) := e
  rw [← e'] at own
  exact ((palindrome m n).mp own).symm

lemma places_cons (x y p q : Fin 2) (w : Word) :
    places x y (p :: q :: w) = places x y (q :: w) + if p = x ∧ q = y then 1 else 0 := by
  simp [places, List.count_cons]

/-- Step 2. The changes alternate: the two numbers are equal if the last letter is the
first one; otherwise the change from the first letter to the last is one ahead. -/
lemma alternate (w : Word) (p : Fin 2) :
    let l := (p :: w).getLast (List.cons_ne_nil _ _)
    (p = l → places 0 1 (p :: w) = places 1 0 (p :: w)) ∧
    (p = 0 → l = 1 → places 0 1 (p :: w) = places 1 0 (p :: w) + 1) ∧
    (p = 1 → l = 0 → places 1 0 (p :: w) = places 0 1 (p :: w) + 1) := by
  induction w generalizing p with
  | nil => simp [places]; omega
  | cons q w ih =>
    have := ih q
    simp only [List.getLast_cons_cons, places_cons] at this ⊢
    generalize (q :: w).getLast _ = l at *
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp at this ⊢ <;> omega

/-- The numbers are equal if and only if the first and the last letter are. -/
lemma mem_B_iff (w : Word) (h : w ≠ []) : w ∈ B ↔ w.head h = w.getLast h := by
  cases w with
  | nil => exact (h rfl).elim
  | cons p w =>
    have := alternate w p
    change places 0 1 _ = places 1 0 _ ↔ p = _
    simp only at this
    generalize (p :: w).getLast _ = l at *
    fin_cases p <;> fin_cases l <;> simp at this ⊢ <;> omega

/-- One state for `ε`, and one for each pair of a first and a last letter. -/
def machine : DFA (Fin 2) (Option (Fin 2 × Fin 2)) where
  start := none
  step
    | none, x => some (x, x)
    | some (f, _), x => some (f, x)
  accept := {q | ∀ f l, q = some (f, l) → f = l}

lemma machine_state (w : Word) (h : w ≠ []) :
    machine.eval w = some (w.head h, w.getLast h) := by
  induction w using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton w x ih =>
    rw [DFA.eval_append_singleton]
    by_cases e : w = []
    · subst e; rfl
    · rw [ih e]
      simp [machine, List.head_append_of_ne_nil e]

lemma machine_accepts : machine.accepts = B := by
  apply Language.ext
  intro w
  rw [DFA.mem_accepts]
  by_cases h : w = []
  · subst h
    exact iff_of_true (by rintro f l ⟨⟩) rfl
  · rw [machine_state w h, mem_B_iff w h]
    change (∀ f l, some (w.head h, w.getLast h) = some (f, l) → f = l) ↔ _
    exact ⟨fun g => g _ _ rfl, by rintro g f l ⟨⟩; exact g⟩

/-- Step 3. -/
lemma E_not_regular : ¬ E.IsRegular := by
  have test (n m : ℕ) :
      List.replicate m 1 ∈ E.leftQuotient (List.replicate n 0) ↔ m = n := by
    rw [Language.mem_leftQuotient]
    change List.count 0 _ = List.count 1 _ ↔ _
    simp [List.count_replicate, eq_comm]
  refine infinitely_many (fun n => List.replicate n 0) fun m n e => ?_
  have own := (test n n).mpr rfl
  have e' : E.leftQuotient (List.replicate m 0) = E.leftQuotient (List.replicate n 0) := e
  rw [← e'] at own
  exact ((test m n).mp own).symm

/-- x.logic.finite.which-regular.solution. Only (b) is regular. For (b) the criterion with
the first and the last letter, the difference `1` in the other case, and the automaton
with five states. -/
theorem solution :
    ¬ P.IsRegular ∧ B.IsRegular ∧ ¬ E.IsRegular ∧
    (∀ (w : Word) (h : w ≠ []),
      (places 0 1 w = places 1 0 w ↔ w.head h = w.getLast h) ∧
      (w.head h ≠ w.getLast h →
        places 0 1 w = places 1 0 w + 1 ∨ places 1 0 w = places 0 1 w + 1)) ∧
    machine.accepts = B ∧ Fintype.card (Option (Fin 2 × Fin 2)) = 5 := by
  refine ⟨P_not_regular, ⟨_, inferInstance, machine, machine_accepts⟩, E_not_regular,
    fun w h => ⟨mem_B_iff w h, ?_⟩, machine_accepts, rfl⟩
  cases w with
  | nil => exact (h rfl).elim
  | cons p w =>
    have := alternate w p
    simp only [List.head_cons] at this ⊢
    generalize (p :: w).getLast _ = l at *
    fin_cases p <;> fin_cases l <;> simp at this ⊢ <;> omega

end Arche.Lessons.Next.N13Memory.WhichRegular
