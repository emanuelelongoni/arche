import Arche.Lessons.Automata.Divisible

namespace Arche.Lessons.Next.N13Memory.DivisibleByThree

open Arche.Lessons.Automata.Divisible (Word value digit shift)

/-- The words whose number is divisible by `m`. -/
def Div (m : ℕ) : Language (Fin 2) := {u | m ∣ value u}

/-- The automaton on the remainders modulo `m` with `x·0 = 2x` and `x·1 = 2x+1`. -/
def remainders (m : ℕ) : DFA (Fin 2) (ZMod m) where
  step x a := 2 * x + (a.val : ZMod m)
  start := 0
  accept := {0}

/-- `value` is the number with the given binary form, the units last. -/
lemma value_ofDigits (u : Word) : value u = Nat.ofDigits 2 (u.reverse.map Fin.val) := by
  induction u using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton u a ih =>
    rw [digit, ih, List.reverse_append]
    simp [Nat.ofDigits_cons]
    ring

/-- The state after a word is the remainder of its number. -/
lemma state (m : ℕ) (u : Word) : (remainders m).eval u = (value u : ZMod m) := by
  induction u using List.reverseRecOn with
  | nil => simp [value, remainders]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih, digit]
    simp [remainders]

lemma accepts (m : ℕ) : (remainders m).accepts = Div m := by
  ext u
  rw [DFA.mem_accepts, state]
  exact ZMod.natCast_eq_zero_iff _ _

/-- The two words `0w` and `1w` differ by a power of two. -/
lemma front (w : Word) : value (1 :: w) = value (0 :: w) + 2 ^ w.length := by
  have a := shift [1] w
  have b := shift [0] w
  simp only [List.singleton_append] at a b
  rw [a, b]
  simp [value]
  ring

lemma not_dvd (k : ℕ) : ¬ 3 ∣ 2 ^ k := fun h =>
  absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)

lemma not_both (w : Word) : ¬ (0 :: w ∈ Div 3 ∧ 1 :: w ∈ Div 3) := by
  rintro ⟨a, b⟩
  change 3 ∣ value (1 :: w) at b
  rw [front] at b
  exact not_dvd _ ((Nat.dvd_add_right a).mp b)

lemma zeros (k : ℕ) : value (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', digit, ih]; rfl

/-- The last `k` letters of a word. -/
def last (k : ℕ) (u : Word) : Word := u.drop (u.length - k)

lemma last_cons (a : Fin 2) (w : Word) : last w.length (a :: w) = w := by
  simp [last]

/-- logic.finite.eg-divisible-by-three -/
theorem cert :
    -- the numbers and the rule for one more digit
    (∀ u, value u = Nat.ofDigits 2 (u.reverse.map Fin.val)) ∧
    (∀ u a, value (u ++ [a]) = 2 * value u + a.val) ∧
    -- the table, the state after a word, and the language
    ((remainders 3).step 0 0 = 0 ∧ (remainders 3).step 0 1 = 1 ∧
      (remainders 3).step 1 0 = 2 ∧ (remainders 3).step 1 1 = 0 ∧
      (remainders 3).step 2 0 = 1 ∧ (remainders 3).step 2 1 = 2) ∧
    (∀ u, (remainders 3).eval u = (value u : ZMod 3)) ∧
    (remainders 3).accepts = Div 3 ∧
    -- the example
    ([[1], [1,0], [1,0,1], [1,0,1,0], [1,0,1,0,1]].map (remainders 3).eval = [1, 2, 2, 1, 0] ∧
      value [1,0,1,0,1] = 21) ∧
    -- two automata side by side
    (Nat.card (ZMod 3 × ZMod 5) = 15 ∧
      (∀ u, ((remainders 3).inter (remainders 5)).eval u =
        ((value u : ZMod 3), (value u : ZMod 5))) ∧
      ((remainders 3).inter (remainders 5)).accept = {(0, 0)} ∧
      ∀ u, u ∈ ((remainders 3).inter (remainders 5)).accepts ↔ 3 ∣ value u ∧ 5 ∣ value u) ∧
    -- the last digits
    (∀ w : Word, last w.length (0 :: w) = w ∧ last w.length (1 :: w) = w ∧
      value (1 :: w) = value (0 :: w) + 2 ^ w.length ∧ ¬ 3 ∣ 2 ^ w.length ∧
      ¬ (0 :: w ∈ Div 3 ∧ 1 :: w ∈ Div 3)) ∧
    (∀ k, 0 :: List.replicate k 0 ∈ Div 3 ∧ 1 :: List.replicate k 0 ∉ Div 3) ∧
    ¬ ∃ (k : ℕ) (P : Set Word), ∀ u, u ∈ Div 3 ↔ last k u ∈ P := by
  have ends (k : ℕ) : 0 :: List.replicate k 0 ∈ Div 3 ∧ 1 :: List.replicate k 0 ∉ Div 3 := by
    have h : 0 :: List.replicate k 0 ∈ Div 3 := by
      change 3 ∣ value (List.replicate (k + 1) 0)
      rw [zeros]
      exact dvd_zero 3
    exact ⟨h, fun h' => not_both _ ⟨h, h'⟩⟩
  refine ⟨value_ofDigits, digit, by decide, state 3, accepts 3, by decide,
    ⟨by simp, ?_, ?_, ?_⟩, ?_, ends, ?_⟩
  · intro u
    induction u using List.reverseRecOn with
    | nil => simp [value, DFA.inter, remainders]
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton, ih, digit]
      simp [DFA.inter, remainders]
  · ext ⟨x, y⟩
    simp [DFA.inter, remainders]
  · intro u
    rw [DFA.accepts_inter, accepts, accepts]
    rfl
  · exact fun w => ⟨last_cons _ _, last_cons _ _, front w, not_dvd _, not_both w⟩
  · rintro ⟨k, P, h⟩
    have a := (h _).mp (ends k).1
    have e (b : Fin 2) : last k (b :: List.replicate k 0) = List.replicate k 0 := by
      simpa using last_cons b (List.replicate k 0)
    rw [e] at a
    exact (ends k).2 ((h _).mpr (by rwa [e]))

end Arche.Lessons.Next.N13Memory.DivisibleByThree
