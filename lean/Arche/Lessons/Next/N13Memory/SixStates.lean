import Arche.Lessons.Next.N13Memory.DivisibleByThree
import Mathlib.Computability.MyhillNerode

namespace Arche.Lessons.Next.N13Memory.SixStates

open Arche.Lessons.Automata.Divisible (Word value shift)
open DivisibleByThree (Div)

/-- The number `a₀ + 2a₁ + ⋯ + 2ⁿ⁻¹aₙ₋₁`, the units first. -/
def low (u : Word) : ℕ := ∑ j : Fin u.length, 2 ^ j.val * (u[j]).val

lemma low_cons (a : Fin 2) (u : Word) : low (a :: u) = a.val + 2 * low u := by
  unfold low
  rw [Finset.mul_sum]
  refine (Fin.sum_univ_succ (n := u.length) _).trans ?_
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [pow_succ]
    ring

/-- The weight of the digit `a_j` in the number with the units last. -/
lemma value_sum (u : Word) :
    value u = ∑ j : Fin u.length, 2 ^ (u.length - 1 - j.val) * (u[j]).val := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    have h := shift [a] u
    rw [List.singleton_append] at h
    rw [h, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := u.length) _).symm
    congr 1
    · simp [value]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : u.length - (j.val + 1) = u.length - 1 - j.val := by omega
      simp [this]

/-- The remainders 1 and 2 of the weights. -/
abbrev Weight := {e : ZMod 3 // e = 1 ∨ e = 2}

/-- The states: the remainder of the sum so far and that of the next weight. -/
abbrev State := ZMod 3 × Weight

def one : Weight := ⟨1, Or.inl rfl⟩
def two : Weight := ⟨2, Or.inr rfl⟩

lemma double (e : Weight) : 2 * e.val = 1 ∨ 2 * e.val = 2 := by revert e; decide

def six : DFA (Fin 2) State where
  step s a := (s.1 + s.2.val * (a.val : ZMod 3),
    ⟨2 * s.2.val, double s.2⟩)
  start := (0, one)
  accept := {s | s.1 = 0}

/-- Reading `w` from `(r,e)` adds `e⟨w⟩` to `r`. -/
lemma run (s : State) (w : Word) :
    (six.evalFrom s w).1 = s.1 + s.2.val * (low w : ZMod 3) := by
  induction w generalizing s with
  | nil => simp [low]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, low_cons]
    simp only [six]
    push_cast
    ring

lemma accepts_low (u : Word) : u ∈ six.accepts ↔ 3 ∣ low u := by
  rw [DFA.mem_accepts]
  change (six.evalFrom (0, one) u).1 = 0 ↔ _
  rw [run]
  simp only [one, zero_add, one_mul]
  exact ZMod.natCast_eq_zero_iff _ _

lemma four_pow (j : ℕ) : (2 : ZMod 3) ^ j * 2 ^ j = 1 := by
  rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]

/-- `[u] = 2ⁿ⁻¹⟨u⟩` modulo 3, from `2⁻ʲ = 2ʲ`. -/
lemma turn (u : Word) (_ : 1 ≤ u.length) :
    (value u : ZMod 3) = 2 ^ (u.length - 1) * (low u : ZMod 3) := by
  rw [value_sum, low]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (2 : ZMod 3) ^ (u.length - 1 - j.val) = 2 ^ (u.length - 1) * 2 ^ j.val := by
    calc (2 : ZMod 3) ^ (u.length - 1 - j.val)
        = 2 ^ (u.length - 1 - j.val) * (2 ^ j.val * 2 ^ j.val) := by rw [four_pow, mul_one]
      _ = 2 ^ (u.length - 1 - j.val + j.val) * 2 ^ j.val := by rw [pow_add, mul_assoc]
      _ = _ := by rw [Nat.sub_add_cancel (by have := j.isLt; omega)]
  rw [h, mul_assoc]

lemma same_numbers (u : Word) : 3 ∣ low u ↔ 3 ∣ value u := by
  rcases Nat.eq_zero_or_pos u.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    simp [low, value]
  · rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff (value u), turn u h]
    constructor
    · intro e; rw [e, mul_zero]
    · intro e
      calc (low u : ZMod 3) = 2 ^ (u.length - 1) * (2 ^ (u.length - 1) * low u) := by
            rw [← mul_assoc, four_pow, one_mul]
        _ = 0 := by rw [e, mul_zero]

lemma language : six.accepts = Div 3 := by
  ext u
  exact (accepts_low u).trans (same_numbers u)

lemma square (e : Weight) : e.val * e.val = 1 := by revert e; decide

/-- The words that lead from `(r,e)` to an accepting state. -/
lemma future (s : State) (w : Word) :
    w ∈ six.acceptsFrom s ↔ (low w : ZMod 3) = -(s.1 * s.2.val) := by
  change (six.evalFrom s w).1 = 0 ↔ _
  rw [run]
  have q := square s.2
  constructor
  · intro h
    linear_combination s.2.val * h - (low w : ZMod 3) * q
  · intro h
    rw [h]
    linear_combination -s.1 * q

lemma all_remainders (x : ZMod 3) : ∃ w : Word, (low w : ZMod 3) = x := by
  have : ∀ x : ZMod 3, x = (low [] : ℕ) ∨ x = (low [1] : ℕ) ∨ x = (low [0, 1] : ℕ) := by decide
  rcases this x with h | h | h <;> exact ⟨_, h.symm⟩

lemma same_future (s t : State) :
    six.acceptsFrom s = six.acceptsFrom t ↔ s.1 * s.2.val = t.1 * t.2.val := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := all_remainders (-(s.1 * s.2.val))
    have a := (future s w).mpr hw
    rw [h] at a
    exact neg_injective (hw.symm.trans ((future t w).mp a))
  · intro h
    ext w
    rw [future, future, h]

/-- The six states put together in pairs: only the product `re` is kept. -/
def three : DFA (Fin 2) (ZMod 3) where
  step t a := 2 * t + 2 * (a.val : ZMod 3)
  start := 0
  accept := {0}

def glue (s : State) : ZMod 3 := s.1 * s.2.val

lemma glue_step (s : State) (a : Fin 2) : glue (six.step s a) = three.step (glue s) a := by
  have q := square s.2
  simp only [glue, six, three]
  linear_combination 2 * (a.val : ZMod 3) * q

lemma glue_eval (u : Word) : glue (six.eval u) = three.eval u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, glue_step, ih]

lemma glue_accept (s : State) : s ∈ six.accept ↔ glue s ∈ three.accept := by
  change s.1 = 0 ↔ s.1 * s.2.val = 0
  revert s
  decide

lemma three_accepts : three.accepts = Div 3 := by
  rw [← language]
  ext u
  rw [DFA.mem_accepts, DFA.mem_accepts, glue_accept, glue_eval]

lemma reached (s : State) : ∃ u : Word, six.eval u = s := by
  have : ∀ s : State, s = six.eval [] ∨ s = six.eval [0] ∨ s = six.eval [0, 1] ∨
      s = six.eval [0, 1, 0] ∨ s = six.eval [1] ∨ s = six.eval [1, 0] := by decide
  rcases this s with h | h | h | h | h | h <;> exact ⟨_, h.symm⟩

/-- There are exactly three futures, so no automaton for `D` has fewer states. -/
lemma futures : (Set.range (Div 3).leftQuotient).ncard = 3 := by
  let f : ZMod 3 → Language (Fin 2) := fun t => six.acceptsFrom (t, one)
  have inj : Function.Injective f := by
    intro x y h
    simpa [one] using (same_future _ _).mp h
  have : Set.range (Div 3).leftQuotient = Set.range f := by
    rw [← language]
    ext L
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨glue (six.eval u), ?_⟩
      rw [Language.leftQuotient_accepts_apply]
      exact (same_future _ _).mpr (by simp [glue, one])
    · rintro ⟨t, rfl⟩
      obtain ⟨u, hu⟩ := reached (t, one)
      exact ⟨u, by rw [Language.leftQuotient_accepts_apply, hu]⟩
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
  simp

/-- logic.finite.eg-six-states -/
theorem cert :
    -- six states, all reached
    Nat.card State = 6 ∧
    (six.step (0, one) 0 = (0, two) ∧ six.step (0, two) 1 = (2, one) ∧
      six.step (2, one) 0 = (2, two) ∧ six.step (0, one) 1 = (1, two) ∧
      six.step (1, two) 0 = (1, one)) ∧
    (∀ s, ∃ u, six.eval u = s) ∧
    (∀ u, u ∈ six.accepts ↔ 3 ∣ low u) ∧
    -- the language is again `D`
    (∀ u : Word, 1 ≤ u.length → value u ≡ 2 ^ (u.length - 1) * low u [MOD 3]) ∧
    six.accepts = Div 3 ∧
    -- the futures
    (∀ (s : State) (w : Word),
      w ∈ six.acceptsFrom s ↔ (low w : ZMod 3) = -(s.1 * s.2.val)) ∧
    (∀ x : ZMod 3, ∃ w : Word, (low w : ZMod 3) = x) ∧
    (∀ s t : State, six.acceptsFrom s = six.acceptsFrom t ↔
      s.1 * s.2.val = t.1 * t.2.val) ∧
    -- the three pairs and the automaton with three states
    ({s | glue s = 0} = {((0, one) : State), (0, two)} ∧
      {s | glue s = 1} = {((1, one) : State), (2, two)} ∧
      {s | glue s = 2} = {((1, two) : State), (2, one)}) ∧
    (glue six.start = three.start ∧
      (∀ s a, glue (six.step s a) = three.step (glue s) a) ∧
      (∀ s, s ∈ six.accept ↔ glue s ∈ three.accept) ∧
      Nat.card (ZMod 3) = 3 ∧ three.accepts = Div 3) ∧
    -- fewer than three do not suffice
    (Set.range (Div 3).leftQuotient).ncard = 3 := by
  refine ⟨?_, by decide, reached, accepts_low, ?_, language, future, all_remainders,
    same_future, ?_, ⟨rfl, glue_step, glue_accept, by simp, three_accepts⟩, futures⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro u h
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact turn u h
  · refine ⟨?_, ?_, ?_⟩ <;>
    · ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert s
      decide

end Arche.Lessons.Next.N13Memory.SixStates
