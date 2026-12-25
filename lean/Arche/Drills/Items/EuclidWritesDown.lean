import Arche.Lessons.First.W8Digits.Matrix
import Mathlib.Data.Nat.Fib.Basic

/-! Certificates for the fixed drills of `dev.nt.digits.euclid.what-euclid-writes-down`.

`value a [b, c, …]` is `[a; b, c, …]`, a real number, and `Allowed l` says that all members of `l`
are at least `1`. A list of digits is a pair `(a, l)`: the first digit and the list of the others.
`other a l` is the list in which the last digit `c` is replaced by `c - 1` and `1`
(`Finite.other_digits`). For a sequence `s` of digits, `P s (n + 1)` and `Q s (n + 1)` are the
numbers `p_n` and `q_n` of the recursion, with `p_{-1} = P s 0 = 1` and `q_{-1} = Q s 0 = 0`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.EuclidWritesDown

open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.First.W8Digits.Matrix (prod transpose_prod product matrix)
open Arche.Lessons.ContinuedFractions.EverySequence (P Q)

/-! ### Tools -/

/-- The fraction `p / q` is in lowest terms, with a positive denominator, and is equal to `x`. -/
def LowestTerms (x : ℝ) (p q : ℤ) : Prop := 0 < q ∧ IsCoprime p q ∧ x = p / q

/-- A number has at most one fraction in lowest terms. -/
lemma LowestTerms.unique {x : ℝ} {p q p' q' : ℤ} (h : LowestTerms x p q)
    (h' : LowestTerms x p' q') : p = p' ∧ q = q' := by
  obtain ⟨h0, hc, rfl⟩ := h
  obtain ⟨h0', hc', e⟩ := h'
  refine Rat.div_int_inj h0 h0' (Int.isCoprime_iff_gcd_eq_one.mp hc)
    (Int.isCoprime_iff_gcd_eq_one.mp hc') ?_
  exact_mod_cast e

lemma lowestTerms_iff {x : ℝ} {p q : ℤ} (h : LowestTerms x p q) (p' q' : ℤ) :
    LowestTerms x p' q' ↔ p' = p ∧ q' = q :=
  ⟨fun h' => h'.unique h, by rintro ⟨rfl, rfl⟩; exact h⟩

/-- The two names: the lists with the value of a reduced list are this one and the one with the last
digit split. -/
lemma names {a : ℤ} {l : List ℤ} (hl : Allowed l) (hr : Reduced l) :
    {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = value a l} = {(a, l), other a l} := by
  ext ⟨b, m⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hv⟩
    by_cases h : Reduced m
    · obtain ⟨rfl, rfl⟩ := reduced_unique hm hl h hr hv
      exact Or.inl rfl
    · obtain ⟨b', m', al, rd, -, eq⟩ := merge (a := b) hm h
      have v : value b' m' = value b m := by rw [← other_value b' m', eq]
      obtain ⟨rfl, rfl⟩ := reduced_unique al hl rd hr (v.trans hv)
      exact Or.inr eq.symm
  · rintro (H | H)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj H
      exact ⟨hl, rfl⟩
    · have A := other_allowed a hl hr
      have V := other_value a l
      rw [← H] at A V
      exact ⟨A, V⟩

/-- Two different lists with the same value: one is the other with the last digit split. -/
lemma only_the_end {a b : ℤ} {l m : List ℤ} (hl : Allowed l) (hm : Allowed m)
    (h : value a l = value b m) : (a, l) = (b, m) ∨ (b, m) = other a l ∨ (a, l) = other b m := by
  by_cases hr : Reduced l
  · have : (b, m) ∈ {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = value a l} := ⟨hm, h.symm⟩
    rw [names hl hr] at this
    rcases this with e | e
    · exact .inl e.symm
    · exact .inr (.inl e)
  · obtain ⟨a', l', al, rd, -, eq⟩ := merge (a := a) hl hr
    have v : value a' l' = value a l := by rw [← other_value a' l', eq]
    have : (b, m) ∈ {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = value a' l'} :=
      ⟨hm, h.symm.trans v.symm⟩
    rw [names al rd] at this
    rcases this with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact .inr (.inr eq.symm)
    · exact .inl (eq.symm.trans e.symm)

/-- Splitting a digit `d` that is not the last one into `d - 1` and `1` changes the value. -/
lemma split_inside {e : ℤ} {m : List ℤ} (hm : Allowed (e :: m)) (d : ℤ) (l : List ℤ) :
    ∀ a, value a (l ++ (d - 1) :: 1 :: e :: m) ≠ value a (l ++ d :: e :: m) := by
  induction l with
  | nil =>
    intro a h
    have y := value_pos (hm e (by simp)) hm.tail
    simp only [List.nil_append, value_cons a, add_right_inj, one_div, inv_inj] at h
    rw [value_cons, value_cons, value_cons] at h
    have y1 : 0 < 1 / value e m := one_div_pos.mpr y
    have y2 : 1 / (((1 : ℤ) : ℝ) + 1 / value e m) < 1 :=
      (div_lt_one (by push_cast; linarith)).mpr (by push_cast; linarith)
    push_cast at h y2
    linarith
  | cons b l ih =>
    intro a h
    rw [List.cons_append, List.cons_append, value_cons, value_cons, add_right_inj, one_div,
      one_div, inv_inj] at h
    exact ih b h

/-- `p_n` is the same for the digits read backwards; the digits are any integers. -/
lemma numerator_reversed (s : ℕ → ℤ) (n : ℕ) :
    P (fun j => s (n - j)) (n + 1) = P s (n + 1) := by
  have T := transpose_prod s (fun j => s (n - j)) (n + 1) 0 fun j _ => by simp
  rw [product, product] at T
  simpa using (congrFun (congrFun T 0) 0).symm

/-- `q_n` is the numerator that belongs to the digits without the first one. -/
lemma denominator_eq (s : ℕ → ℤ) : ∀ n, Q s (n + 1) = P (fun k => s (k + 1)) n
  | 0 => rfl
  | 1 => by simp [P, Q]
  | n + 2 => by
    rw [Q, P, denominator_eq s (n + 1), denominator_eq s n]

/-! ### From the fraction to the digits, and back -/

/-- `what-euclid-writes-down/digits-of-a-fraction`: `3, 7, 16` are the only such integers. -/
theorem digits_of_a_fraction :
    -- the key, and nothing else
    (∀ a b c : ℤ, 1 ≤ b → 2 ≤ c →
      ((a : ℝ) + 1 / (b + 1 / c) = 355 / 113 ↔ a = 3 ∧ b = 7 ∧ c = 16)) ∧
    -- the divisions with remainder
    ((355 : ℤ) = 3 * 113 + 16 ∧ (113 : ℤ) = 7 * 16 + 1 ∧ (16 : ℤ) = 16 * 1 ∧
      (355 / 113 : ℤ) = 3 ∧ (355 % 113 : ℤ) = 16 ∧ (113 / 16 : ℤ) = 7 ∧ (113 % 16 : ℤ) = 1 ∧
      (16 / 1 : ℤ) = 16 ∧ (16 % 1 : ℤ) = 0) ∧
    -- the check
    ((7 : ℝ) + 1 / 16 = 113 / 16 ∧ (3 : ℝ) + 16 / 113 = 355 / 113) := by
  refine ⟨fun a b c hb hc => ⟨fun h => ?_, ?_⟩, by norm_num, by norm_num⟩
  · have e : value a [b, c] = value 3 [7, 16] := by
      refine Eq.trans h ?_
      norm_num [value, cf]
    obtain ⟨h1, h2⟩ := reduced_unique (by simp [Allowed]; omega)
      (by simp [Allowed]) (fun _ => by simpa using hc) (fun _ => by simp) e
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨h1, h2.1, h2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- The sides of the squares that one cuts off from a rectangle with the sides `a` and `b`, one
after the other: the largest square in it has the shorter side, and one goes on with the rest until
nothing is left. -/
def squares (a b : ℕ) : List ℕ :=
  if a = 0 ∨ b = 0 then [] else
    min a b :: if a ≤ b then squares a (b - a) else squares (a - b) b
termination_by a + b

lemma squares_nil {a b : ℕ} (h : squares a b = []) : a = 0 ∨ b = 0 := by
  by_contra hc
  rw [squares, ite_eq_right hc] at h
  exact List.cons_ne_nil _ _ h

lemma squares_cons {a b s : ℕ} {l : List ℕ} (h : squares a b = s :: l) : 0 < a ∧ 0 < b ∧
    (a ≤ b ∧ s = a ∧ squares a (b - a) = l ∨ b < a ∧ s = b ∧ squares (a - b) b = l) := by
  rw [squares] at h
  split_ifs at h with h0 h1
  · obtain ⟨h2, h3⟩ := List.cons.inj h
    exact ⟨by omega, by omega, .inl ⟨h1, by omega, h3⟩⟩
  · obtain ⟨h2, h3⟩ := List.cons.inj h
    exact ⟨by omega, by omega, .inr ⟨by omega, by omega, h3⟩⟩

/-- `what-euclid-writes-down/shape-of-a-rectangle`: the sides are `13` and `8`. -/
theorem shape_of_a_rectangle :
    -- the key, and nothing else: four different squares, and then two equal ones
    (∀ a b : ℕ, b ≤ a → a.Coprime b →
      ((∃ s₁ s₂ s₃ s₄ s₅ : ℕ, s₂ < s₁ ∧ s₃ < s₂ ∧ s₄ < s₃ ∧ s₅ < s₄ ∧
        squares a b = [s₁, s₂, s₃, s₄, s₅, s₅]) ↔ a = 13 ∧ b = 8)) ∧
    -- the squares of this rectangle
    squares 13 8 = [8, 5, 3, 2, 1, 1] ∧
    -- the ratios, from the end to the beginning
    (value 2 [] = 2 ∧ value 1 [2] = 1 + 1 / 2 ∧ value 1 [2] = 3 / 2 ∧
      value 1 [1, 2] = 1 + 2 / 3 ∧ value 1 [1, 2] = 5 / 3 ∧
      value 1 [1, 1, 2] = 1 + 3 / 5 ∧ value 1 [1, 1, 2] = 8 / 5 ∧
      value 1 [1, 1, 1, 2] = 1 + 5 / 8 ∧ value 1 [1, 1, 1, 2] = 13 / 8) ∧
    -- neighbouring Fibonacci numbers
    (Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧
      Nat.fib 7 = 13) := by
  have S : squares 13 8 = [8, 5, 3, 2, 1, 1] := by simp [squares]
  refine ⟨fun a b hab hc => ⟨?_, ?_⟩, S, by norm_num [value, cf], by decide⟩
  · rintro ⟨s₁, s₂, s₃, s₄, s₅, h1, h2, h3, h4, h⟩
    have key : a = 13 * s₅ ∧ b = 8 * s₅ := by
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;>
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;> try omega
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;> try omega
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;> try omega
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;> try omega
      obtain ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ := squares_cons h <;>
        have h := squares_nil h <;> omega
    obtain ⟨rfl, rfl⟩ := key
    have : s₅ = 1 := Nat.eq_one_of_dvd_coprimes hc (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
    subst this
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨8, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, S⟩

/-! ### Two names -/

/-- `what-euclid-writes-down/same-value`: only the first list has the value of `[1; 2, 3]`. -/
theorem same_value :
    -- the key, and the other options
    (value 1 [2, 2, 1] = value 1 [2, 3] ∧ value 1 [3, 2] ≠ value 1 [2, 3] ∧
      value 0 [1, 2, 3] ≠ value 1 [2, 3] ∧ value 1 [1, 1, 3] ≠ value 1 [2, 3]) ∧
    -- the values
    ((2 : ℝ) + 1 / 1 = 3 ∧ value 1 [2, 3] = 10 / 7 ∧ value 1 [3, 2] = 9 / 7 ∧
      value 0 [1, 2, 3] = 7 / 10 ∧ value 1 [1, 1, 3] = 11 / 7) ∧
    -- a `0` in front turns the number upside down
    (∀ (a : ℤ) (l : List ℤ), 1 ≤ a → Allowed l →
      0 < value a l ∧ value 0 (a :: l) = 1 / value a l) ∧
    -- the last digit can be split, at every list with at least one digit
    (∀ (a : ℤ) (l : List ℤ), value (other a l).1 (other a l).2 = value a l ∧
      (other a l).1 :: (other a l).2 =
        (a :: l).dropLast ++ [(a :: l).getLast (by simp) - 1, 1]) ∧
    -- splitting a digit that has another one behind it always changes the value: a later digit,
    -- and the first one
    (∀ (a d e : ℤ) (l m : List ℤ), Allowed (e :: m) →
      value a (l ++ (d - 1) :: 1 :: e :: m) ≠ value a (l ++ d :: e :: m)) ∧
    (∀ (d e : ℤ) (m : List ℤ), Allowed (e :: m) →
      value (d - 1) (1 :: e :: m) ≠ value d (e :: m)) := by
  refine ⟨by norm_num [value, cf], by norm_num [value, cf],
    fun a l ha hl => ⟨value_pos ha hl, by rw [value_cons]; simp⟩,
    fun a l => ⟨other_value a l, other_digits a l⟩,
    fun a d e l m hm => split_inside hm d l a, fun d e m hm h => ?_⟩
  refine split_inside hm d [] 0 ?_
  rw [List.nil_append, List.nil_append, value_cons 0 (d - 1), value_cons 0 d, h]

/-- `what-euclid-writes-down/how-many-lists`: `2`, `1` and `1` lists. The last digit of `(a, l)` is
the last member of `a :: l`. -/
theorem how_many_lists :
    -- the key
    ({D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22}.ncard = 2 ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22 ∧
        2 ≤ (D.1 :: D.2).getLast (by simp)}.ncard = 1 ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 5 ∧
        (D.1 :: D.2).getLast (by simp) = 1}.ncard = 1) ∧
    -- the lists
    ({D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22} = {(2, [3, 7]), (2, [3, 6, 1])} ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22 ∧
        2 ≤ (D.1 :: D.2).getLast (by simp)} = {(2, [3, 7])} ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 5} = {(5, []), (4, [1])} ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 5 ∧
        (D.1 :: D.2).getLast (by simp) = 1} = {(4, [1])}) ∧
    -- every rational number has exactly two
    (∀ x : ℚ, {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = x}.ncard = 2) ∧
    -- two lists with the same value are equal, or one is the other with the last digit split
    (∀ (a b : ℤ) (l m : List ℤ), Allowed l → Allowed m → value a l = value b m →
      (a, l) = (b, m) ∨ (b, m) = other a l ∨ (a, l) = other b m) := by
  have h1 : {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22} =
      {(2, [3, 7]), (2, [3, 6, 1])} := by
    have := names (a := 2) (l := [3, 7]) (by simp [Allowed]) (fun _ => by simp)
    rwa [show value 2 [3, 7] = 51 / 22 by norm_num [value, cf]] at this
  have h3 : {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 5} = {(5, []), (4, [1])} := by
    have := names (a := 5) (l := []) (by simp [Allowed]) (fun h => absurd rfl h)
    rwa [show value 5 [] = 5 by norm_num [value, cf]] at this
  have h2 : {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 51 / 22 ∧
      2 ≤ (D.1 :: D.2).getLast (by simp)} = {(2, [3, 7])} := by
    ext D
    have := Set.ext_iff.mp h1 D
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    rw [← and_assoc, this]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · simp at h
    · rintro rfl
      simp
  have h4 : {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = 5 ∧
      (D.1 :: D.2).getLast (by simp) = 1} = {(4, [1])} := by
    ext D
    have := Set.ext_iff.mp h3 D
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    rw [← and_assoc, this]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · simp at h
      · rfl
    · rintro rfl
      simp
  refine ⟨⟨?_, by rw [h2, Set.ncard_singleton], by rw [h4, Set.ncard_singleton]⟩,
    ⟨h1, h2, h3, h4⟩, fun x => (euclid.2.2.1 x).2, fun a b l m hl hm h => only_the_end hl hm h⟩
  rw [h1]
  exact Set.ncard_pair (by simp)

/-! ### From the front -/

/-- `what-euclid-writes-down/next-fraction`: `[1; 2, 2, 2, 3]` is `58 / 41` in lowest terms. -/
theorem next_fraction :
    -- what is given
    (LowestTerms (value 1 [2, 2]) 7 5 ∧ LowestTerms (value 1 [2, 2, 2]) 17 12) ∧
    -- the key, and nothing else
    (∀ p q : ℤ, LowestTerms (value 1 [2, 2, 2, 3]) p q ↔ p = 58 ∧ q = 41) ∧
    -- the calculation
    ((3 : ℤ) * 17 + 7 = 58 ∧ (3 : ℤ) * 12 + 5 = 41 ∧ (58 : ℤ) * 12 - 17 * 41 = -1) ∧
    -- the rule: `p_n / q_n` is the fraction in lowest terms, and the last two give the next one
    (∀ s : ℕ → ℤ, (∀ k, 1 ≤ s (k + 1)) →
      (∀ n, LowestTerms (value (s 0) ((List.range' 1 n).map s)) (P s (n + 1)) (Q s (n + 1))) ∧
      ∀ n, P s (n + 3) = s (n + 2) * P s (n + 2) + P s (n + 1) ∧
        Q s (n + 3) = s (n + 2) * Q s (n + 2) + Q s (n + 1)) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num [value, cf]⟩,
    ⟨by norm_num, by norm_num, by norm_num [value, cf]⟩⟩,
    lowestTerms_iff ⟨by norm_num, by norm_num, by norm_num [value, cf]⟩, by norm_num,
    fun s hs => ⟨fun n => ?_, fun n => ⟨rfl, rfl⟩⟩⟩
  have M := matrix hs
  have := (M.2.2.1 n).2
  exact ⟨by omega, (M.2.2.2.1 n).2, (M.2.2.1 n).1⟩

/-- `what-euclid-writes-down/equation-from-digits`: `(29, 41)` is the least solution in positive
integers, in both coordinates. -/
theorem equation_from_digits :
    -- the key; a least element is unique
    IsLeast {z : ℤ × ℤ | 0 < z.1 ∧ 0 < z.2 ∧ 58 * z.1 - 41 * z.2 = 1} (29, 41) ∧
    -- all solutions in integers
    (∀ x y : ℤ, 58 * x - 41 * y = 1 ↔ ∃ k : ℤ, x = 29 + 41 * k ∧ y = 41 + 58 * k) ∧
    -- what is given, and the wrong sign
    (value 1 [2, 2, 2, 3] = 58 / 41 ∧ value 1 [2, 2, 2] = 17 / 12 ∧
      (58 : ℤ) * 12 - 41 * 17 = -1) ∧
    -- the other list, and this list without its last digit
    (value 1 [2, 2, 2, 2, 1] = 58 / 41 ∧ value 1 [2, 2, 2, 2] = (2 * 17 + 7) / (2 * 12 + 5) ∧
      value 1 [2, 2, 2, 2] = 41 / 29) ∧
    ((58 : ℤ) * 29 = 1682 ∧ (41 : ℤ) * 41 = 1681) := by
  refine ⟨⟨by norm_num, ?_⟩, fun x y => ⟨fun h => ⟨(x - 29) / 41, by omega, by omega⟩, ?_⟩,
    by norm_num [value, cf], by norm_num [value, cf], by norm_num⟩
  · rintro ⟨x, y⟩ ⟨h1, h2, h⟩
    simp only at h1 h2 h
    exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-! ### Turned round -/

/-- `what-euclid-writes-down/digits-reversed`: `[2; 1, 3, 4]` is `47 / 17` in lowest terms. -/
theorem digits_reversed :
    -- what is given
    LowestTerms (value 4 [3, 1, 2]) 47 11 ∧
    -- the key, and nothing else
    (∀ p q : ℤ, LowestTerms (value 2 [1, 3, 4]) p q ↔ p = 47 ∧ q = 17) ∧
    -- the calculation
    (value 3 [4] = 13 / 4 ∧ (1 : ℝ) + 4 / 13 = 17 / 13 ∧ LowestTerms (value 1 [3, 4]) 17 13 ∧
      (2 : ℝ) + 13 / 17 = 47 / 17) ∧
    -- the reasons, for all digits that are at least `1`: numerators in lowest terms do not change
    -- if the digits are read backwards, and the denominator is the numerator without the first digit
    (∀ s : ℕ → ℤ, (∀ k, 1 ≤ s k) → ∀ n,
      LowestTerms (value (s 0) ((List.range' 1 n).map s)) (P s (n + 1)) (Q s (n + 1)) ∧
      (∃ q, LowestTerms (value (s n) ((List.range' 1 n).map fun j => s (n - j)))
        (P s (n + 1)) q) ∧
      ∃ q, LowestTerms (value (s 1) ((List.range' 1 n).map fun j => s (j + 1)))
        (Q s (n + 2)) q) := by
  have L := next_fraction.2.2.2
  refine ⟨⟨by norm_num, by norm_num, by norm_num [value, cf]⟩,
    lowestTerms_iff ⟨by norm_num, by norm_num, by norm_num [value, cf]⟩,
    ⟨by norm_num [value, cf], by norm_num, ⟨by norm_num, by norm_num, by norm_num [value, cf]⟩,
      by norm_num⟩,
    fun s hs n => ⟨(L s fun k => hs _).1 n, ⟨Q (fun j => s (n - j)) (n + 1), ?_⟩,
      ⟨Q (fun j => s (j + 1)) (n + 1), ?_⟩⟩⟩
  · have := (L (fun j => s (n - j)) fun k => hs _).1 n
    rwa [numerator_reversed] at this
  · have := (L (fun j => s (j + 1)) fun k => hs _).1 n
    rwa [← denominator_eq s (n + 1)] at this

/-- A piece on a strip with the cells `0, 1, 2, …`: a square on the cell `k` with a colour, or a
domino on the cells `k` and `k + 1`. -/
inductive Piece
  | square (k colour : ℕ)
  | domino (k : ℕ)
  deriving DecidableEq

/-- The piece lies on the cell `i`. -/
def Piece.On : Piece → ℕ → Prop
  | .square k _, i => i = k
  | .domino k, i => i = k ∨ i = k + 1

/-- The piece lies inside the strip of the cells `0, …, n - 1`, and a square on the cell `k` has one
of `a k` colours. -/
def Piece.Fits (a : ℕ → ℕ) (n : ℕ) : Piece → Prop
  | .square k c => k < n ∧ c < a k
  | .domino k => k + 1 < n

/-- A covering of the strip of `n` cells: a set of pieces inside the strip, such that exactly one of
them lies on each cell. -/
def IsCovering (a : ℕ → ℕ) (n : ℕ) (T : Finset Piece) : Prop :=
  (∀ p ∈ T, p.Fits a n) ∧ ∀ i < n, ∃! p, p ∈ T ∧ p.On i

/-- The coverings, listed by the piece at the end. -/
def coveringList (a : ℕ → ℕ) : ℕ → Finset (Finset Piece)
  | 0 => {∅}
  | 1 => (Finset.range (a 0)).image fun c => {.square 0 c}
  | n + 2 => ((Finset.range (a (n + 1))) ×ˢ coveringList a (n + 1)).image
      (fun z => insert (.square (n + 1) z.1) z.2) ∪
      (coveringList a n).image (insert (.domino n))

section Coverings
variable {a : ℕ → ℕ} {n : ℕ} {T : Finset Piece}

lemma isCovering_zero : IsCovering a 0 T ↔ T = ∅ := by
  constructor
  · rintro ⟨h, -⟩
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    have := h p hp
    cases p <;> simp only [Piece.Fits] at this <;> omega
  · rintro rfl
    exact ⟨by simp, by simp⟩

/-- A square is put at the end. -/
lemma IsCovering.square (h : IsCovering a n T) {c : ℕ} (hc : c < a n) :
    IsCovering a (n + 1) (insert (.square n c) T) := by
  constructor
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by omega, hc⟩
    · have := h.1 p hp
      cases p <;> simp only [Piece.Fits] at this ⊢ <;> omega
  · intro i hi
    by_cases e : i = n
    · subst e
      refine ⟨.square i c, ⟨by simp, rfl⟩, ?_⟩
      rintro p ⟨hp, on⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rfl
      · have := h.1 p hp
        cases p <;> simp only [Piece.Fits, Piece.On] at this on <;> omega
    · obtain ⟨p, ⟨hp, on⟩, u⟩ := h.2 i (by omega)
      refine ⟨p, ⟨Finset.mem_insert_of_mem hp, on⟩, ?_⟩
      rintro q ⟨hq, on'⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact absurd on' e
      · exact u q ⟨hq, on'⟩

/-- A domino is put at the end. -/
lemma IsCovering.domino (h : IsCovering a n T) :
    IsCovering a (n + 2) (insert (.domino n) T) := by
  constructor
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · show n + 1 < n + 2
      omega
    · have := h.1 p hp
      cases p <;> simp only [Piece.Fits] at this ⊢ <;> omega
  · intro i hi
    by_cases e : i = n ∨ i = n + 1
    · refine ⟨.domino n, ⟨by simp, e⟩, ?_⟩
      rintro p ⟨hp, on⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rfl
      · have := h.1 p hp
        cases p <;> simp only [Piece.Fits, Piece.On] at this on <;> omega
    · obtain ⟨p, ⟨hp, on⟩, u⟩ := h.2 i (by omega)
      refine ⟨p, ⟨Finset.mem_insert_of_mem hp, on⟩, ?_⟩
      rintro q ⟨hq, on'⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact absurd on' e
      · exact u q ⟨hq, on'⟩

/-- At the end lies a square or a domino, and the rest is covered by the other pieces. -/
lemma IsCovering.last (h : IsCovering a (n + 1) T) :
    (∃ c < a n, ∃ S, IsCovering a n S ∧ T = insert (.square n c) S) ∨
      ∃ m, n = m + 1 ∧ ∃ S, IsCovering a m S ∧ T = insert (.domino m) S := by
  obtain ⟨p, ⟨hp, on⟩, u⟩ := h.2 n (by omega)
  have fp := h.1 p hp
  -- the other pieces lie on no cell of `p`
  have apart : ∀ i < n + 1, p.On i → ∀ q ∈ T.erase p, ¬q.On i := fun i hi oi q hq oq => by
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    exact hne ((h.2 i hi).unique ⟨hq, oq⟩ ⟨hp, oi⟩)
  have rest : ∀ i < n + 1, ¬p.On i → ∃! q, q ∈ T.erase p ∧ q.On i := fun i hi no => by
    obtain ⟨q, ⟨hq, oq⟩, uq⟩ := h.2 i hi
    exact ⟨q, ⟨Finset.mem_erase.mpr ⟨fun e => no (e ▸ oq), hq⟩, oq⟩,
      fun r hr => uq r ⟨Finset.mem_of_mem_erase hr.1, hr.2⟩⟩
  rcases p with ⟨k, c⟩ | m
  · obtain rfl : n = k := on
    refine .inl ⟨c, fp.2, T.erase (.square n c), ⟨fun q hq => ?_, fun i hi => ?_⟩,
      (Finset.insert_erase hp).symm⟩
    · have f := h.1 q (Finset.mem_of_mem_erase hq)
      have := apart n (by omega) rfl q hq
      cases q <;> simp only [Piece.Fits, Piece.On] at f this ⊢ <;> omega
    · exact rest i (by omega) (by simp only [Piece.On]; omega)
  · have fp' : m + 1 < n + 1 := fp
    have on' : n = m ∨ n = m + 1 := on
    obtain rfl : n = m + 1 := by omega
    refine .inr ⟨m, rfl, T.erase (.domino m), ⟨fun q hq => ?_, fun i hi => ?_⟩,
      (Finset.insert_erase hp).symm⟩
    · have f := h.1 q (Finset.mem_of_mem_erase hq)
      have h1 := apart m (by omega) (.inl rfl) q hq
      have h2 := apart (m + 1) (by omega) (.inr rfl) q hq
      cases q <;> simp only [Piece.Fits, Piece.On] at f h1 h2 ⊢ <;> omega
    · exact rest i (by omega) (by simp only [Piece.On]; omega)

/-- The list contains all coverings and nothing else. -/
lemma mem_coveringList : ∀ {n : ℕ} {T : Finset Piece}, T ∈ coveringList a n ↔ IsCovering a n T
  | 0, T => by rw [coveringList, Finset.mem_singleton, isCovering_zero]
  | 1, T => by
    simp only [coveringList, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (isCovering_zero.mpr rfl).square hc
    · intro h
      obtain ⟨c, hc, S, hS, rfl⟩ | ⟨m, hm, -⟩ := h.last
      · rw [isCovering_zero.mp hS]
        exact ⟨c, hc, rfl⟩
      · omega
  | n + 2, T => by
    simp only [coveringList, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro (⟨c, S, ⟨hc, hS⟩, rfl⟩ | ⟨S, hS, rfl⟩)
      · exact (mem_coveringList.mp hS).square hc
      · exact (mem_coveringList.mp hS).domino
    · intro h
      obtain ⟨c, hc, S, hS, rfl⟩ | ⟨m, hm, S, hS, rfl⟩ := h.last
      · exact .inl ⟨c, S, ⟨hc, mem_coveringList.mpr hS⟩, rfl⟩
      · obtain rfl : n = m := by omega
        exact .inr ⟨S, mem_coveringList.mpr hS, rfl⟩

lemma square_notMem (h : IsCovering a n T) (c : ℕ) : Piece.square n c ∉ T := fun hp => by
  have : n < n ∧ _ := h.1 _ hp
  omega

lemma domino_notMem (h : IsCovering a n T) {m : ℕ} (hm : n ≤ m + 1) : Piece.domino m ∉ T :=
  fun hp => by
    have : m + 1 < n := h.1 _ hp
    omega

/-- The number of the coverings follows the rule of the numerators. -/
lemma card_coveringList : ∀ n, ((coveringList a n).card : ℤ) = P (fun k => (a k : ℤ)) n
  | 0 => rfl
  | 1 => by
    rw [coveringList, Finset.card_image_of_injective _ fun c d h => by simpa using h]
    simp [P]
  | n + 2 => by
    rw [coveringList, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
      Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, P,
      ← card_coveringList (n + 1), ← card_coveringList n]
    · push_cast; rfl
    · intro S hS S' hS' e
      have h := domino_notMem (mem_coveringList.mp hS) (Nat.le_succ n)
      have h' := domino_notMem (mem_coveringList.mp hS') (Nat.le_succ n)
      rw [← Finset.erase_insert h, ← Finset.erase_insert h']
      exact congrArg (Finset.erase · _) e
    · rintro ⟨c, S⟩ hS ⟨c', S'⟩ hS' e
      have hS := mem_coveringList.mp (Finset.mem_product.mp hS).2
      have hS' := mem_coveringList.mp (Finset.mem_product.mp hS').2
      change insert (Piece.square (n + 1) c) S = insert (Piece.square (n + 1) c') S' at e
      have hc : c = c' := by
        have : Piece.square (n + 1) c ∈ insert (Piece.square (n + 1) c') S' :=
          e ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h | h
        · simpa using h
        · exact absurd h (square_notMem hS' c)
      subst hc
      refine Prod.ext rfl ?_
      rw [← Finset.erase_insert (square_notMem hS c), ← Finset.erase_insert (square_notMem hS' c)]
      exact congrArg (Finset.erase · _) e
    · rw [Finset.disjoint_left]
      intro U h1 h2
      obtain ⟨⟨c, S⟩, hS, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨S', -, e⟩ := Finset.mem_image.mp h2
      have hS := mem_coveringList.mp (Finset.mem_product.mp hS).2
      have : Piece.domino n ∈ insert (Piece.square (n + 1) c) S := e ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with h | h
      · cases h
      · exact domino_notMem hS le_rfl h

/-- Coverings with a further property are counted in the list. -/
lemma ncard_coverings (p : Finset Piece → Prop) [DecidablePred p] :
    {T | IsCovering a n T ∧ p T}.ncard = ((coveringList a n).filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext T
  simp [mem_coveringList]

end Coverings

/-- The number of the ways to cover a strip of `n` cells with squares and dominoes, if there are
`a k` colours for a square on the cell `k` (the first cell is `0`) and one for a domino. -/
noncomputable def ways (a : ℕ → ℕ) (n : ℕ) : ℕ := {T : Finset Piece | IsCovering a n T}.ncard

lemma ways_eq (a : ℕ → ℕ) (n : ℕ) : (ways a n : ℤ) = P (fun k => (a k : ℤ)) n := by
  rw [← card_coveringList, ways, ← Set.ncard_coe_finset]
  congr 2
  ext T
  simp [mem_coveringList]

/-- `2`, `3` and `7` colours for a square on the first, second and third cell. -/
def colours : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | _ => 7

/-- `what-euclid-writes-down/coverings`: there are `8` and `51` coverings. -/
theorem coverings :
    -- the key
    (ways (fun _ => 1) 5 = 8 ∧ ways colours 3 = 51) ∧
    -- the first strip: the numbers for `1, …, 4` cells, and the rule
    (ways (fun _ => 1) 1 = 1 ∧ ways (fun _ => 1) 2 = 2 ∧ ways (fun _ => 1) 3 = 3 ∧
      ways (fun _ => 1) 4 = 5 ∧
      ∀ n, ways (fun _ => 1) (n + 2) = ways (fun _ => 1) (n + 1) + ways (fun _ => 1) n) ∧
    -- the second strip: no domino, a domino on the first two cells, a domino on the last two
    ({T | IsCovering colours 3 T ∧ (Piece.domino 0 ∉ T ∧ Piece.domino 1 ∉ T)}.ncard = 2 * 3 * 7 ∧
      {T | IsCovering colours 3 T ∧ Piece.domino 0 ∈ T}.ncard = 7 ∧
      {T | IsCovering colours 3 T ∧ Piece.domino 1 ∈ T}.ncard = 2 ∧ 2 * 3 * 7 + 7 + 2 = 51) ∧
    -- the numerator
    ((2 : ℝ) + 1 / (3 + 1 / 7) = 51 / 22 ∧ LowestTerms (value 2 [3, 7]) 51 22) ∧
    -- for all colours, the number of the coverings of `n + 1` cells is `p_n = P a (n + 1)`, and it
    -- stays the same if the strip is turned round
    (∀ (a : ℕ → ℕ) (n : ℕ), (ways a n : ℤ) = P (fun k => (a k : ℤ)) n) ∧
    (∀ (a : ℕ → ℕ) (n : ℕ), ways (fun k => a (n - k)) (n + 1) = ways a (n + 1)) := by
  have e (a : ℕ → ℕ) (n m : ℕ) (h : P (fun k => (a k : ℤ)) n = m) : ways a n = m := by
    exact_mod_cast (ways_eq a n).trans h
  refine ⟨⟨e _ _ _ (by norm_num [P]), e _ _ _ (by norm_num [P, colours])⟩,
    ⟨e _ _ _ (by norm_num [P]), e _ _ _ (by norm_num [P]), e _ _ _ (by norm_num [P]),
      e _ _ _ (by norm_num [P]), fun n => e _ _ _ ?_⟩,
    ⟨?_, ?_, ?_, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num [value, cf]⟩, ways_eq, fun a n => ?_⟩
  · push_cast
    rw [ways_eq, ways_eq, P]
    simp
  · rw [ncard_coverings]; decide +kernel
  · rw [ncard_coverings]; decide +kernel
  · rw [ncard_coverings]; decide +kernel
  · have := numerator_reversed (fun k => (a k : ℤ)) n
    rw [← ways_eq a, ← ways_eq fun k => a (n - k)] at this
    exact_mod_cast this

end Arche.Drills.Items.EuclidWritesDown
