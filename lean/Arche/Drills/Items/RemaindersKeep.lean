import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Arche.Lessons.First.W8Division.Congruences

/-! Certificates for the fixed drills of
`dev.nt.division.linear-congruence.what-remainders-keep`.

`a ≡ b [ZMOD m]` is the congruence of integers modulo `m`, and `ZMod m` is the set of the classes
modulo `m`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.RemaindersKeep

open Arche.Lessons.First.W8Division.Congruences

/-- `what-remainders-keep/missing-digit`: the missing digit of `73 * 86 = 62z8` is `7`, and the sums
of the digits alone determine it. -/
theorem missing_digit :
    -- the key: the number with the digits `6, 2, z, 8` is the product exactly for `z = 7`
    (∀ z : ℕ, z < 10 → (73 * 86 = Nat.ofDigits 10 [8, z, 2, 6] ↔ z = 7)) ∧
    -- the sums of the digits already force it
    (∀ z : ℕ, z < 10 → ((7 + 3) * (8 + 6) ≡ 6 + 2 + z + 8 [MOD 9] ↔ z = 7)) ∧
    -- the explanation: a number is congruent to the sum of its digits
    (∀ n : ℕ, n ≡ (Nat.digits 10 n).sum [MOD 9]) ∧
    (73 ≡ 10 [MOD 9] ∧ 10 ≡ 1 [MOD 9] ∧ 86 ≡ 14 [MOD 9] ∧ 14 ≡ 5 [MOD 9] ∧ 73 * 86 ≡ 5 [MOD 9]) ∧
    (∀ z : ℤ, 6 + 2 + z + 8 = 16 + z ∧ 16 + z ≡ 7 + z [ZMOD 9] ∧
      (7 + z ≡ 5 [ZMOD 9] ↔ z ≡ -2 [ZMOD 9]) ∧ (z ≡ -2 [ZMOD 9] ↔ z ≡ 7 [ZMOD 9])) := by
  refine ⟨by decide, by decide, Nat.modEq_nine_digits_sum, by decide, fun z => ?_⟩
  simp only [Int.ModEq]
  omega

/-- The question `q` about integers can always be answered from the remainder modulo `12`: integers
with the same remainder have the same answer. -/
def Answerable {α : Type*} (q : ℤ → α) : Prop := ∀ a b : ℤ, a % 12 = b % 12 → q a = q b

/-- `what-remainders-keep/which-questions`: divisibility by `3` and the remainder modulo `4` can be
read from the remainder modulo `12`; divisibility by `8`, the last digit and being a square cannot. -/
theorem which_questions :
    -- the key; the last digit of an integer is that of its absolute value
    Answerable (fun x => 3 ∣ x) ∧ ¬ Answerable (fun x => 8 ∣ x) ∧
    ¬ Answerable (fun x => x.natAbs % 10) ∧ Answerable (fun x => x % 4) ∧
    ¬ Answerable (fun x => IsSquare x) ∧
    -- the explanation and the notes
    (∀ x k : ℤ, (3 ∣ x + 12 * k ↔ 3 ∣ x) ∧ (x + 12 * k) % 4 = x % 4) ∧
    ((3 : ℤ) ∣ 12 ∧ (4 : ℤ) ∣ 12) ∧
    ((8 : ℤ) % 12 = 20 % 12 ∧ (8 : ℤ) ∣ 8 ∧ ¬ (8 : ℤ) ∣ 20 ∧ 8 % 10 ≠ 20 % 10) ∧
    ((4 : ℤ) % 12 = 4 ∧ (28 : ℤ) % 12 = 4 ∧ IsSquare (4 : ℤ) ∧ ¬ IsSquare (28 : ℤ)) := by
  have s4 : IsSquare (4 : ℤ) := ⟨2, by norm_num⟩
  have s28 : ¬ IsSquare (28 : ℤ) := by
    rintro ⟨r, hr⟩
    have h1 : r < 6 := by nlinarith
    have h2 : -6 < r := by nlinarith
    interval_cases r <;> omega
  refine ⟨fun a b h => propext (by omega), fun H => ?_, fun H => ?_, fun a b h => ?_, fun H => ?_,
    fun x k => by omega, by norm_num, by norm_num, by norm_num, by norm_num, s4, s28⟩
  · have := H 8 20 (by norm_num)
    norm_num at this
  · have := H 8 20 (by norm_num)
    norm_num at this
  · change a % 4 = b % 4
    omega
  · exact s28 (Eq.mp (H 4 28 (by norm_num)) s4)

/-- The remainder modulo `4` shows that `n` is not a sum of two squares: no sum of two squares of
integers has the remainder of `n`. -/
def ExcludedModFour (n : ℤ) : Prop := ∀ x y : ℤ, ¬ x ^ 2 + y ^ 2 ≡ n [ZMOD 4]

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- `what-remainders-keep/not-two-squares`: the remainder modulo `4` excludes `103` and `1999`, and
neither `45`, which is a sum of two squares, nor `21`, which is not. -/
theorem not_two_squares :
    -- the key
    (¬ ExcludedModFour 45 ∧ ExcludedModFour 103 ∧ ¬ ExcludedModFour 21 ∧ ExcludedModFour 1999) ∧
    -- an excluded number is not a sum of two squares
    (∀ n : ℤ, ExcludedModFour n → ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = n) ∧
    -- the question and the explanation
    (∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧
    (∀ x y : ℤ, (x ^ 2 + y ^ 2) % 4 = 0 ∨ (x ^ 2 + y ^ 2) % 4 = 1 ∨ (x ^ 2 + y ^ 2) % 4 = 2) ∧
    ((45 : ℤ) % 4 = 1 ∧ (103 : ℤ) % 4 = 3 ∧ (21 : ℤ) % 4 = 1 ∧ (1999 : ℤ) % 4 = 3) ∧
    ((45 : ℤ) = 36 + 9 ∧ (36 : ℤ) = 6 ^ 2 ∧ (9 : ℤ) = 3 ^ 2) ∧
    ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 21 := by
  have sum : ∀ x y : ℤ, (x ^ 2 + y ^ 2) % 4 = 0 ∨ (x ^ 2 + y ^ 2) % 4 = 1 ∨
      (x ^ 2 + y ^ 2) % 4 = 2 := fun x y => by
    have := sq_mod_four x
    have := sq_mod_four y
    omega
  have three : ∀ n : ℤ, n % 4 = 3 → ExcludedModFour n := fun n hn x y h => by
    have := sum x y
    rw [Int.ModEq] at h
    omega
  refine ⟨⟨fun H => H 1 0 (by decide), three _ (by norm_num), fun H => H 1 0 (by decide),
    three _ (by norm_num)⟩, fun n H ⟨x, y, h⟩ => H x y (by rw [h]), sq_mod_four, sum, by norm_num,
    by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have hx1 : x < 5 := by nlinarith
  have hx2 : -5 < x := by nlinarith
  have hy1 : y < 5 := by nlinarith
  have hy2 : -5 < y := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-- The remainders on division by `m` that occur for squares of integers. -/
def squareRemainders (m : ℤ) : Set ℤ := {r | ∃ x : ℤ, x ^ 2 % m = r}

/-- It is enough to square the remainders `0, …, m - 1`. -/
theorem squareRemainders_eq {m : ℤ} (hm : 0 < m) :
    squareRemainders m = ((Finset.Ico 0 m).image fun x => x ^ 2 % m : Finset ℤ) := by
  ext r
  simp only [squareRemainders, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_Ico]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x % m, ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, (Int.mod_modEq x m).pow 2⟩
  · rintro ⟨x, -, h⟩
    exact ⟨x, h⟩

/-- `what-remainders-keep/how-many-squares`: `3`, `4` and `3` remainders occur for squares modulo
`5`, `7` and `8`. -/
theorem how_many_squares :
    -- the key
    ((squareRemainders 5).ncard = 3 ∧ (squareRemainders 7).ncard = 4 ∧
      (squareRemainders 8).ncard = 3) ∧
    -- the remainders
    (squareRemainders 5 = {0, 1, 4} ∧ squareRemainders 7 = {0, 1, 2, 4} ∧
      squareRemainders 8 = {0, 1, 4}) ∧
    -- the explanation
    ([0, 1, 2].map (fun x : ℤ => x ^ 2 % 5) = [0, 1, 4] ∧
      (3 : ℤ) ≡ -2 [ZMOD 5] ∧ (4 : ℤ) ≡ -1 [ZMOD 5]) ∧
    [0, 1, 2, 3].map (fun x : ℤ => x ^ 2 % 7) = [0, 1, 4, 2] ∧
    [0, 1, 2, 3, 4].map (fun x : ℤ => x ^ 2 % 8) = [0, 1, 4, 1, 0] ∧
    -- the note of the pile
    (∀ a : ℤ, (-a) ^ 2 = a ^ 2) := by
  have h5 := squareRemainders_eq (m := 5) (by norm_num)
  have h7 := squareRemainders_eq (m := 7) (by norm_num)
  have h8 := squareRemainders_eq (m := 8) (by norm_num)
  rw [show ((Finset.Ico 0 5).image fun x : ℤ => x ^ 2 % 5) = {0, 1, 4} by decide] at h5
  rw [show ((Finset.Ico 0 7).image fun x : ℤ => x ^ 2 % 7) = {0, 1, 2, 4} by decide] at h7
  rw [show ((Finset.Ico 0 8).image fun x : ℤ => x ^ 2 % 8) = {0, 1, 4} by decide] at h8
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by simpa using h5, by simpa using h7, by simpa using h8⟩, by decide,
    by decide, by decide, fun a => by ring⟩
  · rw [h5, Set.ncard_coe_finset]; rfl
  · rw [h7, Set.ncard_coe_finset]; rfl
  · rw [h8, Set.ncard_coe_finset]; rfl

/-- The classes modulo `m` all of whose members satisfy `P`. -/
def classesOf (m : ℕ) (P : ℤ → Prop) : Set (ZMod m) := {X | ∀ x : ℤ, (x : ZMod m) = X → P x}

/-- If congruent integers satisfy `P` together, the classes that satisfy `P` are those of the
remainders `0, …, m - 1` that satisfy `P`, and there are as many. -/
theorem classesOf_eq {m : ℕ} (hm : 1 ≤ m) {P : ℤ → Prop} [DecidablePred P]
    (hP : ∀ a b : ℤ, a ≡ b [ZMOD m] → P a → P b) :
    classesOf m P = (((Finset.Ico (0 : ℤ) m).filter P).image (Int.cast : ℤ → ZMod m) :
      Finset (ZMod m)) ∧
    (classesOf m P).ncard = ((Finset.Ico (0 : ℤ) m).filter P).card := by
  have hm0 : (0 : ℤ) < m := by omega
  have e : classesOf m P = (((Finset.Ico (0 : ℤ) m).filter P).image (Int.cast : ℤ → ZMod m) :
      Finset (ZMod m)) := by
    ext X
    simp only [classesOf, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective X
      have hx : ((x % m : ℤ) : ZMod m) = x :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq x m)
      exact ⟨x % m, ⟨⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩, h _ hx⟩, hx⟩
    · rintro ⟨r, ⟨-, hr⟩, rfl⟩ x hx
      exact hP r x ((ZMod.intCast_eq_intCast_iff _ _ _).mp hx.symm) hr
  refine ⟨e, ?_⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
  have := (ZMod.intCast_eq_intCast_iff _ _ _).mp hab
  rwa [Int.ModEq, Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt hb.1.1 hb.1.2] at this

/-- Congruent integers solve a linear congruence together. -/
theorem solution_congr {m c b : ℤ} (x y : ℤ) (h : x ≡ y [ZMOD m]) (hx : c * x ≡ b [ZMOD m]) :
    c * y ≡ b [ZMOD m] := (h.symm.mul_left c).trans hx

/-- The rule: `gcd(c, m)` classes if it divides `b`, and otherwise none. -/
theorem count_classes {m : ℕ} (hm : 1 ≤ m) (b c : ℤ) :
    ((Int.gcd c m : ℤ) ∣ b → (classesOf m fun x => c * x ≡ b [ZMOD m]).ncard = Int.gcd c m) ∧
    (¬ (Int.gcd c m : ℤ) ∣ b → (classesOf m fun x => c * x ≡ b [ZMOD m]).ncard = 0) := by
  rw [(classesOf_eq hm solution_congr).2]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (solvable_iff m b c).mpr h
    exact count (by exact_mod_cast hm) hx
  · intro h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hx => h ((solvable_iff m b c).mp ⟨x, hx⟩)

/-- `what-remainders-keep/classes-of-solutions`: the four congruences modulo `15` have `0`, `1`, `3`
and `5` classes of solutions, by the rule with the greatest common divisor. -/
theorem classes_of_solutions :
    -- the key
    ((classesOf 15 fun x => 6 * x ≡ 4 [ZMOD 15]).ncard = 0 ∧
      (classesOf 15 fun x => 4 * x ≡ 7 [ZMOD 15]).ncard = 1 ∧
      (classesOf 15 fun x => 12 * x ≡ 9 [ZMOD 15]).ncard = 3 ∧
      (classesOf 15 fun x => 10 * x ≡ 5 [ZMOD 15]).ncard = 5) ∧
    -- the rule, for every modulus
    (∀ m : ℕ, 1 ≤ m → ∀ b c : ℤ,
      ((Int.gcd c m : ℤ) ∣ b → (classesOf m fun x => c * x ≡ b [ZMOD m]).ncard = Int.gcd c m) ∧
      (¬ (Int.gcd c m : ℤ) ∣ b → (classesOf m fun x => c * x ≡ b [ZMOD m]).ncard = 0)) ∧
    -- the explanation
    (Int.gcd 6 15 = 3 ∧ Int.gcd 4 15 = 1 ∧ Int.gcd 12 15 = 3 ∧ Int.gcd 10 15 = 5) ∧
    (¬ (3 : ℤ) ∣ 4 ∧ (3 : ℤ) ∣ 9 ∧ (5 : ℤ) ∣ 5) ∧
    (classesOf 15 fun x => 12 * x ≡ 9 [ZMOD 15]) = {2, 7, 12} := by
  have h15 : 1 ≤ 15 := by norm_num
  refine ⟨⟨(count_classes h15 4 6).2 (by decide), (count_classes h15 7 4).1 (by decide),
    (count_classes h15 9 12).1 (by decide), (count_classes h15 5 10).1 (by decide)⟩,
    fun m hm b c => count_classes hm b c, by decide, by decide, ?_⟩
  refine (classesOf_eq (m := 15) h15 (solution_congr (c := 12) (b := 9))).1.trans ?_
  rw [show ((Finset.Ico (0 : ℤ) (15 : ℕ)).filter
    fun x => 12 * x ≡ 9 [ZMOD (15 : ℕ)]).image (Int.cast : ℤ → ZMod 15) = {2, 7, 12} by decide]
  simp

/-- `what-remainders-keep/what-may-be-cancelled`: from `10a ≡ 10b (mod 12)` follow `a ≡ b` modulo `6`
and modulo `3`, but neither `a ≡ b` nor `5a ≡ 5b` modulo `12`. -/
theorem what_may_be_cancelled :
    -- the key
    (¬ ∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] → a ≡ b [ZMOD 12]) ∧
    (∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] → a ≡ b [ZMOD 6]) ∧
    (∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] → a ≡ b [ZMOD 3]) ∧
    (¬ ∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] → 5 * a ≡ 5 * b [ZMOD 12]) ∧
    -- the explanation and the notes
    Int.gcd 10 12 = 2 ∧
    (∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] ↔ a ≡ b [ZMOD 6]) ∧
    ((10 * 0 : ℤ) ≡ 10 * 6 [ZMOD 12] ∧ ¬ (6 : ℤ) ≡ 0 [ZMOD 12] ∧ (5 * 6 : ℤ) = 30 ∧
      (30 : ℤ) ≡ 6 [ZMOD 12]) := by
  have key : ∀ a b : ℤ, 10 * a ≡ 10 * b [ZMOD 12] ↔ a ≡ b [ZMOD 6] := fun a b =>
    (cancel (m := 12) (by norm_num) a b 10).1
  exact ⟨fun H => absurd (H 0 6 (by decide)) (by decide), fun a b => (key a b).mp,
    fun a b h => ((key a b).mp h).of_dvd (by norm_num),
    fun H => absurd (H 0 6 (by decide)) (by decide), by decide, key, by decide⟩

/-- `what-remainders-keep/lost-solutions`: the first three lines are true and the fourth is false.
The solutions are the integers that are `3` modulo `5`, in four classes modulo `20`. -/
theorem lost_solutions :
    -- the first three lines
    (4 * 3 : ℤ) ≡ 12 [ZMOD 20] ∧
    (∀ x : ℤ, 4 * x ≡ 12 [ZMOD 20] ↔ 20 ∣ 4 * (x - 3)) ∧
    (∀ x : ℤ, 4 * x ≡ 12 [ZMOD 20] ↔ 5 ∣ x - 3) ∧
    -- the fourth line is false
    (¬ ∀ x : ℤ, 4 * x ≡ 12 [ZMOD 20] ↔ x ≡ 3 [ZMOD 20]) ∧
    -- the explanation
    (∀ x : ℤ, 4 * x ≡ 12 [ZMOD 20] ↔ x ≡ 3 [ZMOD 5]) ∧
    (classesOf 20 fun x => 4 * x ≡ 12 [ZMOD 20]) = {3, 8, 13, 18} ∧
    (classesOf 20 fun x => 4 * x ≡ 12 [ZMOD 20]).ncard = 4 ∧
    ((4 * 8 : ℤ) = 32 ∧ (32 : ℤ) ≡ 12 [ZMOD 20] ∧ ¬ (8 : ℤ) ≡ 3 [ZMOD 20]) ∧
    Int.gcd 4 20 = 4 := by
  have h20 : 1 ≤ 20 := by norm_num
  refine ⟨by decide, fun x => ?_, fun x => ?_, fun H => absurd ((H 8).mp (by decide)) (by decide),
    fun x => ?_, ?_, (count_classes h20 12 4).1 (by decide), by decide, by decide⟩
  · rw [Int.ModEq]; omega
  · rw [Int.ModEq]; omega
  · rw [Int.ModEq, Int.ModEq]; omega
  · refine (classesOf_eq (m := 20) h20 (solution_congr (c := 4) (b := 12))).1.trans ?_
    rw [show ((Finset.Ico (0 : ℤ) (20 : ℕ)).filter
      fun x => 4 * x ≡ 12 [ZMOD (20 : ℕ)]).image (Int.cast : ℤ → ZMod 20) = {3, 8, 13, 18} by decide]
    simp

/-- The integers `x` with `0 ≤ x < 60` that are `a` modulo `m` and `b` modulo `n`. -/
def belowSixty (a m b n : ℤ) : Set ℤ :=
  {x | (0 ≤ x ∧ x < 60) ∧ x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n]}

/-- `what-remainders-keep/how-many-below-sixty`: there are `3`, `5` and `0` such integers. -/
theorem how_many_below_sixty :
    -- the key
    ((belowSixty 1 4 2 5).ncard = 3 ∧ (belowSixty 1 4 3 6).ncard = 5 ∧
      (belowSixty 1 4 2 6).ncard = 0) ∧
    -- the integers
    (belowSixty 1 4 2 5 = {17, 37, 57} ∧ belowSixty 1 4 3 6 = {9, 21, 33, 45, 57} ∧
      belowSixty 1 4 2 6 = ∅) ∧
    -- the explanation: each of the first two pairs describes one class
    (IsCoprime (4 : ℤ) 5 ∧ ∀ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 5] ↔ x ≡ 17 [ZMOD 20]) ∧
    (Int.lcm 4 6 = 12 ∧ ∀ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 3 [ZMOD 6] ↔ x ≡ 9 [ZMOD 12]) ∧
    -- the parities
    ((∀ x : ℤ, x ≡ 1 [ZMOD 4] → Odd x) ∧ (∀ x : ℤ, x ≡ 3 [ZMOD 6] → Odd x) ∧
      ∀ x : ℤ, x ≡ 2 [ZMOD 6] → Even x) := by
  have h1 : belowSixty 1 4 2 5 = {17, 37, 57} := by
    ext x
    simp only [belowSixty, Int.ModEq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h2 : belowSixty 1 4 3 6 = {9, 21, 33, 45, 57} := by
    ext x
    simp only [belowSixty, Int.ModEq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h3 : belowSixty 1 4 2 6 = ∅ := by
    ext x
    simp only [belowSixty, Int.ModEq, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨-, h, h'⟩
      omega
    · exact False.elim
  refine ⟨⟨?_, ?_, by rw [h3, Set.ncard_empty]⟩, ⟨h1, h2, h3⟩,
    ⟨⟨-1, 1, by norm_num⟩, fun x => ?_⟩, ⟨by decide, fun x => ?_⟩, fun x h => ?_, fun x h => ?_,
    fun x h => ?_⟩
  · rw [h1, show ({17, 37, 57} : Set ℤ) = (({17, 37, 57} : Finset ℤ) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    rfl
  · rw [h2, show ({9, 21, 33, 45, 57} : Set ℤ) = (({9, 21, 33, 45, 57} : Finset ℤ) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    rfl
  · simp only [Int.ModEq]; omega
  · simp only [Int.ModEq]; omega
  · rw [Int.ModEq] at h; rw [Int.odd_iff]; omega
  · rw [Int.ModEq] at h; rw [Int.odd_iff]; omega
  · rw [Int.ModEq] at h; rw [Int.even_iff]; omega

/-- `what-remainders-keep/roots-of-one`: `2`, `4` and `4` classes modulo `7`, `15` and `8` have the
square `[1]`. -/
theorem roots_of_one :
    -- the key
    ({X : ZMod 7 | X ^ 2 = 1}.ncard = 2 ∧ {X : ZMod 15 | X ^ 2 = 1}.ncard = 4 ∧
      {X : ZMod 8 | X ^ 2 = 1}.ncard = 4) ∧
    -- the classes
    ({X : ZMod 7 | X ^ 2 = 1} = {1, -1} ∧ {X : ZMod 15 | X ^ 2 = 1} = {1, 4, 11, 14} ∧
      {X : ZMod 8 | X ^ 2 = 1} = {1, 3, 5, 7}) ∧
    -- modulo a prime, so modulo `7`, `3` and `5`, only `1` and `-1`
    (∀ x : ℤ, x ^ 2 - 1 = (x - 1) * (x + 1)) ∧
    (∀ p : ℕ, p.Prime → ∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD p] ↔ x ≡ 1 [ZMOD p] ∨ x ≡ -1 [ZMOD p]) ∧
    -- modulo `15` the condition is the one modulo `3` and modulo `5`
    (∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD 15] ↔ x ^ 2 ≡ 1 [ZMOD 3] ∧ x ^ 2 ≡ 1 [ZMOD 5]) ∧
    -- each choice of the two signs gives one class
    (∀ x : ℤ, (x ≡ 1 [ZMOD 3] ∧ x ≡ 1 [ZMOD 5] ↔ x ≡ 1 [ZMOD 15]) ∧
      (x ≡ 1 [ZMOD 3] ∧ x ≡ -1 [ZMOD 5] ↔ x ≡ 4 [ZMOD 15]) ∧
      (x ≡ -1 [ZMOD 3] ∧ x ≡ 1 [ZMOD 5] ↔ x ≡ 11 [ZMOD 15]) ∧
      (x ≡ -1 [ZMOD 3] ∧ x ≡ -1 [ZMOD 5] ↔ x ≡ 14 [ZMOD 15])) ∧
    -- modulo `8` exactly the odd numbers
    (∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD 8] ↔ Odd x) := by
  have h7 : {X : ZMod 7 | X ^ 2 = 1} = (({1, -1} : Finset (ZMod 7)) : Set (ZMod 7)) := by
    ext X; revert X; simp only [Set.mem_ofPred_eq, Finset.mem_coe]; decide
  have h15 : {X : ZMod 15 | X ^ 2 = 1} = (({1, 4, 11, 14} : Finset (ZMod 15)) : Set (ZMod 15)) := by
    ext X; revert X; simp only [Set.mem_ofPred_eq, Finset.mem_coe]; decide
  have h8 : {X : ZMod 8 | X ^ 2 = 1} = (({1, 3, 5, 7} : Finset (ZMod 8)) : Set (ZMod 8)) := by
    ext X; revert X; simp only [Set.mem_ofPred_eq, Finset.mem_coe]; decide
  refine ⟨⟨by rw [h7, Set.ncard_coe_finset]; rfl, by rw [h15, Set.ncard_coe_finset]; rfl,
    by rw [h8, Set.ncard_coe_finset]; rfl⟩, ⟨by simpa using h7, by simpa using h15,
    by simpa using h8⟩, fun x => by ring, fun p hp x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have e : ∀ a b : ℤ, a ≡ b [ZMOD p] ↔ (p : ℤ) ∣ a - b := fun a b =>
      Int.modEq_comm.trans Int.modEq_iff_dvd
    rw [e, e, e, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, sub_neg_eq_add]
    exact (Nat.prime_iff_prime_int.mp hp).dvd_mul
  · simp only [Int.ModEq]; omega
  · simp only [Int.ModEq]; omega
  · rw [Int.ModEq, Int.odd_iff]
    have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨
      x % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h] <;> omega

end Arche.Drills.Items.RemaindersKeep
