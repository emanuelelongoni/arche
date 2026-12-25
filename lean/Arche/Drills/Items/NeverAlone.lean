import Arche.Drills.Items.EverySecondNumber
import Arche.Lessons.QuadraticForms.Product
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NeverAlone

/-!
Certificates for the drills of
`library/drills/dev.nt.quadratic.product.never-alone.yaml`.

A place is a prime number or `∞`, and `v.Completion` is `ℚ_p` or `ℝ`. `FailsAt v a b` says in the
words of the drills that `z² = ax² + by²` has only the solution zero there.
-/

open Arche.Lessons.QuadraticForms Shared OddPrimes TwoAdic PadicInt

/-- The equation `z² = ax² + by²` fails at the place `v`: it has only the solution zero in `ℚ_p` if
`v` is a prime `p`, and in the real numbers if `v` is `∞`. -/
def FailsAt (v : Place) (a b : ℚ) : Prop :=
  ∀ x y z : v.Completion, z ^ 2 = (a : v.Completion) * x ^ 2 + (b : v.Completion) * y ^ 2 →
    x = 0 ∧ y = 0 ∧ z = 0

/-- The place that belongs to a prime number. -/
abbrev at' (p : ℕ) (h : p.Prime := by norm_num) : Place := .prime ⟨p, h⟩

/-- An equation fails at a place exactly if its Hilbert symbol there is `-1`. -/
theorem fails_iff (v : Place) (a b : ℚ) : FailsAt v a b ↔ symbol v a b = -1 := by
  rw [symbol, hilb_neg]
  constructor
  · rintro h ⟨x, y, z, ne, e⟩
    obtain ⟨rfl, rfl, rfl⟩ := h x y z e
    exact ne rfl
  · intro h x y z e
    by_contra n
    exact h ⟨x, y, z, by simpa only [ne_eq, Prod.mk.injEq] using n, e⟩

/-- An equation does not fail at a place exactly if its Hilbert symbol there is `1`. -/
theorem not_fails_iff (v : Place) (a b : ℚ) : ¬ FailsAt v a b ↔ symbol v a b = 1 := by
  rw [fails_iff, ← Int.units_ne_iff_eq_neg, not_not]

/-- The two numbers may be exchanged. -/
theorem fails_swap (v : Place) (a b : ℚ) : FailsAt v a b ↔ FailsAt v b a := by
  rw [fails_iff, fails_iff, Product.symbolSwap]

/-- An equation fails at `∞` exactly if both numbers are negative. -/
theorem at_infinity (a b : ℚ) : FailsAt .infinite a b ↔ a < 0 ∧ b < 0 := by
  rw [fails_iff, symbol_infinite, real, Rat.cast_lt_zero, Rat.cast_lt_zero]

/-- An integer that `p` does not divide is a unit of `ℤ_p`. -/
theorem unit_of {p : ℕ} [Fact p.Prime] {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : IsUnit (n : ℤ_[p]) :=
  (Arche.Lessons.Padic.Squares.unitRed _).mpr
    (by rwa [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

/-- At an odd prime that divides neither of two integers, the equation does not fail. -/
theorem at_units (p : Nat.Primes) (odd : (p : ℕ) ≠ 2) {a b : ℤ} (ha : ¬ ((p : ℕ) : ℤ) ∣ a)
    (hb : ¬ ((p : ℕ) : ℤ) ∣ b) : ¬ FailsAt (.prime p) a b := by
  rw [not_fails_iff, symbol_prime]
  have h := units (p := p) odd (unit_of ha) (unit_of hb)
  simpa using h

/-- If an odd prime `p` divides the second integer exactly once and does not divide the first one,
then the equation fails at `p` exactly if the first one is not a square modulo `p`. -/
theorem at_divisor (p : Nat.Primes) (odd : (p : ℕ) ≠ 2) {a m : ℤ} (ha : ¬ ((p : ℕ) : ℤ) ∣ a)
    (hm : ¬ ((p : ℕ) : ℤ) ∣ m) :
    FailsAt (.prime p) a (((p : ℕ) * m : ℤ) : ℚ) ↔ ¬ IsSquare (a : ZMod p) := by
  rw [← not_iff_not, not_fails_iff, not_not, symbol_prime]
  have h := units (p := p) odd (unit_of hm) (unit_of ha)
  have k := primeUnit (p := p) odd (unit_of ha)
  have e : hilb ((a : ℚ) : ℚ_[p]) ((((p : ℕ) * m : ℤ) : ℚ) : ℚ_[p]) = leg (a : ℤ_[p]) := by
    rw [swap, ← k]
    push_cast
    rw [Formulas.padicMul pNe (by simpa using unitNe (unit_of hm))
      (by simpa using unitNe (unit_of ha))]
    simp only [PadicInt.coe_intCast] at h ⊢
    rw [h, mul_one]
  rw [e, leg_one, map_intCast]

/-- The places at which an equation fails are finitely many, and their number is even. -/
theorem even_failures (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    {v | FailsAt v a b}.Finite ∧ Even {v | FailsAt v a b}.ncard := by
  classical
  obtain ⟨f, e⟩ := Product.good a b ha hb
  have s : {v | FailsAt v a b} = Function.mulSupport fun v => symbol v a b := by
    ext v
    rw [Set.mem_ofPred_eq, Function.mem_mulSupport, Ne, ← not_fails_iff, not_not]
  rw [s]
  refine ⟨f, ?_⟩
  rw [finprod_eq_prod _ f, Finset.prod_congr rfl (g := fun _ => (-1 : ℤˣ)), Finset.prod_const] at e
  · rw [Set.ncard_eq_toFinset_card _ f]
    exact (neg_one_pow_eq_one_iff_even (by decide)).mp e
  · intro v hv
    exact Int.units_ne_iff_eq_neg.mp (by simpa using hv)

/-- `21` is `5` times a square in `ℚ_2`, and `-3` is `5` times a square there. -/
theorem five_times : IsSquare ((21 : ℚ_[2]) / 5) ∧ IsSquare ((-3 : ℚ_[2]) / 5) := by
  constructor
  · refine (sim_iff_mul (by norm_num)).mpr ?_
    have h := EverySecondNumber.square_at_two 105 (by decide)
    push_cast at h
    convert h using 1; norm_num
  · refine (sim_iff_mul (by norm_num)).mpr ?_
    have h := EverySecondNumber.square_at_two (-15) (by decide)
    push_cast at h
    convert h using 1; norm_num

/-- `.../minus-one-and-twenty-one`: among `∞`, `2`, `3`, `5`, `7` the equation `z² = -x² + 21y²`
fails exactly at `3` and `7`, and it fails at no other place at all. With the reasons of the
explanation, and the rules of the note for all integers: at `∞` an equation fails exactly if both
numbers are negative, at an odd prime that divides neither number it does not fail, and at an odd
prime that divides one of them once and not the other it fails exactly if the other one is not a
square modulo this prime. -/
theorem minus_one_and_twenty_one :
    (¬ FailsAt .infinite (-1) 21 ∧ ¬ FailsAt (at' 2) (-1) 21 ∧ FailsAt (at' 3) (-1) 21 ∧
      ¬ FailsAt (at' 5) (-1) 21 ∧ FailsAt (at' 7) (-1) 21) ∧
    {v | FailsAt v (-1) 21} = {at' 3, at' 7} ∧
    (IsSquare ((21 : ℚ_[2]) / 5) ∧ (1 : ℚ) ^ 2 = -1 * 2 ^ 2 + 5 * 1 ^ 2) ∧
    (¬ IsSquare (-1 : ZMod 3) ∧ ¬ IsSquare (-1 : ZMod 7)) ∧
    (∀ a b : ℚ, FailsAt .infinite a b ↔ a < 0 ∧ b < 0) ∧
    (∀ (p : Nat.Primes) (a b : ℤ), (p : ℕ) ≠ 2 → ¬ ((p : ℕ) : ℤ) ∣ a → ¬ ((p : ℕ) : ℤ) ∣ b →
      ¬ FailsAt (.prime p) a b) ∧
    (∀ (p : Nat.Primes) (a m : ℤ), (p : ℕ) ≠ 2 → ¬ ((p : ℕ) : ℤ) ∣ a → ¬ ((p : ℕ) : ℤ) ∣ m →
      (FailsAt (.prime p) a (((p : ℕ) * m : ℤ) : ℚ) ↔ ¬ IsSquare (a : ZMod p)) ∧
      (FailsAt (.prime p) (((p : ℕ) * m : ℤ) : ℚ) a ↔ ¬ IsSquare (a : ZMod p))) := by
  have i : ¬ FailsAt .infinite (-1) 21 := by rw [at_infinity]; norm_num
  have two : ¬ FailsAt (at' 2) (-1) 21 := by
    rw [not_fails_iff]
    change hilb (((-1 : ℚ)) : ℚ_[2]) ((21 : ℚ) : ℚ_[2]) = 1
    push_cast
    rw [simRight five_times.1 (by norm_num) (by norm_num)]
    exact hilb_one.mpr ⟨2, 1, 1, by simp, by norm_num⟩
  have three : FailsAt (at' 3) (-1) 21 := by
    have h := (at_divisor ⟨3, by norm_num⟩ (by decide) (a := -1) (m := 7) (by decide)
      (by decide)).mpr (by decide)
    norm_num at h; exact h
  have seven : FailsAt (at' 7) (-1) 21 := by
    have h := (at_divisor ⟨7, by norm_num⟩ (by decide) (a := -1) (m := 3) (by decide)
      (by decide)).mpr (by decide)
    norm_num at h; exact h
  have rest (p : Nat.Primes) (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) (h7 : (p : ℕ) ≠ 7) :
      ¬ FailsAt (.prime p) (-1) 21 := by
    have h := at_units p h2 (a := -1) (b := 21)
      (by rw [dvd_neg]; exact_mod_cast p.2.one_lt.ne' ∘ Nat.dvd_one.mp)
      (by
        intro d
        have d' : (p : ℕ) ∣ 3 * 7 := by exact_mod_cast d
        rcases p.2.dvd_mul.mp d' with d | d
        · exact h3 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp d)
        · exact h7 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp d))
    norm_num at h; exact h
  refine ⟨⟨i, two, three, rest ⟨5, by norm_num⟩ (by decide) (by decide) (by decide), seven⟩, ?_,
    ⟨five_times.1, by norm_num⟩, ⟨by decide, by decide⟩, at_infinity,
    fun p a b h ha hb => at_units p h ha hb, fun p a m h ha hm =>
      ⟨at_divisor p h ha hm, (fails_swap _ _ _).trans (at_divisor p h ha hm)⟩⟩
  ext v
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro f
    cases v with
    | infinite => exact absurd f i
    | prime p =>
      by_cases h2 : (p : ℕ) = 2
      · obtain rfl : p = ⟨2, by norm_num⟩ := Subtype.ext h2
        exact absurd f two
      by_contra n
      rw [not_or] at n
      exact rest p h2 (fun e => n.1 (congrArg Place.prime (Subtype.ext e)))
        (fun e => n.2 (congrArg Place.prime (Subtype.ext e))) f
  · rintro (rfl | rfl)
    · exact three
    · exact seven

/-- `.../both-negative`: among `∞`, `2`, `3`, `5` the equation `z² = -3x² - 5y²` fails exactly at `∞`
and `5`, and it fails at no other place at all. With the reasons of the explanation: `-5` is `1`
modulo `3`, `-3` is `2` modulo `5`, where the squares other than `0` are `1` and `4`, and in `ℚ_2` the
number `-3` is `5` times a square. -/
theorem both_negative :
    (FailsAt .infinite (-3) (-5) ∧ ¬ FailsAt (at' 2) (-3) (-5) ∧ ¬ FailsAt (at' 3) (-3) (-5) ∧
      FailsAt (at' 5) (-3) (-5)) ∧
    {v | FailsAt v (-3) (-5)} = {.infinite, at' 5} ∧
    ((-5 : ZMod 3) = 1 ∧ (-3 : ZMod 5) = 2 ∧
      ∀ x : ZMod 5, x ≠ 0 → (IsSquare x ↔ x = 1 ∨ x = 4)) ∧
    (IsSquare ((-3 : ℚ_[2]) / 5) ∧ (0 : ℚ) ^ 2 = 5 * 1 ^ 2 + -5 * 1 ^ 2) := by
  have i : FailsAt .infinite (-3) (-5) := by rw [at_infinity]; norm_num
  have two : ¬ FailsAt (at' 2) (-3) (-5) := by
    rw [not_fails_iff]
    change hilb (((-3 : ℚ)) : ℚ_[2]) ((-5 : ℚ) : ℚ_[2]) = 1
    push_cast
    rw [simLeft five_times.2 (by norm_num) (by norm_num)]
    exact negSelf 5
  have three : ¬ FailsAt (at' 3) (-3) (-5) := by
    have h := (at_divisor ⟨3, by norm_num⟩ (by decide) (a := -5) (m := -1) (by decide)
      (by decide)).not.mpr (not_not.mpr (by decide))
    rw [fails_swap] at h
    norm_num at h; exact h
  have five : FailsAt (at' 5) (-3) (-5) := by
    have h := (at_divisor ⟨5, by norm_num⟩ (by decide) (a := -3) (m := -1) (by decide)
      (by decide)).mpr (by decide)
    norm_num at h; exact h
  refine ⟨⟨i, two, three, five⟩, ?_, ⟨by decide, by decide, by decide⟩, five_times.2, by norm_num⟩
  ext v
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro f
    cases v with
    | infinite => exact .inl rfl
    | prime p =>
      by_cases h2 : (p : ℕ) = 2
      · obtain rfl : p = ⟨2, by norm_num⟩ := Subtype.ext h2
        exact absurd f two
      by_cases h3 : (p : ℕ) = 3
      · obtain rfl : p = ⟨3, by norm_num⟩ := Subtype.ext h3
        exact absurd f three
      by_cases h5 : (p : ℕ) = 5
      · exact .inr (congrArg Place.prime (Subtype.ext h5))
      have h := at_units p h2 (a := -3) (b := -5)
        (by
          rw [dvd_neg]
          exact fun d => h3 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (by exact_mod_cast d)))
        (by
          rw [dvd_neg]
          exact fun d => h5 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (by exact_mod_cast d)))
      norm_num at h
      exact absurd f h
  · rintro (rfl | rfl)
    · exact i
    · exact five

/-- The set of all primes that leave the remainder `3` modulo `4`, as a set of places. -/
def ThreeModFour : Set Place := {v | ∃ p : Nat.Primes, v = .prime p ∧ (p : ℕ) % 4 = 3}

/-- There are infinitely many primes that leave the remainder `3` modulo `4`. -/
theorem threeModFour_infinite : ThreeModFour.Infinite := by
  have h := Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3) (by decide)
  intro f
  apply h
  refine (f.preimage (f := fun p : Nat.Primes => Place.prime p)
    (fun _ _ _ _ e => Place.prime.inj e)).image (fun p : Nat.Primes => (p : ℕ)) |>.subset ?_
  rintro p ⟨hp, e⟩
  refine ⟨⟨p, hp⟩, ⟨⟨p, hp⟩, rfl, ?_⟩, rfl⟩
  exact (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by exact_mod_cast e)

/-- `.../impossible-sets`: no equation `z² = ax² + by²` with fractions `a, b ≠ 0` fails exactly at
`3`, or exactly at `∞, 5, 7`, or exactly at the primes with the remainder `3` modulo `4`. The equation
`z² = 2x² + 3y²` fails exactly at `2` and `3`, and `z² = x² + y²` fails nowhere. For all fractions
`a, b ≠ 0` the number of places at which the equation fails is finite and even. -/
theorem impossible_sets :
    (¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ {v | FailsAt v a b} = {at' 3}) ∧
    (∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ {v | FailsAt v a b} = {at' 2, at' 3}) ∧
    (¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ {v | FailsAt v a b} = {.infinite, at' 5, at' 7}) ∧
    (∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ {v | FailsAt v a b} = ∅) ∧
    (¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ {v | FailsAt v a b} = ThreeModFour) ∧
    (∀ a b : ℚ, a ≠ 0 → b ≠ 0 →
      {v | FailsAt v a b}.Finite ∧ Even {v | FailsAt v a b}.ncard) ∧
    ThreeModFour.Infinite ∧
    {v | FailsAt v 2 3} = {at' 2, at' 3} ∧ {v | FailsAt v 1 1} = ∅ := by
  have A : {v | FailsAt v 2 3} = {at' 2, at' 3} := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro f
      cases v with
      | infinite => exact absurd ((at_infinity _ _).mp f).1 (by norm_num)
      | prime p =>
        by_cases h2 : (p : ℕ) = 2
        · exact .inl (congrArg Place.prime (Subtype.ext h2))
        by_cases h3 : (p : ℕ) = 3
        · exact .inr (congrArg Place.prime (Subtype.ext h3))
        have h := at_units p h2 (a := 2) (b := 3)
          (fun d => h2 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (by exact_mod_cast d)))
          (fun d => h3 ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (by exact_mod_cast d)))
        norm_num at h
        exact absurd f h
    · rintro (rfl | rfl)
      · rw [fails_iff]
        change hilb ((2 : ℚ) : ℚ_[2]) ((3 : ℚ) : ℚ_[2]) = -1
        exact_mod_cast EverySecondNumber.symbols_at_two.1.2.2.1
      · have h := (at_divisor ⟨3, by norm_num⟩ (by decide) (a := 2) (m := 1) (by decide)
          (by decide)).mpr (by decide)
        norm_num at h; exact h
  have B : {v | FailsAt v 1 1} = ∅ := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_fails_iff]
    exact ofSquare _ ⟨1, by simp⟩
  refine ⟨?_, ⟨2, 3, by norm_num, by norm_num, A⟩, ?_, ⟨1, 1, by norm_num, by norm_num, B⟩, ?_,
    even_failures, threeModFour_infinite, A, B⟩
  · rintro ⟨a, b, ha, hb, e⟩
    have h := (even_failures a b ha hb).2
    rw [e, Set.ncard_singleton] at h
    exact absurd h (by decide)
  · rintro ⟨a, b, ha, hb, e⟩
    have h := (even_failures a b ha hb).2
    rw [e, Set.ncard_eq_three.mpr ⟨.infinite, at' 5, at' 7, by simp, by simp,
      fun e => absurd (congrArg Subtype.val (Place.prime.inj e)) (by decide), rfl⟩] at h
    exact absurd h (by decide)
  · rintro ⟨a, b, ha, hb, e⟩
    exact threeModFour_infinite (e ▸ (even_failures a b ha hb).1)

local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- `.../squares-modulo-101`: `5` and `13` are squares modulo the prime `101`, and `7` and `11` are
not. With the steps of the explanation: an odd prime `q ≠ 101` is a square modulo `101` exactly if
`101` is one modulo `q`, and the remainders and squares modulo `5`, `7`, `11` and `13`. And with the
way of the note: `z² = qx² + 101y²` can fail only at `q` and at `101`, at `q` exactly if `101` is not a
square modulo `q`, and at `101` exactly if `q` is not a square modulo `101`. -/
theorem squares_modulo_101 :
    (Nat.Prime 101 ∧ IsSquare (5 : ZMod 101) ∧ ¬ IsSquare (7 : ZMod 101) ∧
      ¬ IsSquare (11 : ZMod 101) ∧ IsSquare (13 : ZMod 101)) ∧
    101 % 4 = 1 ∧
    (∀ q : Nat.Primes, (q : ℕ) ≠ 2 → (q : ℕ) ≠ 101 →
      (IsSquare ((q : ℕ) : ZMod 101) ↔ IsSquare (101 : ZMod q))) ∧
    ((101 : ZMod 5) = 1 ∧
      ((101 : ZMod 7) = 3 ∧ ∀ x : ZMod 7, x ≠ 0 → (IsSquare x ↔ x = 1 ∨ x = 2 ∨ x = 4)) ∧
      ((101 : ZMod 11) = 2 ∧
        ∀ x : ZMod 11, x ≠ 0 → (IsSquare x ↔ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9)) ∧
      ((101 : ZMod 13) = 10 ∧ (10 : ℤ) = 6 ^ 2 - 26 ∧ (26 : ZMod 13) = 0)) ∧
    (∀ q : Nat.Primes, (q : ℕ) ≠ 2 → (q : ℕ) ≠ 101 →
      {v | FailsAt v (q : ℕ) 101} ⊆ {.prime q, at' 101} ∧
      (FailsAt (.prime q) (q : ℕ) 101 ↔ ¬ IsSquare (101 : ZMod q)) ∧
      (FailsAt (at' 101) (q : ℕ) 101 ↔ ¬ IsSquare ((q : ℕ) : ZMod 101))) := by
  have law (q : Nat.Primes) (h2 : (q : ℕ) ≠ 2) :
      IsSquare ((q : ℕ) : ZMod 101) ↔ IsSquare (101 : ZMod q) := by
    exact_mod_cast ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 101) (q := q)
      (by norm_num) h2
  refine ⟨⟨by norm_num, ⟨45, by decide⟩, ?_, ?_, ⟨35, by decide⟩⟩, by norm_num,
    fun q h _ => law q h, ⟨by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide,
      by norm_num, by decide⟩, fun q h2 h => ⟨?_, ?_, ?_⟩⟩
  · exact fun s => absurd ((law ⟨7, by norm_num⟩ (by decide)).mp (by exact_mod_cast s)) (by decide)
  · exact fun s => absurd ((law ⟨11, by norm_num⟩ (by decide)).mp (by exact_mod_cast s)) (by decide)
  · intro v f
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Set.mem_ofPred_eq] at f
    cases v with
    | infinite => exact absurd ((at_infinity _ _).mp f).2 (by norm_num)
    | prime p =>
      by_cases p2 : (p : ℕ) = 2
      · obtain rfl : p = ⟨2, by norm_num⟩ := Subtype.ext p2
        refine absurd f ((not_fails_iff _ _ _).mpr ?_)
        have u : IsUnit (((q : ℕ) : ℤ) : ℤ_[2]) := unit_of fun d =>
          h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two q.2).mp (by exact_mod_cast d)).symm
        have k := five (u := 101) (by rw [r, map_ofNat]; decide) u
        change hilb (((q : ℕ) : ℚ) : ℚ_[2]) ((101 : ℚ) : ℚ_[2]) = 1
        rw [swap]
        exact_mod_cast k
      by_contra n
      rw [not_or] at n
      have k := at_units p p2 (a := ((q : ℕ) : ℤ)) (b := 101)
        (fun d => n.1 (congrArg Place.prime (Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (by exact_mod_cast d)))))
        (fun d => n.2 (congrArg Place.prime (Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (by exact_mod_cast d)))))
      exact k (by exact_mod_cast f)
  · have k := at_divisor q h2 (a := 101) (m := 1)
      (fun d => h ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).mp (by exact_mod_cast d)))
      (fun d => q.2.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast d)))
    rw [fails_swap]
    simpa using k
  · have k := at_divisor ⟨101, by norm_num⟩ (by decide) (a := ((q : ℕ) : ℤ)) (m := 1)
      (fun d => h ((Nat.prime_dvd_prime_iff_eq (by norm_num) q.2).mp (by exact_mod_cast d)).symm)
      (by decide)
    simpa using k

end Arche.Drills.Items.NeverAlone
