import Arche.Lessons.QuadraticForms.Product

set_option autoImplicit false

namespace Arche.Developments.NeverAlone.Claim5

open Arche.Lessons.QuadraticForms Shared Product TwoAdic

/-!
Certificate for the claim `m5` of `dev.nt.quadratic.product.never-alone`, stated in the section
"The law from the formula". The proof uses the three symbols at single places and the assumption on
their product. It does not use the law of quadratic reciprocity.

A place is a prime or infinity. The symbol `(a, b)_v` is `symbol v a b`: it is 1 if
`z ^ 2 = a x ^ 2 + b y ^ 2` has a solution other than zero over the field that belongs to `v`, and -1
otherwise. Primes are elements of `Nat.Primes`.
-/

variable (p q : Nat.Primes)

/-- At an odd prime `p` the symbol of `n` and `p` tells whether `n` is a square modulo `p`. -/
theorem at_self (hp : (p : ℕ) ≠ 2) {n : ℤ} (hn : ‖((n : ℚ) : ℚ_[p])‖ = 1) :
    symbol (.prime p) n (p : ℕ) = 1 ↔ IsSquare (n : ZMod p) := by
  have h := atPrime p hp hn
  have ne : (n : ZMod p) ≠ 0 := by
    have u := legUnit hn
    rwa [Arche.Lessons.Padic.Squares.unitRed, map_intCast] at u
  rw [← legendreSym.eq_one_iff p ne, ← h, symbolSwap, Units.val_eq_one]

/-- The sign that belongs to an odd number modulo 4. -/
theorem sign_four {n : ℕ} (h : n % 2 = 1) : eps ((n : ℤ) : ℤ_[2]) = if n % 4 = 1 then 0 else 1 := by
  rw [Int.cast_natCast, epsVal, remainder]
  have c : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases c with c | c | c | c <;> rw [c]
  · rw [ite_eq_left (show n % 4 = 1 by omega)]; decide
  · rw [ite_eq_right (show ¬ n % 4 = 1 by omega)]; decide
  · rw [ite_eq_left (show n % 4 = 1 by omega)]; decide
  · rw [ite_eq_right (show ¬ n % 4 = 1 by omega)]; decide

/-- The pair `p`, `q` at the place 2. -/
theorem odd_two (hp : (p : ℕ) ≠ 2) (hq : (q : ℕ) ≠ 2) :
    symbol (.prime two) (p : ℕ) (q : ℕ) = -1 ↔ (p : ℕ) % 4 = 3 ∧ (q : ℕ) % 4 = 3 := by
  have t := atTwo (m := (p : ℕ)) (n := (q : ℕ))
    (by exact_mod_cast normOne two p (ne_two p hp).symm)
    (by exact_mod_cast normOne two q (ne_two q hq).symm)
  rw [sign_four (oddOf hp), sign_four (oddOf hq)] at t
  push_cast at t
  rw [t]
  have hp' := oddOf hp
  have hq' := oddOf hq
  have cp : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by omega
  have cq : (q : ℕ) % 4 = 1 ∨ (q : ℕ) % 4 = 3 := by omega
  rcases cp with h | h <;> rcases cq with k | k <;> rw [h, k] <;> decide

/-- The claim `m5`. -/
theorem certificate (p q : Nat.Primes) (hp : (p : ℕ) ≠ 2) (hq : (q : ℕ) ≠ 2) (ne : p ≠ q)
    -- the product formula for this pair
    (h : symbol (.prime p) (p : ℕ) (q : ℕ) * symbol (.prime q) (p : ℕ) (q : ℕ) *
      symbol (.prime two) (p : ℕ) (q : ℕ) = 1) :
    ((p : ℕ) % 4 = 1 ∨ (q : ℕ) % 4 = 1 →
      (IsSquare ((p : ℕ) : ZMod q) ↔ IsSquare ((q : ℕ) : ZMod p))) ∧
    ((p : ℕ) % 4 = 3 ∧ (q : ℕ) % 4 = 3 →
      Xor (IsSquare ((p : ℕ) : ZMod q)) (IsSquare ((q : ℕ) : ZMod p))) := by
  have sp : symbol (.prime p) (p : ℕ) (q : ℕ) = 1 ↔ IsSquare ((q : ℕ) : ZMod p) := by
    rw [symbolSwap]
    simpa using at_self p hp (n := (q : ℕ)) (by exact_mod_cast normOne p q ne)
  have sq : symbol (.prime q) (p : ℕ) (q : ℕ) = 1 ↔ IsSquare ((p : ℕ) : ZMod q) := by
    simpa using at_self q hq (n := (p : ℕ)) (by exact_mod_cast normOne q p ne.symm)
  have s2 := odd_two p q hp hq
  rw [← sp, ← sq]
  constructor
  · intro k
    have t : symbol (.prime two) (p : ℕ) (q : ℕ) = 1 :=
      (Int.units_eq_one_or _).resolve_right fun e => by have := s2.mp e; omega
    rw [t, mul_one] at h
    rcases Int.units_eq_one_or (symbol (.prime p) (p : ℕ) (q : ℕ)) with x | x <;>
      rcases Int.units_eq_one_or (symbol (.prime q) (p : ℕ) (q : ℕ)) with y | y <;>
      rw [x, y] at h ⊢ <;> revert h <;> decide
  · intro k
    rw [s2.mpr k] at h
    rcases Int.units_eq_one_or (symbol (.prime p) (p : ℕ) (q : ℕ)) with x | x <;>
      rcases Int.units_eq_one_or (symbol (.prime q) (p : ℕ) (q : ℕ)) with y | y <;>
      rw [x, y] at h ⊢ <;> revert h <;> decide

end Arche.Developments.NeverAlone.Claim5
