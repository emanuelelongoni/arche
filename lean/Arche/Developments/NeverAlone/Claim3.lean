import Arche.Lessons.QuadraticForms.Product

set_option autoImplicit false

namespace Arche.Developments.NeverAlone.Claim3

open Arche.Lessons.QuadraticForms Shared Product TwoAdic

/-!
Certificate for the claim `m3` of `dev.nt.quadratic.product.never-alone`, stated in the section
"The law": the symbols of the pairs -1, p and 2, p and p, q and p, p.

A place is a prime or infinity. The symbol `(a, b)_v` is `symbol v a b`: it is 1 if
`z ^ 2 = a x ^ 2 + b y ^ 2` has a solution other than zero over the field that belongs to `v`, and -1
otherwise. Primes are elements of `Nat.Primes`.
-/

/-- The definition of the symbol. -/
theorem symbol_def (v : Place) (a b : ℚ) : symbol v a b = 1 ↔
    ∃ x y z : v.Completion, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 := hilb_one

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

/-- The pair -1, `p` at the place 2. -/
theorem neg_two (hp : (p : ℕ) ≠ 2) : symbol (.prime two) (-1) (p : ℕ) = 1 ↔ (p : ℕ) % 4 = 1 := by
  have t := atTwo (m := -1) (n := (p : ℕ)) (by simp)
    (by exact_mod_cast normOne two p (ne_two p hp).symm)
  have s : eps ((-1 : ℤ) : ℤ_[2]) = 1 := by
    rw [epsVal, show r ((-1 : ℤ) : ℤ_[2]) = 7 by rw [r, map_intCast]; decide]; decide
  rw [s, one_mul, sign_four (oddOf hp)] at t
  push_cast at t
  rw [t]
  by_cases h : (p : ℕ) % 4 = 1 <;> simp [h]

/-- The pair 2, `p` at the place 2. -/
theorem two_two (hp : (p : ℕ) ≠ 2) :
    symbol (.prime two) 2 (p : ℕ) = 1 ↔ (p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 7 := by
  have t := twoAtTwo (n := (p : ℕ)) (by exact_mod_cast normOne two p (ne_two p hp).symm)
  rw [omegaVal, Int.cast_natCast (R := ℤ_[2]), remainder] at t
  push_cast at t
  rw [t]
  have o := oddOf hp
  have c : (p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 3 ∨ (p : ℕ) % 8 = 5 ∨ (p : ℕ) % 8 = 7 := by omega
  rcases c with c | c | c | c <;> rw [c] <;> decide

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

/-- `(p, p) = (p, -1)` at every place. -/
theorem self (v : Place) : symbol v (p : ℕ) (p : ℕ) = symbol v (p : ℕ) (-1) := by
  have n : (((p : ℕ) : ℚ) : v.Completion) ≠ 0 :=
    Rat.cast_ne_zero.mpr (by exact_mod_cast p.2.ne_zero)
  unfold symbol
  rw [twist n, show -((((p : ℕ) : ℚ) : v.Completion) * ((p : ℕ) : ℚ)) =
    ((-1 : ℚ) : v.Completion) * (((p : ℕ) : ℚ) : v.Completion) ^ 2 by push_cast; ring,
    sqRight _ _ n]

/-- The claim `m3`. -/
theorem certificate (p q : Nat.Primes) (hp : (p : ℕ) ≠ 2) (hq : (q : ℕ) ≠ 2) (ne : p ≠ q) :
    -- the pair -1, p
    ((symbol (.prime p) (-1) (p : ℕ) = 1 ↔ IsSquare (-1 : ZMod p)) ∧
      (symbol (.prime two) (-1) (p : ℕ) = 1 ↔ (p : ℕ) % 4 = 1) ∧
      ∀ v, v ≠ .prime p → v ≠ .prime two → symbol v (-1) (p : ℕ) = 1) ∧
    -- the pair 2, p
    ((symbol (.prime p) 2 (p : ℕ) = 1 ↔ IsSquare (2 : ZMod p)) ∧
      (symbol (.prime two) 2 (p : ℕ) = 1 ↔ (p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 7) ∧
      ∀ v, v ≠ .prime p → v ≠ .prime two → symbol v 2 (p : ℕ) = 1) ∧
    -- the pair p, q
    ((symbol (.prime p) (p : ℕ) (q : ℕ) = 1 ↔ IsSquare ((q : ℕ) : ZMod p)) ∧
      (symbol (.prime q) (p : ℕ) (q : ℕ) = 1 ↔ IsSquare ((p : ℕ) : ZMod q)) ∧
      (symbol (.prime two) (p : ℕ) (q : ℕ) = -1 ↔ (p : ℕ) % 4 = 3 ∧ (q : ℕ) % 4 = 3) ∧
      ∀ v, v ≠ .prime p → v ≠ .prime q → v ≠ .prime two → symbol v (p : ℕ) (q : ℕ) = 1) ∧
    -- the pair p, p
    ∀ v, symbol v (p : ℕ) (p : ℕ) = symbol v (p : ℕ) (-1) := by
  have out {l r : Nat.Primes} (h : Place.prime l ≠ .prime r) : l ≠ r := fun e => h (e ▸ rfl)
  have pos (l : Nat.Primes) : (0 : ℚ) < (l : ℕ) := by exact_mod_cast l.2.pos
  refine ⟨⟨?_, neg_two p hp, fun v h h2 => ?_⟩, ⟨?_, two_two p hp, fun v h h2 => ?_⟩,
    ⟨?_, ?_, odd_two p q hp hq, fun v h k h2 => ?_⟩, self p⟩
  · simpa using at_self p hp (n := -1) (by simp)
  · cases v with
    | infinite => rw [symbolSwap]; exact symbolInfinite _ (pos p)
    | prime l =>
      exact unitPlace l (fun e => out h2 (Subtype.ext e)) (normNeg l) (normOne l p (out h))
  · simpa using at_self p hp (n := 2) (by exact_mod_cast normOne p two (ne_two p hp))
  · cases v with
    | infinite => exact symbolInfinite _ (by norm_num)
    | prime l =>
      exact unitPlace l (fun e => out h2 (Subtype.ext e)) (by exact_mod_cast normOne l two (out h2))
        (normOne l p (out h))
  · rw [symbolSwap]
    simpa using at_self p hp (n := (q : ℕ)) (by exact_mod_cast normOne p q ne)
  · simpa using at_self q hq (n := (p : ℕ)) (by exact_mod_cast normOne q p ne.symm)
  · cases v with
    | infinite => exact symbolInfinite _ (pos p)
    | prime l =>
      exact unitPlace l (fun e => out h2 (Subtype.ext e)) (normOne l p (out h)) (normOne l q (out k))

end Arche.Developments.NeverAlone.Claim3
