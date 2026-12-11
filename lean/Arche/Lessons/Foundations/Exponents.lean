import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.Exponents

variable {G : Type*} [Group G]

private theorem conjugatePower (a b : G) (n : ℤ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ :=
  (map_zpow (MulAut.conj a) b n).symm

-- grp.foundations.commuting-powers.proof-move-one-factor-at-a-time
private theorem movePastPower (a b : G) (h : a * b = b * a) (n : ℤ) :
    a * b ^ n = b ^ n * a := by
  have moveNat (k : ℕ) : a * b ^ k = b ^ k * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a * b ^ (k + 1) = (a * b ^ k) * b := by rw [pow_succ, mul_assoc]
        _ = (b ^ k * a) * b := by rw [ih]
        _ = b ^ k * (b * a) := by rw [mul_assoc, h]
        _ = b ^ (k + 1) * a := by rw [pow_succ, mul_assoc]
  cases n with
  | ofNat k =>
    change a * b ^ (k : ℤ) = b ^ (k : ℤ) * a
    simpa only [zpow_natCast] using moveNat k
  | negSucc k =>
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have moved := congrArg (fun x => (b ^ (k + 1))⁻¹ * x * (b ^ (k + 1))⁻¹) (moveNat (k + 1))
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using moved.symm

theorem commutingPowersByMovingFactors (a b : G) (h : a * b = b * a) (m n : ℤ) :
    a ^ m * b ^ n = b ^ n * a ^ m :=
  (movePastPower (b ^ n) a (movePastPower a b h n).symm m).symm

-- grp.foundations.commuting-powers.proof-conjugation-fixes-powers
private theorem fixedPowers (a b : G) (h : a * b = b * a) (n : ℤ) :
    a * b ^ n = b ^ n * a := by
  have fixed : a * b * a⁻¹ = b := by rw [h, mul_inv_cancel_right]
  have hpow : a * b ^ n * a⁻¹ = b ^ n := by rw [← conjugatePower, fixed]
  have multiplied := congrArg (fun x => x * a) hpow
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using multiplied

theorem commutingPowersByConjugation (a b : G) (h : a * b = b * a) (m n : ℤ) :
    a ^ m * b ^ n = b ^ n * a ^ m :=
  (fixedPowers (b ^ n) a (fixedPowers a b h n).symm m).symm

theorem commutingProductPower (a b : G) (h : a * b = b * a) (n : ℤ) :
    (a * b) ^ n = a ^ n * b ^ n := (show Commute a b from h).mul_zpow n

private theorem nextPower (a : G) (n : ℤ) : a ^ (n + 1) = a ^ n * a := by
  rw [zpow_add, zpow_one]

-- grp.foundations.shifted-power-law.proof-regroup-the-word
private theorem regroupPositive (a b : G) (k : ℕ) :
    (a * b) ^ (k + 1) = a * (b * a) ^ k * b := by
  induction k with
  | zero => rw [pow_one, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ (a * b), ih, pow_succ (b * a)]
    simp only [mul_assoc]

theorem shiftedByRegrouping (a b : G) (n : ℤ) : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
  have positive (k : ℕ) : (a * b) ^ ((k : ℤ) + 1) = a * (b * a) ^ (k : ℤ) * b := by
    rw [← Nat.cast_succ, zpow_natCast, zpow_natCast]
    exact regroupPositive a b k
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp [mul_inv_rev]
    | succ n =>
      change (a * b) ^ ((n + 1 : ℕ) : ℤ) = a * (b * a) ^ (((n + 1 : ℕ) : ℤ) - 1) * b
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact positive n
  | negSucc k =>
    have hn : (Int.negSucc k : ℤ) = -((k : ℤ) + 1) := by omega
    rw [hn, zpow_neg, positive, mul_inv_rev, mul_inv_rev, ← zpow_neg]
    have hl : (b * a) ^ (-(k : ℤ)) = (b * a) ^ (-((k : ℤ) + 1)) * (b * a) := by
      rw [← nextPower, show -((k : ℤ) + 1) + 1 = -(k : ℤ) by omega]
    have hr : -((k : ℤ) + 1) - 1 = -1 + -((k : ℤ) + 1) := by omega
    rw [hl, hr, zpow_add, zpow_neg_one, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

-- grp.foundations.shifted-power-law.proof-conjugate-by-a
theorem shiftedByConjugation (a b : G) (n : ℤ) : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
  have conjugated : a * (b * a) * a⁻¹ = a * b := by rw [← mul_assoc, mul_inv_cancel_right]
  calc
    (a * b) ^ n = (a * b) ^ (n - 1) * (a * b) := by rw [← nextPower, sub_add_cancel]
    _ = (a * (b * a) ^ (n - 1) * a⁻¹) * (a * b) := by
      rw [← conjugatePower, conjugated]
    _ = a * (b * a) ^ (n - 1) * b := by simp only [mul_assoc, inv_mul_cancel_left]

theorem shiftedLawIff (a b : G) (n : ℤ) :
    (a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1) := by
  have ha : a ^ n = a * a ^ (n - 1) := by
    calc
      a ^ n = a ^ (1 + (n - 1)) := by congr 1; omega
      _ = a * a ^ (n - 1) := by rw [zpow_add, zpow_one]
  have hb : b ^ n = b ^ (n - 1) * b := by rw [← nextPower, sub_add_cancel]
  rw [shiftedByRegrouping, ha, hb]
  conv_lhs =>
    rhs
    rw [← mul_assoc, mul_assoc a]
  rw [mul_left_inj, mul_right_inj]

-- grp.foundations.square-law-abelian.proof-cancel-outer-factors
theorem squareLaw (a b : G) : (a * b) ^ (2 : ℕ) = a ^ (2 : ℕ) * b ^ (2 : ℕ) ↔ a * b = b * a := by
  have left : (a * b) ^ (2 : ℕ) = a * (b * a) * b := by
    rw [pow_two]; simp only [mul_assoc]
  have right : a ^ (2 : ℕ) * b ^ (2 : ℕ) = a * (a * b) * b := by
    rw [pow_two, pow_two]; simp only [mul_assoc]
  rw [left, right, mul_left_inj, mul_right_inj, eq_comm]

-- grp.foundations.exponent-two-abelian.proof-expand-the-square
theorem exponentTwoBySquare (h : ∀ x : G, x ^ (2 : ℕ) = 1) (a b : G) : a * b = b * a := by
  apply (squareLaw a b).mp
  rw [h (a * b), h a, h b, one_mul]

-- grp.foundations.exponent-two-abelian.proof-inversion-is-the-identity-map
theorem exponentTwoByInversion (h : ∀ x : G, x ^ (2 : ℕ) = 1) (a b : G) : a * b = b * a := by
  have selfInverse (x : G) : x = x⁻¹ := by
    have hh := congrArg (fun y => x⁻¹ * y) (h x)
    simpa only [pow_two, inv_mul_cancel_left, mul_one] using hh
  calc
    a * b = (a * b)⁻¹ := selfInverse _
    _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
    _ = b * a := congrArg₂ (· * ·) (selfInverse b).symm (selfInverse a).symm

-- grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities
private theorem compareSuccessive (a b : G) (n : ℤ)
    (h : (a * b) ^ n = a ^ n * b ^ n)
    (hs : (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1)) : b ^ n * a = a * b ^ n := by
  have compare : a ^ n * (b ^ n * a) * b = a ^ n * (a * b ^ n) * b := by
    calc
      a ^ n * (b ^ n * a) * b = (a * b) ^ (n + 1) := by
        rw [nextPower, h]; simp only [mul_assoc]
      _ = a ^ n * (a * b ^ n) * b := by
        rw [hs, nextPower a, nextPower b]; simp only [mul_assoc]
  rwa [mul_left_inj, mul_right_inj] at compare

theorem threeConsecutive (a b : G) (n : ℤ)
    (h : (a * b) ^ n = a ^ n * b ^ n)
    (hs : (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1))
    (ht : (a * b) ^ (n + 2) = a ^ (n + 2) * b ^ (n + 2)) : a * b = b * a := by
  have h1 := compareSuccessive a b n h hs
  have h2 := compareSuccessive a b (n + 1) hs
    (by simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by decide] using ht)
  symm
  apply mul_left_cancel (a := b ^ n)
  calc
    b ^ n * (b * a) = b ^ (n + 1) * a := by rw [nextPower, mul_assoc]
    _ = a * b ^ (n + 1) := h2
    _ = (a * b ^ n) * b := by rw [nextPower, mul_assoc]
    _ = b ^ n * (a * b) := by rw [← h1, mul_assoc]

-- grp.foundations.cube-law.proof-squares-anticommute-then-fourth-powers
variable (cube : ∀ a b : G, (a * b) ^ (3 : ℕ) = a ^ (3 : ℕ) * b ^ (3 : ℕ))

include cube in
theorem reverseSquare (a b : G) : (a * b) ^ (2 : ℕ) = b ^ (2 : ℕ) * a ^ (2 : ℕ) := by
  have hc : (b * a) ^ (3 : ℤ) = b ^ (3 : ℤ) * a ^ (3 : ℤ) := by exact_mod_cast cube b a
  have h := (shiftedLawIff b a 3).mp hc
  change (a * b) ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) at h
  exact_mod_cast h

include cube in
theorem fourthPower (a b : G) : (a * b) ^ (4 : ℕ) = a ^ (4 : ℕ) * b ^ (4 : ℕ) :=
  calc
    (a * b) ^ (4 : ℕ) = ((a * b) ^ (2 : ℕ)) ^ (2 : ℕ) := pow_mul _ 2 2
    _ = (b ^ (2 : ℕ) * a ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [reverseSquare cube]
    _ = (a ^ (2 : ℕ)) ^ (2 : ℕ) * (b ^ (2 : ℕ)) ^ (2 : ℕ) := reverseSquare cube _ _
    _ = a ^ (4 : ℕ) * b ^ (4 : ℕ) := by rw [← pow_mul, ← pow_mul]

include cube in
theorem cubeCentral (a b : G) : b ^ (3 : ℕ) * a = a * b ^ (3 : ℕ) := by
  have hc : (a * b) ^ (3 : ℤ) = a ^ (3 : ℤ) * b ^ (3 : ℤ) := by exact_mod_cast cube a b
  have hf : (a * b) ^ (4 : ℤ) = a ^ (4 : ℤ) * b ^ (4 : ℤ) := by exact_mod_cast fourthPower cube a b
  have h := compareSuccessive a b 3 hc hf
  exact_mod_cast h

include cube in
theorem cubeLawWithoutOrderThree (noThree : ∀ a : G, orderOf a ≠ 3) (a b : G) :
    a * b = b * a := by
  have inj : Function.Injective (fun x : G => x ^ (3 : ℕ)) := by
    intro x y he
    change x ^ (3 : ℕ) = y ^ (3 : ℕ) at he
    have h : (x * y⁻¹) ^ (3 : ℕ) = 1 := by rw [cube, inv_pow, he, mul_inv_cancel]
    have d := orderOf_dvd_of_pow_eq_one h
    have orderOne : orderOf (x * y⁻¹) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp d with eq | eq
      · exact eq
      · exact (noThree _ eq).elim
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp orderOne)
  apply inj
  change (a * b) ^ (3 : ℕ) = (b * a) ^ (3 : ℕ)
  rw [cube, cube b a]
  exact cubeCentral cube _ _

section Examples

open Equiv in
private def t : Perm (Fin 3) := swap 0 1
open Equiv in
private def u : Perm (Fin 3) := swap 0 2

-- grp.foundations.pair-transpositions-and-units-mod-8
-- grp.foundations.false-involutions-commute
example : (∀ x, (t * u) x = (![2, 0, 1] x : Fin 3)) ∧
    (∀ x, ((t * u) ^ (2 : ℕ)) x = (![1, 2, 0] x : Fin 3)) ∧
    (∀ x, (t ^ (2 : ℕ)) x = x ∧ (u ^ (2 : ℕ)) x = x) ∧
    (t * u) 0 ≠ (u * t) 0 := by decide

example : (3 : ZMod 8) * 5 = 7 ∧ (7 : ZMod 8) ^ (2 : ℕ) = 1 ∧
    (3 : ZMod 8) ^ (2 : ℕ) = 1 ∧ (5 : ZMod 8) ^ (2 : ℕ) = 1 := by decide

-- grp.foundations.eg-multiples-in-z12
example : (List.range 12).map (fun k => k • (5 : ZMod 12)) = [0,5,10,3,8,1,6,11,4,9,2,7] ∧
    (-1 : ℤ) • (5 : ZMod 12) = 7 ∧ (-3 : ℤ) • (5 : ZMod 12) = 9 ∧
    (12 : ℕ) • (5 : ZMod 12) = 0 ∧ (7 - 12 : ℤ) • (5 : ZMod 12) = 11 := by decide

-- grp.foundations.eg-relation-forces-b-to-the-31
theorem iterateConjugation (a b : G) (r : ℤ) (h : a * b * a⁻¹ = b ^ r) (j : ℕ) :
    a ^ j * b * (a ^ j)⁻¹ = b ^ (r ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      a ^ (j + 1) * b * (a ^ (j + 1))⁻¹ = a * (a ^ j * b * (a ^ j)⁻¹) * a⁻¹ := by
        rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = a * b ^ (r ^ j) * a⁻¹ := by rw [ih]
      _ = b ^ (r ^ (j + 1)) := by rw [← conjugatePower, h, ← zpow_mul, pow_succ']

theorem relationForcesThirtyFirstPower (a b : G) (h : a * b * a⁻¹ = b ^ (2 : ℤ))
    (ha : a ^ (5 : ℕ) = 1) : b ^ (31 : ℕ) = 1 := by
  have he := iterateConjugation a b 2 h 5
  rw [ha, inv_one, one_mul, mul_one, show (2 : ℤ) ^ (5 : ℕ) = 32 by decide] at he
  have hn := congrArg (fun x => x * b⁻¹) he.symm
  have hm : b ^ (31 : ℤ) = 1 := by
    change b ^ (32 : ℤ) * b⁻¹ = b * b⁻¹ at hn
    rw [mul_inv_cancel] at hn
    calc
      b ^ (31 : ℤ) = b ^ (32 : ℤ) * b⁻¹ := by rw [← zpow_neg_one, ← zpow_add]; rfl
      _ = 1 := hn
  exact_mod_cast hm

example : (∀ x : ZMod 31, 2 * (16 * x + 1) = x + 2) ∧
    (∀ x : ZMod 31, (2 : ZMod 31) ^ (5 : ℕ) * x = x) := by decide

-- grp.foundations.eg-power-laws-in-s3
-- grp.foundations.false-one-exponent-law-forces-abelian
-- grp.foundations.false-two-consecutive-powers
private theorem permSix (p : Equiv.Perm (Fin 3)) : p ^ (6 : ℕ) = 1 := by
  ext i
  revert p i
  decide

private theorem permPeriod (p : Equiv.Perm (Fin 3)) (n : ℤ) :
    p ^ n = p ^ (n % 6) := by
  have split : n = 6 * (n / 6) + n % 6 := (Int.mul_ediv_add_emod n 6).symm
  conv_lhs => rw [split]
  rw [zpow_add, zpow_mul, (show p ^ (6 : ℤ) = 1 by exact_mod_cast permSix p), one_zpow, one_mul]

theorem powerLawsS3 (n : ℤ) :
    (∀ a b : Equiv.Perm (Fin 3), (a * b) ^ n = a ^ n * b ^ n) ↔ n % 6 = 0 ∨ n % 6 = 1 := by
  constructor
  · intro h
    have hh := h t u
    rw [permPeriod _ n, permPeriod _ n, permPeriod _ n] at hh
    have lo := Int.emod_nonneg n (by decide : (6 : ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 6)
    have cases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases cases with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl h0
    · exact Or.inr h1
    all_goals
      exfalso
      have atZero := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hh
      first | rw [h2] at atZero | rw [h3] at atZero | rw [h4] at atZero | rw [h5] at atZero
      exact (by decide : _ ≠ _) atZero
  · intro h a b
    rw [permPeriod _ n, permPeriod _ n, permPeriod _ n]
    rcases h with hz | ho
    · rw [hz]; simp
    · rw [ho]; simp

-- grp.foundations.false-cube-law-abelian
open Matrix in
private def heisenberg (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![1, x, z; 0, 1, y; 0, 0, 1]

private theorem heisenbergProduct (x y z u v w : ZMod 3) :
    heisenberg x y z * heisenberg u v w = heisenberg (x + u) (y + v) (z + w + x * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisenberg, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem heisenbergOne : heisenberg 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisenberg]

open Matrix in
private def strictlyUpper (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![0, x, z; 0, 0, y; 0, 0, 0]

private theorem heisenbergCube (x y z : ZMod 3) : heisenberg x y z ^ (3 : ℕ) = 1 := by
  let N := strictlyUpper x y z
  have split : heisenberg x y z = 1 + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, heisenberg, strictlyUpper]
  have sq : N ^ (2 : ℕ) = strictlyUpper 0 0 (x * y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, strictlyUpper, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have nilpotent : N ^ (3 : ℕ) = 0 := by
    change N ^ (2 + 1 : ℕ) = 0
    rw [pow_succ, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, strictlyUpper, Matrix.mul_apply, Fin.sum_univ_three]
  have charThree (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) : (3 : ℕ) • M = 0 := by
    have coeff : ∀ a : ZMod 3, (3 : ℕ) • a = 0 := by decide
    ext i j
    exact coeff (M i j)
  calc
    heisenberg x y z ^ (3 : ℕ) = (1 + N) ^ (3 : ℕ) := by rw [split]
    _ = 1 + (3 : ℕ) • N + (3 : ℕ) • N ^ (2 : ℕ) + N ^ (3 : ℕ) := by
      noncomm_ring
    _ = 1 := by rw [charThree, charThree, nilpotent, add_zero, add_zero, add_zero]

example : heisenberg 1 0 0 * heisenberg 0 1 0 = heisenberg 1 1 1 ∧
    heisenberg 0 1 0 * heisenberg 1 0 0 = heisenberg 1 1 0 := by
  constructor <;> rw [heisenbergProduct] <;> rfl

-- grp.foundations.false-cube-law-for-one-pair
example : (∀ x : ZMod 5, 3 * (3 * (3 * x + 1) + 1) + 1 = 2 * x + 3) ∧
    (∀ x : ZMod 5, 3 * (3 * (3 * x + 3) + 3) + 3 = 2 * x + 4) ∧
    (1 : ZMod 5) ≠ 3 := by decide

-- x.grp.foundations.exponents.19(a)
theorem moveAcrossPowers {M : Type*} [Monoid M] (g a c : M)
    (h : g * a = c * g) (n : ℕ) : g * a ^ n = c ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      g * a ^ (n + 1) = (g * a ^ n) * a := by rw [pow_succ, mul_assoc]
      _ = c ^ n * (g * a) := by rw [ih, mul_assoc]
      _ = c ^ (n + 1) * g := by rw [h, pow_succ, mul_assoc]

-- x.grp.foundations.exponents.20(a)
theorem commuteMixedPowers (n : ℤ) (law : ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n)
    (a b : G) : a ^ (n - 1) * b ^ n = b ^ n * a ^ (n - 1) := by
  have shift := (shiftedLawIff a b n).mp (law a b)
  have changePower (x : G) : x ^ n = x ^ (n - 1) * x := by rw [← nextPower, sub_add_cancel]
  apply mul_right_cancel (b := a)
  calc
    a ^ (n - 1) * b ^ n * a = (b * a) ^ n := by
      conv_rhs => rw [changePower, shift]
      conv_lhs => rw [changePower b]
      simp only [mul_assoc]
    _ = b ^ n * a ^ (n - 1) * a := by rw [law, changePower a, mul_assoc]

end Examples

section Exercises

-- grp.foundations.false-commuting-powers-give-commuting
open Equiv in
example :
    let r : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
    let s : Perm (Fin 4) := swap 1 3
    (∀ x, (r ^ (2 : ℕ) * s) x = (s * r ^ (2 : ℕ)) x) ∧
    (r ^ (2 : ℕ)) 0 ≠ 0 ∧ (r * s) 0 ≠ (s * r) 0 := by decide

-- grp.foundations.false-commuting-is-transitive
open Equiv in
example :
    let a : Perm (Fin 4) := swap 0 1
    let b : Perm (Fin 4) := swap 0 1 * swap 2 3
    let c : Perm (Fin 4) := swap 0 2 * swap 1 3
    (∀ x, (a * b) x = (b * a) x) ∧ (∀ x, (b * c) x = (c * b) x) ∧
    (a * c) 0 ≠ (c * a) 0 ∧ (b * (swap (0 : Fin 4) 2 : Perm (Fin 4))) 0 ≠ ((swap (0 : Fin 4) 2 : Perm (Fin 4)) * b) 0 := by decide

-- x.grp.foundations.exponents.05
theorem commuteProduct (a x y : G) (hx : a * x = x * a) (hy : a * y = y * a) :
    a * (x * y) = (x * y) * a := by
  calc
    a * (x * y) = (a * x) * y := (mul_assoc ..).symm
    _ = x * (a * y) := by rw [hx, mul_assoc]
    _ = (x * y) * a := by rw [hy, mul_assoc]

theorem commuteInverse (a x : G) (hx : a * x = x * a) : a * x⁻¹ = x⁻¹ * a := by
  have multiplied := congrArg (fun y => x⁻¹ * y * x⁻¹) hx
  simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using multiplied.symm

-- x.grp.foundations.exponents.11
theorem inverseLawIff (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ ↔ a * b = b * a := by
  rw [mul_inv_rev]
  constructor
  · intro h
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv h
  · intro h
    simpa only [mul_inv_rev] using congrArg Inv.inv h

-- x.grp.foundations.exponents.12
theorem uniqueSquareRootOfOddGroup [Fintype G] (h : Odd (Fintype.card G)) :
    Function.Bijective (fun x : G => x ^ (2 : ℕ)) := by
  have surjective : Function.Surjective (fun x : G => x ^ (2 : ℕ)) := by
    intro x
    have d : orderOf x ∣ Fintype.card G := orderOf_dvd_card
    have hodd : Odd (orderOf x) := Odd.of_dvd_nat h d
    obtain ⟨j, hj⟩ := hodd
    refine ⟨x ^ (j + 1), ?_⟩
    change (x ^ (j + 1)) ^ (2 : ℕ) = x
    rw [← pow_mul, show (j + 1) * 2 = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  exact ⟨Finite.injective_iff_surjective.mpr surjective, surjective⟩

-- x.grp.foundations.exponents.16(a)
private def PowerLawAt (G : Type*) [Group G] (n : ℤ) : Prop :=
  ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n

theorem powerLawsMultiply (m n : ℤ) (hm : PowerLawAt G m) (hn : PowerLawAt G n) :
    PowerLawAt G (m * n) := by
  intro a b
  rw [zpow_mul, hm, hn, ← zpow_mul, ← zpow_mul]

theorem powerLawsReflect (n : ℤ) (h : PowerLawAt G n) : PowerLawAt G (1 - n) := by
  intro a b
  have shifted := (shiftedLawIff b a n).mp (h b a)
  have both := congrArg Inv.inv shifted
  simp only [← zpow_neg, mul_inv_rev] at both
  rwa [neg_sub] at both

-- x.grp.foundations.exponents.20(b)
example : heisenberg 1 0 0 ^ (2 : ℕ) * heisenberg 0 1 0 = heisenberg 2 1 2 ∧
    heisenberg 0 1 0 * heisenberg 1 0 0 ^ (2 : ℕ) = heisenberg 2 1 0 := by
  constructor <;> rw [pow_two, heisenbergProduct, heisenbergProduct] <;> rfl

end Exercises

end Arche.Lessons.Foundations.Exponents
