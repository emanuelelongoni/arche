import Arche.Lessons.Next.N1Factoring.Digits
import Arche.Lessons.Next.N1Factoring.Values
import Mathlib.Algebra.Polynomial.SpecificDegree

set_option autoImplicit false

namespace Arche.Drills.Items.ReadTheDigits

/-!
Certificates for the drills of
`library/drills/dev.ring.factoring.prime-digits.read-the-digits.yaml`.

`f.eval m` is the value `f(m)`, and `aeval z f = 0` says that the complex number `z` is a zero of the
integer polynomial `f`. The first theorem says that `Irreducible` is what the drills call
irreducible.
-/

open Polynomial Finset
open Arche.Lessons.Next.N1Factoring

/-- `Irreducible` in Mathlib is what the drills call irreducible: `f` is not `0`, `1` or `-1`, and
`f` is not a product of two integer polynomials that are both different from `1` and `-1`. -/
theorem irreducible_iff (f : ℤ[X]) : Irreducible f ↔ (f ≠ 0 ∧ f ≠ 1 ∧ f ≠ -1) ∧
    ¬ ∃ g h : ℤ[X], f = g * h ∧ (g ≠ 1 ∧ g ≠ -1) ∧ (h ≠ 1 ∧ h ≠ -1) := by
  constructor
  · intro H
    have u := H.not_isUnit
    rw [Values.unit_iff, not_or] at u
    refine ⟨⟨H.ne_zero, u⟩, ?_⟩
    rintro ⟨g, h, e, hg, hh⟩
    have := H.isUnit_or_isUnit e
    simp only [Values.unit_iff] at this
    tauto
  · rintro ⟨⟨-, h1, h2⟩, H⟩
    refine ⟨fun u => ((Values.unit_iff f).1 u).elim h1 h2, fun g h e => ?_⟩
    by_contra! no
    simp only [Values.unit_iff, not_or] at no
    exact H ⟨g, h, e, no⟩

/-! ### Count the prime values -/

/-- `k` integers `m` for which `|f(m)|` is a prime number always prove that a polynomial `f` of degree
`n` is irreducible. -/
def Enough (n k : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree = n → ∀ S : Finset ℤ, S.card = k →
    (∀ m ∈ S, (f.eval m).natAbs.Prime) → Irreducible f

/-- If `k` prime values do not always prove it, fewer do not either. -/
theorem not_enough {n k j : ℕ} (h : ∃ f : ℤ[X], f.natDegree = n ∧ (∃ S : Finset ℤ, S.card = k ∧
    ∀ m ∈ S, (f.eval m).natAbs.Prime) ∧ ¬ Irreducible f) (hj : j ≤ k) : ¬ Enough n j := by
  obtain ⟨f, d, ⟨S, hS, p⟩, no⟩ := h
  obtain ⟨T, hT, card⟩ := Finset.exists_subset_card_eq (hS.symm ▸ hj)
  exact fun H => no (H f d T card fun m hm => p m (hT hm))

/-- `how-many-values`: the smallest number `k` with `k > 2n` is `3`, `5`, `7`, `21` for
`n = 1, 2, 3, 10`, and the rule is true: more than `2n` prime values always prove that a polynomial
of degree `n ≥ 1` is irreducible, so these four numbers are enough. For `n = 1` and `n = 2` no smaller
number is enough, by whatever rule. -/
theorem how_many_values :
    (IsLeast {k | 2 * 1 < k} 3 ∧ IsLeast {k | 2 * 2 < k} 5 ∧ IsLeast {k | 2 * 3 < k} 7 ∧
      IsLeast {k | 2 * 10 < k} 21) ∧
    (∀ n k : ℕ, 1 ≤ n → 2 * n < k → Enough n k) ∧
    (Enough 1 3 ∧ Enough 2 5 ∧ Enough 3 7 ∧ Enough 10 21) ∧
    (IsLeast {k | Enough 1 k} 3 ∧ IsLeast {k | Enough 2 k} 5) := by
  have rule : ∀ n k : ℕ, 1 ≤ n → 2 * n < k → Enough n k := by
    rintro n k hn hk f d S rfl p
    exact Values.primeValues.1 f n d hn S p hk
  have least (n : ℕ) : IsLeast {k | 2 * n < k} (2 * n + 1) :=
    ⟨Nat.lt_succ_self _, fun k hk => hk⟩
  obtain ⟨-, ⟨a1, -, -, a2, a3⟩, b1, -, -, -, -, b2, b3⟩ := Values.primeValues
  refine ⟨⟨least 1, least 2, least 3, least 10⟩, rule, ⟨rule _ _ (by norm_num) (by norm_num),
    rule _ _ (by norm_num) (by norm_num), rule _ _ (by norm_num) (by norm_num),
    rule _ _ (by norm_num) (by norm_num)⟩, ⟨rule _ _ (by norm_num) (by norm_num), ?_⟩,
    ⟨rule _ _ (by norm_num) (by norm_num), ?_⟩⟩
  · intro k hk
    by_contra h
    exact not_enough ⟨_, a1, a2, a3⟩ (by omega) hk
  · intro k hk
    by_contra h
    exact not_enough ⟨_, b1, b2, b3⟩ (by omega) hk

/-- The value of `f` at the integer `m` is a prime number. -/
def PrimeValue (f : ℤ[X]) (m : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ f.eval m = p

/-- A prime value has a prime absolute value. -/
theorem PrimeValue.natAbs {f : ℤ[X]} {m : ℤ} (h : PrimeValue f m) : (f.eval m).natAbs.Prime := by
  obtain ⟨p, hp, e⟩ := h
  rwa [e, Int.natAbs_natCast]

/-- `what-is-proved`: five prime values prove it in degree `2`, and nine in degree `4`. Prime values at
`0` and `6` do not prove it in degree `2`: `(X - 1)(X - 5)` has the value `5` at both. That no value
is a prime number does not prove it in degree `2` either: the values of `X²` are squares, and
`X² = X · X`. It does not disprove it: the values of `X² + X + 4` are even and at least `4`, and this
polynomial is irreducible. The reason: a polynomial of degree `d ≥ 1` has the value `1` or `-1` at no
more than `2d` integers. -/
theorem what_is_proved :
    (∀ f : ℤ[X], f.natDegree = 2 → (∀ m ∈ ({0, 1, 2, 3, 4} : Finset ℤ), PrimeValue f m) →
      Irreducible f) ∧
    ((¬ ∀ f : ℤ[X], f.natDegree = 2 → PrimeValue f 0 → PrimeValue f 6 → Irreducible f) ∧
      ((X - 1) * (X - 5) : ℤ[X]).eval 0 = 5 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 6 = 5) ∧
    (∀ f : ℤ[X], f.natDegree = 4 → ∀ S : Finset ℤ, S.card = 9 → (∀ m ∈ S, PrimeValue f m) →
      Irreducible f) ∧
    ((¬ ∀ f : ℤ[X], f.natDegree = 2 → (∀ m, ¬ PrimeValue f m) → Irreducible f) ∧
      ((X ^ 2 : ℤ[X]).natDegree = 2 ∧ (∀ m, ¬ PrimeValue (X ^ 2) m) ∧
        ¬ Irreducible (X ^ 2 : ℤ[X])) ∧
      ((X ^ 2 + X + 4 : ℤ[X]).natDegree = 2 ∧
        (∀ m, 2 ∣ (X ^ 2 + X + 4 : ℤ[X]).eval m ∧ 4 ≤ (X ^ 2 + X + 4 : ℤ[X]).eval m) ∧
        (∀ m, ¬ PrimeValue (X ^ 2 + X + 4) m) ∧ Irreducible (X ^ 2 + X + 4 : ℤ[X]))) ∧
    (∀ g : ℤ[X], 1 ≤ g.natDegree → ∀ S : Finset ℤ, (∀ m ∈ S, g.eval m = 1 ∨ g.eval m = -1) →
      S.card ≤ 2 * g.natDegree) := by
  have rule := Values.primeValues.1
  have sq : (X ^ 2 : ℤ[X]).natDegree = 2 ∧ (∀ m, ¬ PrimeValue (X ^ 2) m) ∧
      ¬ Irreducible (X ^ 2 : ℤ[X]) := by
    refine ⟨by simp, fun m h => ?_, fun h => ?_⟩
    · have := h.natAbs
      rw [eval_pow, eval_X, Int.natAbs_pow] at this
      exact Nat.Prime.not_prime_pow le_rfl this
    · rw [pow_two] at h
      exact (h.isUnit_or_isUnit rfl).elim not_isUnit_X not_isUnit_X
  have d4 : (X ^ 2 + X + 4 : ℤ[X]).natDegree = 2 := by compute_degree!
  have even : ∀ m, 2 ∣ (X ^ 2 + X + 4 : ℤ[X]).eval m ∧ 4 ≤ (X ^ 2 + X + 4 : ℤ[X]).eval m := by
    intro m
    have e : (X ^ 2 + X + 4 : ℤ[X]).eval m = m * (m + 1) + 4 := by simp; ring
    rw [e]
    refine ⟨dvd_add (Int.even_mul_succ_self m).two_dvd (by norm_num), ?_⟩
    rcases le_or_gt 0 m with h | h <;> nlinarith
  refine ⟨fun f d p => rule f 2 d (by norm_num) _ (fun m hm => (p m hm).natAbs) (by decide),
    ⟨fun H => Values.reducible_two (H _ Values.degree_two ⟨5, by norm_num, by norm_num⟩
      ⟨5, by norm_num, by norm_num⟩), by norm_num, by norm_num⟩,
    fun f d S hS p => rule f 4 d (by norm_num) S (fun m hm => (p m hm).natAbs) (by omega),
    ⟨fun H => sq.2.2 (H _ sq.1 sq.2.1), sq, d4, even, ?_, ?_⟩, ?_⟩
  · rintro m ⟨p, hp, e⟩
    obtain ⟨h1, h2⟩ := even m
    rw [e] at h1 h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by exact_mod_cast h1)
    omega
  · have mon : (X ^ 2 + X + 4 : ℤ[X]).Monic := by monicity!
    rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
    have h0 : (X ^ 2 + X + 4 : ℤ[X]).eval m = 0 := (mem_roots'.1 hm).2
    have := (even m).2
    omega
  · intro g hg S hS
    have hu : ¬ IsUnit g := fun u => by
      have := natDegree_eq_zero_of_isUnit u
      omega
    obtain ⟨h1, h2⟩ := Values.places_spec hu
    exact (Finset.card_le_card fun m hm => h1 m (hS m hm)).trans h2

/-- The integer `m` has a distance greater than `1` from every complex zero of `f`. -/
def FarFromZeros (f : ℤ[X]) (m : ℤ) : Prop := ∀ z : ℂ, aeval z f = 0 → 1 < ‖(m : ℂ) - z‖

/-- If the integer `m` has a distance greater than `1` from every zero of `f`, then no factor of
positive degree has the value `1` or `-1` at `m`. -/
theorem factor_value {f : ℤ[X]} {m : ℤ} (far : FarFromZeros f m) {g : ℤ[X]} (hg : g ∣ f)
    (d : 0 < g.natDegree) : g.eval m ≠ 1 ∧ g.eval m ≠ -1 := by
  have shift : (g.comp (X + C m)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have big := Digits.value_big (g := g.comp (X + C m)) (by omega) 0 fun z hz => by
    have hz' : aeval (z + m) g = 0 := by simpa [aeval_comp] using hz
    obtain ⟨s, rfl⟩ := hg
    have := far (z + m) (by rw [map_mul, hz', zero_mul])
    rwa [show (m : ℂ) - (z + m) = ((0 : ℕ) : ℂ) - z by push_cast; ring] at this
  rw [eval_comp] at big
  simp only [Nat.cast_zero, eval_add, eval_X, eval_C, zero_add] at big
  constructor <;> intro h <;> rw [h] at big <;> norm_num at big

/-- A complex number has absolute value greater than `1` if the sum of the squares of its parts is
greater than `1`, and only then. -/
theorem one_lt_norm (w : ℂ) : 1 < ‖w‖ ↔ 1 < w.re ^ 2 + w.im ^ 2 := by
  rw [← one_lt_sq_iff₀ (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    pow_two, pow_two]

/-- `far-from-zeros`: `f` is any integer polynomial whose complex zeros are `-1`, `2 + i` and `2 - i`.
Of the six numbers, `1`, `3` and `10` satisfy the condition, and `-2`, `0` and `2` do not. Among all
integers only `-2`, `-1`, `0` and `2` do not. The distances are as the explanation says. The sentence
that the question uses is true for every integer polynomial. Such polynomials exist:
`(X + 1)(X² - 4X + 5)` is one. -/
theorem far_from_zeros :
    (∀ f : ℤ[X], (∀ z : ℂ, aeval z f = 0 ↔ z = -1 ∨ z = 2 + Complex.I ∨ z = 2 - Complex.I) →
      (¬ FarFromZeros f (-2) ∧ ¬ FarFromZeros f 0 ∧ FarFromZeros f 1 ∧ ¬ FarFromZeros f 2 ∧
        FarFromZeros f 3 ∧ FarFromZeros f 10) ∧
      ∀ m : ℤ, FarFromZeros f m ↔ m ≠ -2 ∧ m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 2) ∧
    (∀ m : ℤ, ‖(m : ℂ) - (2 + Complex.I)‖ = √(((m : ℝ) - 2) ^ 2 + 1) ∧
      ‖(m : ℂ) - (2 - Complex.I)‖ = √(((m : ℝ) - 2) ^ 2 + 1) ∧
      ‖(m : ℂ) - (-1)‖ = |(m : ℝ) + 1|) ∧
    (∀ (f : ℤ[X]) (m : ℤ), FarFromZeros f m → ∀ g : ℤ[X], g ∣ f → 0 < g.natDegree →
      g.eval m ≠ 1 ∧ g.eval m ≠ -1) ∧
    (∀ z : ℂ, aeval z ((X + 1) * (X ^ 2 - 4 * X + 5) : ℤ[X]) = 0 ↔
      z = -1 ∨ z = 2 + Complex.I ∨ z = 2 - Complex.I) := by
  have all : ∀ f : ℤ[X],
      (∀ z : ℂ, aeval z f = 0 ↔ z = -1 ∨ z = 2 + Complex.I ∨ z = 2 - Complex.I) →
      ∀ m : ℤ, FarFromZeros f m ↔ m ≠ -2 ∧ m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 2 := by
    intro f hf m
    have key : FarFromZeros f m ↔ 1 < (m + 1) ^ 2 ∧ 1 < (m - 2) ^ 2 + 1 := by
      simp only [FarFromZeros, hf, forall_eq_or_imp, forall_eq, one_lt_norm]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
      have e1 : (1 : ℝ) < ((m : ℝ) - -1) ^ 2 + (0 - -0) ^ 2 ↔ 1 < (m + 1) ^ 2 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; ring_nf
      have e2 : (1 : ℝ) < ((m : ℝ) - (2 + 0)) ^ 2 + (0 - (0 + 1)) ^ 2 ↔ 1 < (m - 2) ^ 2 + 1 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; ring_nf
      have e3 : (1 : ℝ) < ((m : ℝ) - (2 - 0)) ^ 2 + (0 - (0 - 1)) ^ 2 ↔ 1 < (m - 2) ^ 2 + 1 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; ring_nf
      rw [e1, e2, e3, and_self]
    rw [key]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h1 h2 <;> decide
    · rintro ⟨h1, h2, h3, h4⟩
      constructor
      · rcases lt_or_gt_of_ne h2 with h | h
        · have : m ≤ -3 := by omega
          nlinarith
        · have : 1 ≤ m := by omega
          nlinarith
      · have := sq_pos_of_ne_zero (sub_ne_zero.2 h4)
        omega
  refine ⟨fun f hf => ⟨?_, all f hf⟩, fun m => ⟨?_, ?_, ?_⟩,
    fun f m far g hg d => factor_value far hg d, fun z => ?_⟩
  · simp only [all f hf]
    decide
  · rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  · rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  · rw [show (m : ℂ) - (-1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  · have e : aeval z ((X + 1) * (X ^ 2 - 4 * X + 5) : ℤ[X]) =
        (z - -1) * ((z - (2 + Complex.I)) * (z - (2 - Complex.I))) := by
      simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_one, map_ofNat]
      linear_combination (z + 1) * Complex.I_sq
    rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Digits and searches -/

/-- The polynomial whose coefficients are the decimal digits of `r`: the last digit is the constant
coefficient. -/
noncomputable def digitPoly (r : ℕ) : ℤ[X] :=
  ∑ i ∈ range (Nat.digits 10 r).length, C (((Nat.digits 10 r).getD i 0 : ℕ) : ℤ) * X ^ i

/-- A polynomial `(X + a)(X + b)` is not irreducible. -/
theorem not_irreducible_mul (a b : ℤ) : ¬ Irreducible ((X + C a) * (X + C b) : ℤ[X]) := fun h =>
  (h.isUnit_or_isUnit rfl).elim (not_isUnit_X_add_C a) (not_isUnit_X_add_C b)

/-- `read-as-digits`: the six polynomials are those of the digits of `121`, `101`, `187`, `113`, `143`
and `1003`. Those of `101`, `113` and `1003` are irreducible, and the other three are not, with the
factors that the explanation names. `101` and `113` are prime numbers, `1003 = 17 · 59` is not, and no
integer `r` has `r³ = -3`. -/
theorem read_as_digits :
    (digitPoly 121 = X ^ 2 + 2 * X + 1 ∧ digitPoly 101 = X ^ 2 + 1 ∧
      digitPoly 187 = X ^ 2 + 8 * X + 7 ∧ digitPoly 113 = X ^ 2 + X + 3 ∧
      digitPoly 143 = X ^ 2 + 4 * X + 3 ∧ digitPoly 1003 = X ^ 3 + 3) ∧
    (¬ Irreducible (X ^ 2 + 2 * X + 1 : ℤ[X]) ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
      ¬ Irreducible (X ^ 2 + 8 * X + 7 : ℤ[X]) ∧ Irreducible (X ^ 2 + X + 3 : ℤ[X]) ∧
      ¬ Irreducible (X ^ 2 + 4 * X + 3 : ℤ[X]) ∧ Irreducible (X ^ 3 + 3 : ℤ[X])) ∧
    ((X ^ 2 + 2 * X + 1 : ℤ[X]) = (X + 1) ^ 2 ∧ (X ^ 2 + 8 * X + 7 : ℤ[X]) = (X + 1) * (X + 7) ∧
      (X ^ 2 + 4 * X + 3 : ℤ[X]) = (X + 1) * (X + 3)) ∧
    (Nat.Prime 101 ∧ Nat.Prime 113 ∧ 1003 = 17 * 59 ∧ ¬ Nat.Prime 1003 ∧
      ∀ r : ℤ, r ^ 3 ≠ -3) := by
  have red (a b : ℤ) (f : ℤ[X]) (e : f = (X + C a) * (X + C b)) : ¬ Irreducible f :=
    e ▸ not_irreducible_mul a b
  have i101 : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
    have h := Digits.irreducible (b := 10) (r := 101) (n := 2) (a := ![1, 0, 1] ∘ Fin.ofNat 3)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    have e : Digits.poly (![1, 0, 1] ∘ Fin.ofNat 3) 2 = X ^ 2 + 1 := by
      simp [Digits.poly, sum_range_succ, Fin.ofNat]
      ring
    rwa [e] at h
  have i113 : Irreducible (X ^ 2 + X + 3 : ℤ[X]) := by
    have h := Digits.irreducible (b := 10) (r := 113) (n := 2) (a := ![3, 1, 1] ∘ Fin.ofNat 3)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    have e : Digits.poly (![3, 1, 1] ∘ Fin.ofNat 3) 2 = X ^ 2 + X + 3 := by
      simp [Digits.poly, sum_range_succ, Fin.ofNat]
      ring
    rwa [e] at h
  refine ⟨?_, ⟨red 1 1 _ (by simp; ring), i101, red 1 7 _ (by simp; ring), i113,
    red 1 3 _ (by simp; ring), Digits.cube_add_three⟩, ⟨by ring, by ring, by ring⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, fun r h => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [digitPoly, sum_range_succ] <;> ring
  · have h1 : -2 < r := by by_contra! h'; nlinarith [sq_nonneg r, sq_nonneg (r + 2)]
    have h2 : r < 0 := by by_contra! h'; have := pow_nonneg h' 3; omega
    obtain rfl : r = -1 := by omega
    norm_num at h

/-- The pairs `(g(0), g(1))` that occur if `g` divides `f`, where one knows only `f(0) = a` and
`f(1) = b`. -/
def Pairs (a b : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ f g : ℤ[X], f.eval 0 = a ∧ f.eval 1 = b ∧ g ∣ f ∧ g.eval 0 = p.1 ∧ g.eval 1 = p.2}

/-- The pairs that occur are exactly those whose first number divides `a` and whose second number
divides `b`. -/
theorem pairs_eq (a b : ℤ) : Pairs a b = {p | p.1 ∣ a ∧ p.2 ∣ b} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨f, g, rfl, rfl, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨⟨h.eval 0, eval_mul⟩, ⟨h.eval 1, eval_mul⟩⟩
  · rintro ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
    refine ⟨(C (v - u) * X + C u) * (C (t - s) * X + C s), C (v - u) * X + C u, ?_, ?_,
      dvd_mul_right _ _, ?_, ?_⟩ <;> simp

/-- Counting the pairs of divisors inside a square that contains them. -/
theorem ncard_pairs {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (N : ℤ) (hN : |a| ≤ N ∧ |b| ≤ N) :
    (Pairs a b).ncard =
      ((Finset.Icc (-N) N).filter (· ∣ a)).card * ((Finset.Icc (-N) N).filter (· ∣ b)).card := by
  rw [← Finset.card_product, ← Set.ncard_coe_finset, pairs_eq]
  congr 1
  have bound {c d : ℤ} (hc : c ≠ 0) (hN : |c| ≤ N) (h : d ∣ c) : -N ≤ d ∧ d ≤ N :=
    abs_le.1 ((Int.le_of_dvd (abs_pos.2 hc) ((abs_dvd_abs d c).2 h)).trans hN)
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨⟨bound ha hN.1 h.1, h.1⟩, ⟨bound hb hN.2 h.2, h.2⟩⟩, fun h => ⟨h.1.2, h.2.2⟩⟩

/-- `how-many-candidates`: there are `4`, `16` and `16` pairs. These are the pairs in which the first
number divides `f(0)` and the second divides `f(1)`, and each of them occurs for some `f` and `g`, so
none can be left out if one knows only `f(0)` and `f(1)`. The numbers `1`, `2`, `5` and `6` have `2`,
`4`, `4` and `8` divisors. -/
theorem how_many_candidates :
    ((Pairs 1 1).ncard = 4 ∧ (Pairs 2 5).ncard = 16 ∧ (Pairs 6 1).ncard = 16) ∧
    (∀ a b : ℤ, Pairs a b = {p | p.1 ∣ a ∧ p.2 ∣ b}) ∧
    ((∀ d : ℤ, d ∣ 1 ↔ d ∈ ({1, -1} : Finset ℤ)) ∧
      (∀ d : ℤ, d ∣ 2 ↔ d ∈ ({1, -1, 2, -2} : Finset ℤ)) ∧
      (∀ d : ℤ, d ∣ 5 ↔ d ∈ ({1, -1, 5, -5} : Finset ℤ)) ∧
      (∀ d : ℤ, d ∣ 6 ↔ d ∈ ({1, -1, 2, -2, 3, -3, 6, -6} : Finset ℤ))) := by
  have list (c : ℤ) (L : Finset ℤ) (hc : 0 < c)
      (h : ∀ d ∈ Finset.Icc (-c) c, d ∣ c ↔ d ∈ L) (hL : ∀ d ∈ L, d ∣ c) (d : ℤ) :
      d ∣ c ↔ d ∈ L := by
    refine ⟨fun hd => (h d ?_).1 hd, hL d⟩
    have := Int.le_of_dvd hc ((abs_dvd d c).2 hd)
    exact Finset.mem_Icc.2 (abs_le.1 this)
  refine ⟨⟨?_, ?_, ?_⟩, pairs_eq, list 1 _ (by norm_num) (by decide) (by decide),
    list 2 _ (by norm_num) (by decide) (by decide), list 5 _ (by norm_num) (by decide) (by decide),
    list 6 _ (by norm_num) (by decide) (by decide)⟩
  · rw [ncard_pairs (by norm_num) (by norm_num) 1 (by decide)]; decide
  · rw [ncard_pairs (by norm_num) (by norm_num) 5 (by decide)]; decide
  · rw [ncard_pairs (by norm_num) (by norm_num) 6 (by decide)]; decide

/-- `from-values-to-factor`: `a = 2`, `b = 3`, `c = -1` satisfy the conditions, and no other complex
numbers do. In the product `(2X + 3)(X² + cX + 1)` the coefficients at `X²` and at `X` are `2c + 3` and
`2 + 3c`. -/
theorem from_values_to_factor :
    (∀ a b c : ℂ, ((C a * X + C b).eval 0 = 3 ∧ (C a * X + C b).eval 1 = 5 ∧
        (2 * X ^ 3 + X ^ 2 - X + 3 : ℂ[X]) = (C a * X + C b) * (X ^ 2 + C c * X + 1)) ↔
      a = 2 ∧ b = 3 ∧ c = -1) ∧
    (2 * X ^ 3 + X ^ 2 - X + 3 : ℤ[X]) = (2 * X + 3) * (X ^ 2 - X + 1) ∧
    (∀ c : ℤ, ((2 * X + 3) * (X ^ 2 + C c * X + 1) : ℤ[X]) =
      2 * X ^ 3 + C (2 * c + 3) * X ^ 2 + C (2 + 3 * c) * X + 3) := by
  refine ⟨fun a b c => ⟨?_, ?_⟩, by ring, fun c => ?_⟩
  · rintro ⟨h0, h1, e⟩
    have e1 := congrArg (eval 1) e
    simp only [eval_mul, h1] at e1
    simp at h0 h1 e1
    have hb : b = 3 := h0
    refine ⟨by linear_combination h1 - hb, hb, by linear_combination (-1 / 5 : ℂ) * e1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by simp, by simp; norm_num, ?_⟩
    simp only [map_ofNat, C_neg, C_1]
    ring
  · simp only [C_add, C_mul, map_ofNat]
    ring

end Arche.Drills.Items.ReadTheDigits
