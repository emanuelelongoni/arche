import Arche.Lessons.Next.N1Shape.Pieces
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwoIslands

/-!
Certificates for the drills of `library/drills/dev.ring.spec.pieces.two-islands.yaml`.

`PrimeSpectrum R` is the set of all prime ideals of `R` with its usual topology. From the certificate of
`ring.spec.pieces` come `D e`, the set of the prime ideals that do not contain `e`, and the equivalence
of "no idempotents but `0` and `1`" with "not a product of two rings that are not zero".
-/

open Arche.Lessons.Next.N1Shape.Pieces Polynomial

/-! ### One here and zero there -/

/-- Of two numbers `e` and `e - 1` a prime divides at most one, so a power of a prime that divides the
product divides one of them. -/
theorem prime_pow_dvd {p : ℤ} (hp : Prime p) {i : ℕ} {e : ℤ} (h : p ^ i ∣ e * (e - 1)) :
    p ^ i ∣ e ∨ p ^ i ∣ e - 1 := by
  by_cases he : p ∣ e
  · refine .inl (hp.pow_dvd_of_dvd_mul_right i (fun h1 => hp.not_dvd_one ?_) h)
    simpa using dvd_sub he h1
  · exact .inr (hp.pow_dvd_of_dvd_mul_left i he h)

/-- Drill `dev.ring.spec.pieces.two-islands/one-and-zero`. The only idempotents of the kind asked for are
`9` modulo `12`, `5` modulo `20` and `25` modulo `50`. Then the explanation, for `n = 2 ^ k * q ^ j` with
an odd prime `q`: each prime power that divides `e (e - 1)` divides `e` or `e - 1`, and an `e` with
`n ∣ e (e - 1)` that is odd and divisible by `q` is `1` modulo `2 ^ k` and `0` modulo `q ^ j`. -/
theorem one_and_zero :
    ((∀ e : ZMod 12, (e ^ 2 = e ∧ Odd e.val ∧ 3 ∣ e.val) ↔ e = 9) ∧
      (∀ e : ZMod 20, (e ^ 2 = e ∧ Odd e.val ∧ 5 ∣ e.val) ↔ e = 5) ∧
      (∀ e : ZMod 50, (e ^ 2 = e ∧ Odd e.val ∧ 5 ∣ e.val) ↔ e = 25)) ∧
    (∀ (p i : ℕ) (e : ℤ), p.Prime → (p : ℤ) ^ i ∣ e * (e - 1) →
      (p : ℤ) ^ i ∣ e ∨ (p : ℤ) ^ i ∣ e - 1) ∧
    (∀ (q k j : ℕ) (e : ℤ), q.Prime → Odd q → (2 : ℤ) ^ k * (q : ℤ) ^ j ∣ e * (e - 1) →
      Odd e → (q : ℤ) ∣ e → (2 : ℤ) ^ k ∣ e - 1 ∧ (q : ℤ) ^ j ∣ e) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    fun p i e hp h => prime_pow_dvd (Nat.prime_iff_prime_int.1 hp) h,
    fun q k j e hq _ h ho hd => ⟨?_, ?_⟩⟩
  · refine Int.prime_two.pow_dvd_of_dvd_mul_left k (fun h2 => ?_) ((dvd_mul_right _ _).trans h)
    exact Int.not_even_iff_odd.2 ho (even_iff_two_dvd.2 h2)
  · have hq' := Nat.prime_iff_prime_int.1 hq
    refine hq'.pow_dvd_of_dvd_mul_right j (fun h1 => hq'.not_dvd_one ?_) ((dvd_mul_left _ _).trans h)
    simpa using dvd_sub hd h1

/-! ### Correct the mistake -/

/-- At a zero that occurs twice the derivative is `0` as well. -/
theorem derivative_of_double {f : ℤ[X]} (h : (X - 1) ^ 2 ∣ f) : (derivative f).eval 1 = 0 := by
  obtain ⟨g, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

/-- Drill `dev.ring.spec.pieces.two-islands/always-idempotent`. In every commutative ring with `a + b = 1`
and `(ab)² = 0` the third, the fourth and the fifth element are equal to their squares. In the integer
polynomials modulo `(X² - X)²`, with `a = X` and `b = 1 - X`, neither `a` nor `a²` is. Then the
explanation: the two brackets have the sum `1` and the product `0`, the first is `3a² - 2a³`, and `1` is a
simple zero of `X² - X` and of `X⁴ - X²`, which are therefore not multiples of `(X² - X)²`. -/
theorem always_idempotent :
    (∀ (R : Type*) [CommRing R] (a b : R), a + b = 1 → (a * b) ^ 2 = 0 →
      (a ^ 3 + 3 * a ^ 2 * b) ^ 2 = a ^ 3 + 3 * a ^ 2 * b ∧
      (3 * a ^ 2 - 2 * a ^ 3) ^ 2 = 3 * a ^ 2 - 2 * a ^ 3 ∧
      (3 * a * b ^ 2 + b ^ 3) ^ 2 = 3 * a * b ^ 2 + b ^ 3) ∧
    (∃ a b : ℤ[X] ⧸ Ideal.span {((X : ℤ[X]) ^ 2 - X) ^ 2},
      a = Ideal.Quotient.mk _ X ∧ a + b = 1 ∧ (a * b) ^ 2 = 0 ∧ a ^ 2 ≠ a ∧ (a ^ 2) ^ 2 ≠ a ^ 2) ∧
    (∀ (R : Type*) [CommRing R] (a b : R), a + b = 1 → (a * b) ^ 2 = 0 →
      (a + b) ^ 3 = (a ^ 3 + 3 * a ^ 2 * b) + (3 * a * b ^ 2 + b ^ 3) ∧
      (a ^ 3 + 3 * a ^ 2 * b) + (3 * a * b ^ 2 + b ^ 3) = 1 ∧
      (a ^ 3 + 3 * a ^ 2 * b) * (3 * a * b ^ 2 + b ^ 3) = 0 ∧
      a ^ 3 + 3 * a ^ 2 * b = 3 * a ^ 2 - 2 * a ^ 3) ∧
    (((X - 1 : ℤ[X]) ∣ X ^ 2 - X ∧ ¬ (X - 1 : ℤ[X]) ^ 2 ∣ X ^ 2 - X) ∧
      ((X - 1 : ℤ[X]) ∣ X ^ 4 - X ^ 2 ∧ ¬ (X - 1 : ℤ[X]) ^ 2 ∣ X ^ 4 - X ^ 2) ∧
      ¬ ((X : ℤ[X]) ^ 2 - X) ^ 2 ∣ X ^ 2 - X ∧ ¬ ((X : ℤ[X]) ^ 2 - X) ^ 2 ∣ X ^ 4 - X ^ 2) := by
  have s1 : ¬ (X - 1 : ℤ[X]) ^ 2 ∣ X ^ 2 - X := fun h => by
    have := derivative_of_double h
    norm_num [derivative_pow] at this
  have s2 : ¬ (X - 1 : ℤ[X]) ^ 2 ∣ X ^ 4 - X ^ 2 := fun h => by
    have := derivative_of_double h
    norm_num [derivative_pow] at this
  have sq : (X - 1 : ℤ[X]) ^ 2 ∣ (X ^ 2 - X) ^ 2 := ⟨X ^ 2, by ring⟩
  have n1 : ¬ ((X : ℤ[X]) ^ 2 - X) ^ 2 ∣ X ^ 2 - X := fun h => s1 (sq.trans h)
  have n2 : ¬ ((X : ℤ[X]) ^ 2 - X) ^ 2 ∣ X ^ 4 - X ^ 2 := fun h => s2 (sq.trans h)
  refine ⟨fun R _ a b hs h => ?_, ?_, fun R _ a b hs h => ?_,
    ⟨⟨X, by ring⟩, s1⟩, ⟨⟨X ^ 3 + X ^ 2, by ring⟩, s2⟩, n1, n2⟩
  · obtain rfl : b = 1 - a := by linear_combination hs
    refine ⟨?_, ?_, ?_⟩ <;> linear_combination (-(3 + 4 * (a * (1 - a)))) * h
  · refine ⟨Ideal.Quotient.mk _ X, Ideal.Quotient.mk _ (1 - X), rfl, ?_, ?_, fun h => n1 ?_,
      fun h => n2 ?_⟩
    · rw [← map_add, add_sub_cancel, map_one]
    · rw [← map_mul, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨1, by ring⟩
    · rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
      exact h
    · rw [← map_pow, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
      rwa [← pow_mul] at h
  · obtain rfl : b = 1 - a := by linear_combination hs
    refine ⟨by ring, by ring, ?_, by ring⟩
    linear_combination (3 - 2 * a) * (1 + 2 * a) * h

/-- The term of `(a + b) ^ m` with `k` factors `a`, as a polynomial in the two letters `a = X 0` and
`b = X 1`. -/
noncomputable def term (m k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (m - k) * (m.choose k : MvPolynomial (Fin 2) ℤ)

/-- The terms of `(a + b) ^ m` can be cut into two parts, the terms with `k` in `S` and the others, so
that every term of the first part contains `a ^ n` and every term of the second contains `b ^ n`. -/
def CanCut (n m : ℕ) : Prop := ∃ S : Finset ℕ, ∀ k ≤ m,
  (k ∈ S → MvPolynomial.X 0 ^ n ∣ term m k) ∧ (k ∉ S → MvPolynomial.X 1 ^ n ∣ term m k)

theorem term_eq (m k : ℕ) : term m k =
    MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (m - k)) (m.choose k : ℤ) := by
  rw [term, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, ← map_natCast MvPolynomial.C, mul_comm,
    MvPolynomial.C_mul_monomial, mul_one]

/-- The term contains `a ^ n` exactly if `n ≤ k`, and `b ^ n` exactly if `n ≤ m - k`. -/
theorem contains_iff {n m k : ℕ} (hk : k ≤ m) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ n ∣ term m k ↔ n ≤ k) ∧
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ n ∣ term m k ↔ n ≤ m - k) := by
  have hc : (m.choose k : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp only [term_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_dvd_monomial, hc,
    false_or, one_dvd, and_true, Finsupp.single_le_iff]
  simp

theorem canCut_iff {n m : ℕ} (hn : 1 ≤ n) : CanCut n m ↔ 2 * n - 1 ≤ m := by
  constructor
  · rintro ⟨S, hS⟩
    by_contra! h
    by_cases hm : n - 1 ≤ m
    · have := hS (n - 1) hm
      rw [(contains_iff hm).1, (contains_iff hm).2] at this
      by_cases hk : n - 1 ∈ S
      · have := this.1 hk
        omega
      · have := this.2 hk
        omega
    · have := hS 0 (Nat.zero_le m)
      rw [(contains_iff (Nat.zero_le m)).1, (contains_iff (Nat.zero_le m)).2] at this
      by_cases hk : 0 ∈ S
      · have := this.1 hk
        omega
      · have := this.2 hk
        omega
  · intro h
    refine ⟨Finset.Icc n m, fun k hk => ?_⟩
    rw [(contains_iff hk).1, (contains_iff hk).2, Finset.mem_Icc]
    omega

/-- Drill `dev.ring.spec.pieces.two-islands/how-many-terms`. The smallest exponents are `1`, `5` and `7`,
and `2n - 1` for every `n ≥ 1`. "Contains" is divisibility in the polynomials in the two letters. Then
the explanation: the terms add up to `(a + b) ^ m`; the term with `k` factors `a` contains `a ^ n` exactly
if `n ≤ k`, and `b ^ n` exactly if `n ≤ m - k`; and there is a term that belongs to no part exactly if
`m ≤ 2n - 2`. -/
theorem how_many_terms :
    (IsLeast {m | 1 ≤ m ∧ CanCut 1 m} 1 ∧ IsLeast {m | 1 ≤ m ∧ CanCut 3 m} 5 ∧
      IsLeast {m | 1 ≤ m ∧ CanCut 4 m} 7) ∧
    (∀ n : ℕ, 1 ≤ n → IsLeast {m | 1 ≤ m ∧ CanCut n m} (2 * n - 1)) ∧
    (∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), term m k =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ m) ∧
    (∀ n m k : ℕ, k ≤ m →
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ n ∣ term m k ↔ n ≤ k) ∧
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ n ∣ term m k ↔ n ≤ m - k)) ∧
    (∀ n m : ℕ, 1 ≤ n → ((∃ k ≤ m, k ≤ n - 1 ∧ m - k ≤ n - 1) ↔ m ≤ 2 * n - 2)) := by
  have key : ∀ n : ℕ, 1 ≤ n → IsLeast {m | 1 ≤ m ∧ CanCut n m} (2 * n - 1) := fun n hn =>
    ⟨⟨by omega, (canCut_iff hn).2 le_rfl⟩, fun m hm => (canCut_iff hn).1 hm.2⟩
  refine ⟨⟨key 1 le_rfl, key 3 (by norm_num), key 4 (by norm_num)⟩, key,
    fun m => (add_pow _ _ m).symm, fun n m k hk => contains_iff hk, fun n m hn => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨k, hk, h1, h2⟩
    omega
  · exact ⟨min m (n - 1), by omega, by omega, by omega⟩

/-! ### One piece or two? -/

/-- `R` is isomorphic to a product of two rings with more than one element. -/
def IsProduct (R : Type) [CommRing R] : Prop :=
  ∃ (S T : Type) (_ : Ring S) (_ : Ring T), Nontrivial S ∧ Nontrivial T ∧ Nonempty (R ≃+* S × T)

/-- An idempotent other than `0` and `1` makes the ring a product. -/
theorem isProduct_of {R : Type} [CommRing R] {e : R} (he : e ^ 2 = e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    IsProduct R := by
  by_contra h
  exact (b_iff_c.2 h e he).elim h0 h1

/-- With only one maximal ideal the ring is no product. -/
theorem not_isProduct_of {R : Type} [CommRing R] (h : ∃! M : Ideal R, M.IsMaximal) :
    ¬ IsProduct R := b_iff_c.1 (a_iff_b.1 (of_unique_maximal h))

/-- If a map onto a field has the multiples of a nilpotent `t` as its kernel, these multiples are the
only maximal ideal, and the only prime ideal. -/
theorem only_maximal {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (hφ : Function.Surjective φ)
    {t : R} (ht : IsNilpotent t) (hk : RingHom.ker φ = Ideal.span {t}) :
    (∀ M : Ideal R, M.IsMaximal ↔ M = Ideal.span {t}) ∧
      ∀ P : Ideal R, P.IsPrime ↔ P = Ideal.span {t} := by
  have hm : (Ideal.span {t}).IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective φ hφ
  have hp : ∀ P : Ideal R, P.IsPrime → P = Ideal.span {t} := fun P hP => by
    obtain ⟨n, hn⟩ := ht
    have : t ∈ P := hP.mem_of_pow_mem n (hn ▸ P.zero_mem)
    exact (hm.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).2 this)).symm
  exact ⟨fun M => ⟨fun h => hp M h.isPrime, fun h => h ▸ hm⟩,
    fun P => ⟨hp P, fun h => h ▸ hm.isPrime⟩⟩

/-- A class modulo `49` is `0` modulo `7` exactly if it is a multiple of `7`. -/
theorem kernel_mod_seven : ∀ x : ZMod 49,
    ZMod.castHom (show 7 ∣ 49 by norm_num) (ZMod 7) x = 0 ↔ ∃ y, x = 7 * y := by
  decide +kernel

/-- The integer polynomials modulo `X² - 1`. -/
abbrev ZTwo : Type := ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ 2 - 1}

/-- The rational polynomials modulo `X² - 1`. -/
abbrev QTwo : Type := ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2 - 1}

/-- The rational polynomials modulo `X²`. -/
abbrev QNil : Type := ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ 2}

/-- The class of `a + bX` modulo `X² - 1`. -/
noncomputable def lin (a b : ℤ) : ZTwo := Ideal.Quotient.mk _ (C a + C b * X)

theorem lin_surjective (z : ZTwo) : ∃ a b, z = lin a b := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hm : ((X : ℤ[X]) ^ 2 - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) two_ne_zero
  have hd : (f %ₘ (X ^ 2 - 1)).natDegree ≤ 1 := by
    have h2 : ((X : ℤ[X]) ^ 2 - 1).natDegree = 2 := by
      simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℤ))
    have := natDegree_modByMonic_lt f hm (fun h => by rw [h] at h2; simp at h2)
    omega
  refine ⟨(f %ₘ (X ^ 2 - 1)).coeff 0, (f %ₘ (X ^ 2 - 1)).coeff 1, ?_⟩
  rw [lin, Ideal.Quotient.eq, Ideal.mem_span_singleton, add_comm, ← eq_X_add_C_of_natDegree_le_one hd]
  exact ⟨f /ₘ (X ^ 2 - 1), by linear_combination -modByMonic_add_div f ((X : ℤ[X]) ^ 2 - 1)⟩

theorem lin_injective {a b c d : ℤ} (h : lin a b = lin c d) : a = c ∧ b = d := by
  rw [lin, lin, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨g, hg⟩ := h
  have h1 := congrArg (eval 1) hg
  have h2 := congrArg (eval (-1)) hg
  simp at h1 h2
  omega

theorem lin_sq (a b : ℤ) : lin a b ^ 2 = lin (a ^ 2 + b ^ 2) (2 * a * b) := by
  rw [lin, lin, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨C b ^ 2, by simp only [C_add, C_mul, C_pow, C_ofNat]; ring⟩

/-- The calculation with integer coefficients: only `0` and `1` are equal to their squares. -/
theorem lin_idem (a b : ℤ) : lin a b ^ 2 = lin a b ↔ b = 0 ∧ (a = 0 ∨ a = 1) := by
  rw [lin_sq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := lin_injective h
    have hb : b = 0 := by
      have : b * (2 * a - 1) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_right (by omega)
    subst hb
    have : a * (a - 1) = 0 := by linear_combination h1
    exact ⟨rfl, (mul_eq_zero.1 this).imp_right fun h => by omega⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

/-- Drill `dev.ring.spec.pieces.two-islands/which-are-products`. The second and the third ring are products
of two rings with more than one element, and the other three are not. Then the explanation: in `ℤ/49` and
in `ℚ[X]/(X²)` the multiples of `7` and of `X` are the only maximal and the only prime ideal; `ℤ/10` is
`ℤ/2 × ℤ/5`; in `ℚ[X]/(X² - 1)` the element `(1 + X)/2` is equal to its square and is neither `0` nor `1`;
and in `ℤ[X]/(X² - 1)` every element is `a + bX` for exactly one pair of integers, its square is
`a² + b² + 2abX`, and it is equal to its square only for `0` and `1`. -/
theorem which_are_products :
    (¬ IsProduct (ZMod 49) ∧ IsProduct (ZMod 10) ∧ IsProduct QTwo ∧ ¬ IsProduct ZTwo ∧
      ¬ IsProduct QNil) ∧
    ((∀ M : Ideal (ZMod 49), M.IsMaximal ↔ M = Ideal.span {7}) ∧
      ∀ P : Ideal (ZMod 49), P.IsPrime ↔ P = Ideal.span {7}) ∧
    Nonempty (ZMod 10 ≃+* ZMod 2 × ZMod 5) ∧
    (∃ e : QTwo, e = Ideal.Quotient.mk _ (C (1 / 2) * (1 + X)) ∧
      e ^ 2 = Ideal.Quotient.mk _ (C (1 / 4) * (2 + 2 * X)) ∧ e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    ((∀ z : ZTwo, ∃! p : ℤ × ℤ, z = lin p.1 p.2) ∧
      (∀ a b : ℤ, lin a b ^ 2 = lin (a ^ 2 + b ^ 2) (2 * a * b)) ∧
      (∀ a b : ℤ, lin a b ^ 2 = lin a b ↔ b = 0 ∧ (a = 0 ∨ a = 1))) ∧
    ((∀ M : Ideal QNil, M.IsMaximal ↔ M = Ideal.span {Ideal.Quotient.mk _ X}) ∧
      ∀ P : Ideal QNil, P.IsPrime ↔ P = Ideal.span {Ideal.Quotient.mk _ X}) := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_five
  have := Fact.mk Nat.prime_seven
  have m49 := only_maximal (ZMod.castHom (show 7 ∣ 49 by norm_num) (ZMod 7))
    (ZMod.castHom_surjective _) (t := 7) ⟨2, by decide⟩ (by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      exact kernel_mod_seven x)
  have mNil : (∀ M : Ideal QNil, M.IsMaximal ↔ M = Ideal.span {Ideal.Quotient.mk _ X}) ∧
      ∀ P : Ideal QNil, P.IsPrime ↔ P = Ideal.span {Ideal.Quotient.mk _ X} := by
    have h0 : ∀ f ∈ Ideal.span {(X : ℚ[X]) ^ 2}, evalRingHom 0 f = 0 := fun f hf => by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
      simp
    refine only_maximal (Ideal.Quotient.lift _ (evalRingHom (0 : ℚ)) h0)
      (fun q => ⟨Ideal.Quotient.mk _ (C q), by simp⟩) ⟨2, ?_⟩ ?_
    · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · ext z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, Ideal.mem_span_singleton]
      constructor
      · intro h
        obtain ⟨g, hg⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero f).trans h)
        exact ⟨Ideal.Quotient.mk _ g, by rw [← map_mul, ← hg]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
        have := congrArg (Ideal.Quotient.lift _ (evalRingHom (0 : ℚ)) h0) hw
        simpa using this
  have hsq : (Ideal.Quotient.mk (Ideal.span {(X : ℚ[X]) ^ 2 - 1}) (C (1 / 2) * (1 + X))) ^ 2 =
      Ideal.Quotient.mk _ (C (1 / 4) * (2 + 2 * X)) := by
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨C (1 / 4), ?_⟩
    have : (C (1 / 2) : ℚ[X]) ^ 2 = C (1 / 4) := by rw [← C_pow]; norm_num
    linear_combination (1 + X) ^ 2 * this
  have hhalf : (C (1 / 4) * (2 + 2 * X) : ℚ[X]) = C (1 / 2) * (1 + X) := by
    have : (C (1 / 2) : ℚ[X]) = C (1 / 4) * 2 := by
      rw [← C_ofNat, ← C_mul]; norm_num
    rw [this]
    ring
  have he : ∃ e : QTwo, e = Ideal.Quotient.mk _ (C (1 / 2) * (1 + X)) ∧
      e ^ 2 = Ideal.Quotient.mk _ (C (1 / 4) * (2 + 2 * X)) ∧ e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1 := by
    refine ⟨_, rfl, hsq, by rw [hsq, hhalf], fun h => ?_, fun h => ?_⟩
    · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
      obtain ⟨g, hg⟩ := h
      have := congrArg (eval 1) hg
      norm_num at this
    · rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
      obtain ⟨g, hg⟩ := h
      have := congrArg (eval (-1)) hg
      norm_num at this
  have ten : Nonempty (ZMod 10 ≃+* ZMod 2 × ZMod 5) :=
    ⟨ZMod.chineseRemainder (m := 2) (n := 5) (by norm_num)⟩
  refine ⟨⟨not_isProduct_of ⟨_, (m49.1 _).2 rfl, fun M h => (m49.1 M).1 h⟩,
      ⟨ZMod 2, ZMod 5, inferInstance, inferInstance, inferInstance, inferInstance, ten⟩, ?_, ?_,
      not_isProduct_of ⟨_, (mNil.1 _).2 rfl, fun M h => (mNil.1 M).1 h⟩⟩,
    m49, ten, he, ⟨fun z => ?_, lin_sq, lin_idem⟩, mNil⟩
  · obtain ⟨e, -, -, h, h0, h1⟩ := he
    exact isProduct_of h h0 h1
  · refine b_iff_c.1 fun z hz => ?_
    obtain ⟨a, b, rfl⟩ := lin_surjective z
    obtain ⟨rfl, rfl | rfl⟩ := (lin_idem a b).1 hz
    · exact .inl (by simp [lin])
    · exact .inr (by simp [lin])
  · obtain ⟨a, b, rfl⟩ := lin_surjective z
    refine ⟨(a, b), rfl, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := lin_injective hp
    exact Prod.ext h1.symm h2.symm

/-- There are as many sets that are open and closed as elements with `e² = e`. -/
theorem count (R : Type) [CommRing R] :
    {U : Set (PrimeSpectrum R) | IsClopen U}.ncard = {e : R | e ^ 2 = e}.ncard := by
  rw [← correspondence.image_eq, correspondence.injOn.ncard_image]

/-- In a domain only `0` and `1` are equal to their squares. -/
theorem idem_domain {R : Type*} [CommRing R] [IsDomain R] (e : R) : e ^ 2 = e ↔ e = 0 ∨ e = 1 := by
  constructor
  · intro h
    have : e * (e - 1) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
  · rintro (rfl | rfl) <;> simp

/-- Each choice of `0` or `1` modulo `4`, modulo `3` and modulo `5` belongs to exactly one class
modulo `60`. -/
theorem combinations : ∀ i < 2, ∀ j < 2, ∀ k < 2, ∃! e : ZMod 60,
    e.val % 4 = i ∧ e.val % 3 = j ∧ e.val % 5 = k := by
  have inj : ∀ e y : ZMod 60, y.val % 4 = e.val % 4 → y.val % 3 = e.val % 3 →
      y.val % 5 = e.val % 5 → y = e := by
    decide +kernel
  have ex : ∀ i j k : Fin 2, ∃ e : ZMod 60, e.val % 4 = i ∧ e.val % 3 = j ∧ e.val % 5 = k := by
    decide +kernel
  intro i hi j hj k hk
  obtain ⟨e, h4, h3, h5⟩ := ex ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  exact ⟨e, ⟨h4, h3, h5⟩, fun y hy => inj e y (hy.1.trans h4.symm) (hy.2.1.trans h3.symm)
    (hy.2.2.trans h5.symm)⟩

/-- Drill `dev.ring.spec.pieces.two-islands/count-open-closed`. There are `2`, `8` and `4` sets of prime
ideals that are both open and closed. Then the explanation: `e ↦ D e` is a bijection from the elements
with `e² = e` to these sets, in every commutative ring; in a domain, so in the integers, these elements are
`0` and `1`; in `ℤ/60` they are the elements that are `0` or `1` modulo `4`, modulo `3` and modulo `5`, and
all eight combinations occur, each once; in `ℤ × ℤ` each entry is `0` or `1`. -/
theorem count_open_closed :
    ({U : Set (PrimeSpectrum ℤ) | IsClopen U}.ncard = 2 ∧
      {U : Set (PrimeSpectrum (ZMod 60)) | IsClopen U}.ncard = 8 ∧
      {U : Set (PrimeSpectrum (ℤ × ℤ)) | IsClopen U}.ncard = 4) ∧
    (∀ (R : Type*) [CommRing R], Set.BijOn (fun e : R => {P : PrimeSpectrum R | e ∉ P.asIdeal})
      {e | e ^ 2 = e} {U | IsClopen U}) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (e : R), e ^ 2 = e ↔ e = 0 ∨ e = 1) ∧
    ((∀ e : ZMod 60, e ^ 2 = e ↔ e.val % 4 < 2 ∧ e.val % 3 < 2 ∧ e.val % 5 < 2) ∧
      ∀ i < 2, ∀ j < 2, ∀ k < 2, ∃! e : ZMod 60,
        e.val % 4 = i ∧ e.val % 3 = j ∧ e.val % 5 = k) ∧
    (∀ e : ℤ × ℤ, e ^ 2 = e ↔ (e.1 = 0 ∨ e.1 = 1) ∧ (e.2 = 0 ∨ e.2 = 1)) := by
  have hp : ∀ e : ℤ × ℤ, e ^ 2 = e ↔ (e.1 = 0 ∨ e.1 = 1) ∧ (e.2 = 0 ∨ e.2 = 1) := fun e => by
    rw [← idem_domain, ← idem_domain, Prod.ext_iff]
    rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun R _ => correspondence, fun R _ _ => idem_domain,
    ⟨by decide +kernel, combinations⟩, hp⟩
  · rw [count, show {e : ℤ | e ^ 2 = e} = {0, 1} from Set.ext idem_domain]
    exact Set.ncard_pair zero_ne_one
  · rw [count, Set.ncard_eq_toFinset_card']
    decide +kernel
  · rw [count, show {e : ℤ × ℤ | e ^ 2 = e} = ({0, 1} : Set ℤ) ×ˢ ({0, 1} : Set ℤ) from
      Set.ext hp, Set.ncard_prod, Set.ncard_pair zero_ne_one]

end Arche.Drills.Items.TwoIslands
