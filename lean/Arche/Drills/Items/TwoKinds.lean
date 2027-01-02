import Arche.Drills.Items.HiddenSix
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false

namespace Arche.Drills.Items.TwoKinds

/-!
Certificates for the drills of `library/drills/dev.ring.content.inheritance.two-kinds.yaml`.

`Irreducible a` says that `a` has no inverse and is not a product of two elements without inverse. An
irreducible element is not `0`. `Associated a b` says that `b` is `a` times an element with an inverse.
-/

open Polynomial

/-! ### Factor in two rings -/

/-- `a` is a product of `n` irreducible elements, up to a factor with an inverse, and each such
factorisation of `a` has `n` irreducible factors. A factor that occurs twice counts twice. -/
def HasFactors {R : Type*} [CommRing R] (a : R) (n : ℕ) : Prop :=
  (∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ Associated s.prod a ∧ s.card = n) ∧
    ∀ s : Multiset R, (∀ q ∈ s, Irreducible q) → Associated s.prod a → s.card = n

/-- With unique factorisation it is enough to give one factorisation. -/
theorem hasFactors {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {a : R}
    (s : Multiset R) (hs : ∀ q ∈ s, Irreducible q) (h : Associated s.prod a) :
    HasFactors a s.card :=
  ⟨⟨s, hs, h, rfl⟩, fun _ ht h' => Multiset.card_eq_card_of_rel
    (UniqueFactorizationMonoid.factors_unique ht hs (h'.trans h.symm))⟩

/-- A product of two elements without inverse is not irreducible. -/
theorem not_irreducible {R : Type*} [CommRing R] {a b c : R} (h : a = b * c) (hb : ¬ IsUnit b)
    (hc : ¬ IsUnit c) : ¬ Irreducible a :=
  fun i => (i.isUnit_or_isUnit h).elim hb hc

/-- A prime number is irreducible among the integer polynomials. -/
theorem irreducible_const {p : ℤ} (hp : Prime p) : Irreducible (C p : ℤ[X]) :=
  (prime_C_iff.2 hp).irreducible

/-- `X + c` is irreducible over every integral domain. -/
theorem irreducible_X_add {R : Type*} [CommRing R] [IsDomain R] (c : R) : Irreducible (X + C c) :=
  (monic_X_add_C c).irreducible_of_degree_eq_one (degree_X_add_C c)

/-- `X² + c` is irreducible over an integral domain without a solution of `r² + c = 0`. -/
theorem irreducible_sq_add {R : Type*} [CommRing R] [IsDomain R] {c : R} (h : ∀ r : R, r ^ 2 + c ≠ 0) :
    Irreducible (X ^ 2 + C c) := by
  rw [(monic_X_pow_add_C c two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [natDegree_X_pow_add_C]) (by rw [natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => h r ?_
  simpa [IsRoot] using (mem_roots'.1 hr).2

/-- A constant other than `0` has an inverse among the polynomials with rational coefficients. -/
theorem isUnit_const {c : ℚ} (hc : c ≠ 0) : IsUnit (C c : ℚ[X]) := isUnit_C.2 (isUnit_iff_ne_zero.2 hc)

theorem int_two : Irreducible (2 : ℤ[X]) := by simpa using irreducible_const Int.prime_two
theorem int_three : Irreducible (3 : ℤ[X]) := by simpa using irreducible_const Int.prime_three
theorem int_add_one : Irreducible (X + 1 : ℤ[X]) := by simpa using irreducible_X_add (1 : ℤ)
theorem int_sub_one : Irreducible (X - 1 : ℤ[X]) := irreducible_X_sub_C (1 : ℤ)
theorem int_add_two : Irreducible (X + 2 : ℤ[X]) := by simpa using irreducible_X_add (2 : ℤ)
theorem rat_add_one : Irreducible (X + 1 : ℚ[X]) := by
  rw [← C_1]; exact irreducible_X_add _
theorem rat_sub_one : Irreducible (X - 1 : ℚ[X]) := by
  rw [← C_1]; exact irreducible_X_sub_C _
theorem rat_add_two : Irreducible (X + 2 : ℚ[X]) := by
  rw [← map_ofNat C 2]; exact irreducible_X_add _

/-- `count-the-factors`: `4X + 8` has `3` irreducible factors with integer coefficients and `1` with
rational coefficients, `6X² - 6` has `4` and `2`. The factorisations are
`4X + 8 = 2 · 2 · (X + 2)` and `6X² - 6 = 2 · 3 · (X - 1)(X + 1)`, with irreducible factors. Over the
rational numbers `2` and `3` have an inverse. -/
theorem count_the_factors :
    HasFactors (4 * X + 8 : ℤ[X]) 3 ∧ HasFactors (4 * X + 8 : ℚ[X]) 1 ∧
    HasFactors (6 * X ^ 2 - 6 : ℤ[X]) 4 ∧ HasFactors (6 * X ^ 2 - 6 : ℚ[X]) 2 ∧
    (4 * X + 8 : ℤ[X]) = 2 * 2 * (X + 2) ∧ (6 * X ^ 2 - 6 : ℤ[X]) = 2 * 3 * ((X - 1) * (X + 1)) ∧
    (Irreducible (2 : ℤ[X]) ∧ Irreducible (3 : ℤ[X]) ∧ Irreducible (X + 2 : ℤ[X]) ∧
      Irreducible (X - 1 : ℤ[X]) ∧ Irreducible (X + 1 : ℤ[X])) ∧
    IsUnit (2 : ℚ[X]) ∧ IsUnit (3 : ℚ[X]) := by
  have u2 : IsUnit (2 : ℚ[X]) := by rw [← map_ofNat C 2]; exact isUnit_const (by norm_num)
  have u3 : IsUnit (3 : ℚ[X]) := by rw [← map_ofNat C 3]; exact isUnit_const (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, by ring, by ring, ⟨int_two, int_three, int_add_two, int_sub_one,
    int_add_one⟩, u2, u3⟩
  · refine hasFactors {2, 2, X + 2} (by simp [int_two, int_add_two]) (.of_eq ?_)
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  · refine hasFactors {X + 2} (by simp [rat_add_two]) ?_
    rw [Multiset.prod_singleton, show (4 * X + 8 : ℚ[X]) = (X + 2) * (2 * 2) by ring]
    exact (associated_mul_unit_right _ _ (u2.mul u2))
  · refine hasFactors {2, 3, X - 1, X + 1}
      (by simp [int_two, int_three, int_sub_one, int_add_one]) (.of_eq ?_)
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  · refine hasFactors {X - 1, X + 1} (by simp [rat_sub_one, rat_add_one]) ?_
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
      show (6 * X ^ 2 - 6 : ℚ[X]) = (X - 1) * (X + 1) * (2 * 3) by ring]
    exact (associated_mul_unit_right _ _ (u2.mul u3))

/-- Among the integers no square is `2`. -/
theorem sq_ne_two (r : ℤ) : r ^ 2 ≠ 2 := by
  intro h
  have h1 : |r| < 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have h2 : 1 < |r| := by nlinarith [sq_abs r, abs_nonneg r]
  omega

theorem int_sq_add_one : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  simpa using irreducible_sq_add (c := (1 : ℤ)) fun r => by positivity

/-- `irreducible-over-integers`: `2X + 3`, `7` and `X² + 1` are irreducible. The others are products of
two irreducible elements: `2X + 4 = 2(X + 2)`, `3X² + 3 = 3(X² + 1)`, `X² - 9 = (X - 3)(X + 3)` and
`6 = 2 · 3`. If `7` is a product, one of the factors is `1` or `-1`. And `X² + 1` has no real zero. -/
theorem irreducible_over_integers :
    (¬ Irreducible (2 * X + 4 : ℤ[X]) ∧ Irreducible (2 * X + 3 : ℤ[X]) ∧ Irreducible (7 : ℤ[X]) ∧
      Irreducible (X ^ 2 + 1 : ℤ[X]) ∧ ¬ Irreducible (3 * X ^ 2 + 3 : ℤ[X]) ∧
      ¬ Irreducible (X ^ 2 - 9 : ℤ[X]) ∧ ¬ Irreducible (6 : ℤ[X])) ∧
    ((2 * X + 4 : ℤ[X]) = 2 * (X + 2) ∧ (3 * X ^ 2 + 3 : ℤ[X]) = 3 * (X ^ 2 + 1) ∧
      (X ^ 2 - 9 : ℤ[X]) = (X - 3) * (X + 3) ∧ (6 : ℤ[X]) = 2 * 3) ∧
    (∀ f g : ℤ[X], 7 = f * g → (f = 1 ∨ f = -1) ∨ (g = 1 ∨ g = -1)) ∧
    ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := by
  have e1 : (2 * X + 4 : ℤ[X]) = 2 * (X + 2) := by ring
  have e2 : (3 * X ^ 2 + 3 : ℤ[X]) = 3 * (X ^ 2 + 1) := by ring
  have e3 : (X ^ 2 - 9 : ℤ[X]) = (X - 3) * (X + 3) := by ring
  have e4 : (6 : ℤ[X]) = 2 * 3 := by norm_num
  have h7 : Irreducible (7 : ℤ[X]) := by
    simpa using irreducible_const (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (7 : ℤ).natAbs))
  have hu : ∀ f : ℤ[X], IsUnit f → f = 1 ∨ f = -1 := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := isUnit_iff.1 hf
    rcases Int.isUnit_iff.1 hc with rfl | rfl <;> simp
  have a3 : Irreducible (X + 3 : ℤ[X]) := by simpa using irreducible_X_add (3 : ℤ)
  have s3 : Irreducible (X - 3 : ℤ[X]) := by simpa using irreducible_X_sub_C (3 : ℤ)
  refine ⟨⟨not_irreducible e1 int_two.not_isUnit int_add_two.not_isUnit, ?_, h7, int_sq_add_one,
    not_irreducible e2 int_three.not_isUnit int_sq_add_one.not_isUnit,
    not_irreducible e3 s3.not_isUnit a3.not_isUnit,
    not_irreducible e4 int_two.not_isUnit int_three.not_isUnit⟩, ⟨e1, e2, e3, e4⟩,
    fun f g h => (h7.isUnit_or_isUnit h).imp (hu f) (hu g), fun x => by positivity⟩
  have : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  simpa using irreducible_C_mul_X_add_C two_ne_zero this.isRelPrime

theorem int_sq_sub_two : Irreducible (X ^ 2 - 2 : ℤ[X]) := by
  simpa [sub_eq_add_neg] using irreducible_sq_add (c := (-2 : ℤ)) fun r h => sq_ne_two r (by linarith)

theorem rat_sq_sub_two : Irreducible (X ^ 2 - 2 : ℚ[X]) := by
  have hm : (X ^ 2 - 2 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (2 : ℤ) two_ne_zero
  have := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).1 int_sq_sub_two
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat] using this

/-- `only-over-rationals`: `2X + 4` and `5X² - 10` are irreducible with rational coefficients and not
with integer coefficients. The polynomials `X + 2` and `X² - 2` are irreducible in both rings, `5` only
with integer coefficients, and `4X² - 4` in neither. The numbers other than `0` have an inverse with
rational coefficients, and `2` and `5` have none with integer coefficients. -/
theorem only_over_rationals :
    (Irreducible (X + 2 : ℚ[X]) ∧ Irreducible (X + 2 : ℤ[X])) ∧
    (Irreducible (2 * X + 4 : ℚ[X]) ∧ ¬ Irreducible (2 * X + 4 : ℤ[X])) ∧
    (¬ Irreducible (5 : ℚ[X]) ∧ Irreducible (5 : ℤ[X])) ∧
    (Irreducible (5 * X ^ 2 - 10 : ℚ[X]) ∧ ¬ Irreducible (5 * X ^ 2 - 10 : ℤ[X])) ∧
    (Irreducible (X ^ 2 - 2 : ℚ[X]) ∧ Irreducible (X ^ 2 - 2 : ℤ[X])) ∧
    (¬ Irreducible (4 * X ^ 2 - 4 : ℚ[X]) ∧ ¬ Irreducible (4 * X ^ 2 - 4 : ℤ[X])) ∧
    (∀ c : ℚ, c ≠ 0 → IsUnit (C c : ℚ[X])) ∧
    ((2 * X + 4 : ℤ[X]) = 2 * (X + 2) ∧ (5 * X ^ 2 - 10 : ℤ[X]) = 5 * (X ^ 2 - 2) ∧
      ¬ IsUnit (2 : ℤ[X]) ∧ ¬ IsUnit (5 : ℤ[X])) := by
  have u2 : IsUnit (2 : ℚ[X]) := by rw [← map_ofNat C 2]; exact isUnit_const (by norm_num)
  have u5 : IsUnit (5 : ℚ[X]) := by rw [← map_ofNat C 5]; exact isUnit_const (by norm_num)
  have h5 : Irreducible (5 : ℤ[X]) := by
    simpa using irreducible_const (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (5 : ℤ).natAbs))
  have e1 : (2 * X + 4 : ℤ[X]) = 2 * (X + 2) := by ring
  have e2 : (5 * X ^ 2 - 10 : ℤ[X]) = 5 * (X ^ 2 - 2) := by ring
  refine ⟨⟨rat_add_two, int_add_two⟩,
    ⟨?_, not_irreducible e1 int_two.not_isUnit int_add_two.not_isUnit⟩,
    ⟨fun h => h.not_isUnit u5, h5⟩,
    ⟨?_, not_irreducible e2 h5.not_isUnit int_sq_sub_two.not_isUnit⟩,
    ⟨rat_sq_sub_two, int_sq_sub_two⟩, ⟨?_, ?_⟩, fun c hc => isUnit_const hc,
    e1, e2, int_two.not_isUnit, h5.not_isUnit⟩
  · rw [show (2 * X + 4 : ℚ[X]) = 2 * (X + 2) by ring, irreducible_isUnit_mul u2]
    exact rat_add_two
  · rw [show (5 * X ^ 2 - 10 : ℚ[X]) = 5 * (X ^ 2 - 2) by ring, irreducible_isUnit_mul u5]
    exact rat_sq_sub_two
  · exact not_irreducible (show (4 * X ^ 2 - 4 : ℚ[X]) = (X - 1) * (4 * (X + 1)) by ring)
      rat_sub_one.not_isUnit fun h => rat_add_one.not_isUnit (isUnit_of_mul_isUnit_right h)
  · exact not_irreducible (show (4 * X ^ 2 - 4 : ℤ[X]) = (X - 1) * (4 * (X + 1)) by ring)
      int_sub_one.not_isUnit fun h => int_add_one.not_isUnit (isUnit_of_mul_isUnit_right h)

/-! ### Without a combination, with more letters -/

/-- `1` is a combination `f a + g b` with integer polynomials `a` and `b`. -/
def MakesOne (f g : ℤ[X]) : Prop := ∃ a b : ℤ[X], f * a + g * b = 1

/-- If `f` and `g` have even constant coefficients, all combinations have, so `1` is none. -/
theorem even_constant {f g : ℤ[X]} (hf : 2 ∣ f.eval 0) (hg : 2 ∣ g.eval 0) :
    (∀ a b : ℤ[X], 2 ∣ (f * a + g * b).coeff 0) ∧ ¬ MakesOne f g := by
  have h : ∀ a b : ℤ[X], 2 ∣ (f * a + g * b).coeff 0 := fun a b => by
    rw [coeff_zero_eq_eval_zero, eval_add, eval_mul, eval_mul]
    exact dvd_add (hf.mul_right _) (hg.mul_right _)
  refine ⟨h, fun ⟨a, b, e⟩ => ?_⟩
  have := h a b
  rw [e, coeff_one, ite_eq_left rfl] at this
  omega

/-- `one-as-combination`: `1` is a combination of `2` and `2X + 1`, of `X` and `X + 1`, and of `5` and
`7`, by the equations of the explanation. It is none of `2` and `X` and none of `X` and `X + 2`, where
the constant coefficient of each combination is even. It is none of `3` and `X² + 1`: modulo `3` the
polynomial `1` is no multiple of `X² + 1`. -/
theorem one_as_combination :
    (¬ MakesOne 2 X ∧ MakesOne 2 (2 * X + 1) ∧ MakesOne X (X + 1) ∧ ¬ MakesOne 3 (X ^ 2 + 1) ∧
      MakesOne 5 7 ∧ ¬ MakesOne X (X + 2)) ∧
    ((1 : ℤ[X]) = (2 * X + 1) - X * 2 ∧ (1 : ℤ[X]) = (X + 1) - X ∧ (1 : ℤ[X]) = 3 * 5 - 2 * 7) ∧
    (∀ a b : ℤ[X], 2 ∣ (2 * a + X * b).coeff 0) ∧ (∀ a b : ℤ[X], 2 ∣ (X * a + (X + 2) * b).coeff 0) ∧
    ¬ (X ^ 2 + 1 : (ZMod 3)[X]) ∣ 1 := by
  have h1 := even_constant (f := 2) (g := X) (by simp) (by simp)
  have h2 := even_constant (f := X) (g := X + 2) (by simp) (by simp)
  have h3 : ¬ (X ^ 2 + 1 : (ZMod 3)[X]) ∣ 1 := by
    intro h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h4 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h)
    rw [← C_1, natDegree_X_pow_add_C] at h4
    omega
  refine ⟨⟨h1.2, ⟨-X, 1, by ring⟩, ⟨-1, 1, by ring⟩, ?_, ⟨3, -2, by norm_num⟩, h2.2⟩,
    ⟨by ring, by ring, by norm_num⟩, h1.1, h2.1, h3⟩
  rintro ⟨a, b, h⟩
  refine h3 ⟨b.map (Int.castRingHom (ZMod 3)), ?_⟩
  have e := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) h
  have z : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat C 3, show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, C_0]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow, map_X,
    Polynomial.map_one] at e
  rw [z, zero_mul, zero_add] at e
  exact e.symm

/-- A polynomial in several letters that is `0` at some point has no inverse. -/
theorem not_isUnit_of_eval {p : MvPolynomial (Fin 2) ℚ} (s : Fin 2 → ℚ) (h : p.eval s = 0) :
    ¬ IsUnit p := fun hu => by
  have := hu.map (MvPolynomial.eval s)
  rw [h] at this
  exact not_isUnit_zero this

/-- `X² + c`, where `c` is a polynomial in `Y`, is irreducible if there is no polynomial `r` in `Y` with
`r² + c = 0`. -/
theorem irreducible_two_letters {q : MvPolynomial (Fin 2) ℚ} {c : MvPolynomial (Fin 1) ℚ}
    (hq : MvPolynomial.finSuccEquiv ℚ 1 q = X ^ 2 + C c) (h : ∀ r, r ^ 2 + c ≠ 0) :
    Irreducible q := by
  refine Irreducible.of_map (f := MvPolynomial.finSuccEquiv ℚ 1) ?_
  rw [hq]
  exact irreducible_sq_add h

/-- `irreducible-in-two-letters`: the letters `X` and `Y` are `x 0` and `x 1`. The polynomials `X² - Y`,
`X² + Y²`, `X² - Y³` and `XY + 1` are irreducible. The two others are products of elements without
inverse: `X² - Y² = (X - Y)(X + Y)` and `XY + X = X(Y + 1)`. No rational number has the square `-1`, and
no fraction of polynomials in one letter has the square `Y³`. -/
theorem irreducible_in_two_letters (x : Fin 2 → MvPolynomial (Fin 2) ℚ) (hx : x = MvPolynomial.X) :
    (¬ Irreducible (x 0 ^ 2 - x 1 ^ 2) ∧ Irreducible (x 0 ^ 2 - x 1) ∧
      Irreducible (x 0 ^ 2 + x 1 ^ 2) ∧ Irreducible (x 0 ^ 2 - x 1 ^ 3) ∧
      ¬ Irreducible (x 0 * x 1 + x 0) ∧ Irreducible (x 0 * x 1 + 1)) ∧
    (x 0 ^ 2 - x 1 ^ 2 = (x 0 - x 1) * (x 0 + x 1) ∧ x 0 * x 1 + x 0 = x 0 * (x 1 + 1) ∧
      ¬ IsUnit (x 0 - x 1) ∧ ¬ IsUnit (x 0 + x 1) ∧ ¬ IsUnit (x 0) ∧ ¬ IsUnit (x 1 + 1)) ∧
    (∀ c : ℚ, c ^ 2 ≠ -1) ∧ ∀ g h : ℚ[X], h ≠ 0 → g ^ 2 ≠ X ^ 3 * h ^ 2 := by
  subst hx
  have hY : MvPolynomial.finSuccEquiv ℚ 1 (.X 1) = C (.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hX : MvPolynomial.finSuccEquiv ℚ 1 (.X 0) = X := MvPolynomial.finSuccEquiv_X_zero
  have e1 : (.X 0 ^ 2 - .X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = (.X 0 - .X 1) * (.X 0 + .X 1) := by ring
  have e2 : (.X 0 * .X 1 + .X 0 : MvPolynomial (Fin 2) ℚ) = .X 0 * (.X 1 + 1) := by ring
  have u1 : ¬ IsUnit (.X 0 - .X 1 : MvPolynomial (Fin 2) ℚ) := not_isUnit_of_eval 0 (by simp)
  have u2 : ¬ IsUnit (.X 0 + .X 1 : MvPolynomial (Fin 2) ℚ) := not_isUnit_of_eval 0 (by simp)
  have u3 : ¬ IsUnit (.X 0 : MvPolynomial (Fin 2) ℚ) := not_isUnit_of_eval 0 (by simp)
  have u4 : ¬ IsUnit (.X 1 + 1 : MvPolynomial (Fin 2) ℚ) :=
    not_isUnit_of_eval (fun _ => -1) (by simp)
  have deg : ∀ g h : ℚ[X], h ≠ 0 → g ^ 2 ≠ X ^ 3 * h ^ 2 := by
    intro g h hh e
    have := congrArg natDegree e
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hh), natDegree_pow, natDegree_pow,
      natDegree_pow, natDegree_X] at this
    omega
  refine ⟨⟨not_irreducible e1 u1 u2, ?_, ?_, ?_, not_irreducible e2 u3 u4, ?_⟩,
    ⟨e1, e2, u1, u2, u3, u4⟩, fun c hc => by nlinarith [sq_nonneg c], deg⟩
  · rw [show (.X 0 ^ 2 - .X 1 : MvPolynomial (Fin 2) ℚ) = -1 * .X 1 + .X 0 ^ 2 by ring]
    refine MvPolynomial.irreducible_mul_X_add _ _ _ (by simp) ?_ ?_ isUnit_one.neg.isRelPrime_left
    · rw [MvPolynomial.vars_neg, MvPolynomial.vars_one]; simp
    · exact fun h => by simpa using MvPolynomial.vars_pow _ _ h
  · refine irreducible_two_letters (c := .X 0 ^ 2) (by simp [hX, hY]) fun r hr => ?_
    have := congrArg (MvPolynomial.eval 1) hr
    simp only [map_add, map_pow, MvPolynomial.eval_X, Pi.one_apply, map_zero] at this
    nlinarith [sq_nonneg (MvPolynomial.eval 1 r)]
  · refine irreducible_two_letters (c := -.X 0 ^ 3)
      (by simp [hX, hY, sub_eq_add_neg]) fun r hr => ?_
    have := congrArg (MvPolynomial.aeval fun _ => (X : ℚ[X])) hr
    simp only [map_add, map_neg, map_pow, MvPolynomial.aeval_X, map_zero] at this
    exact deg (MvPolynomial.aeval (fun _ => (X : ℚ[X])) r) 1 one_ne_zero (by linear_combination this)
  · refine MvPolynomial.irreducible_mul_X_add _ _ _ (MvPolynomial.X_ne_zero _) (by simp) (by simp)
      isUnit_one.isRelPrime_right

/-! ### Which rings have unique factorisation -/

/-- Every element of `R` that is not `0` and has no inverse is a product of irreducible elements, and in
only one way up to the order and up to factors with an inverse. -/
def OnlyOne (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a ≠ 0 → ¬ IsUnit a →
    (∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a) ∧
      ∀ s t : Multiset R, (∀ q ∈ s, Irreducible q) → (∀ q ∈ t, Irreducible q) → s.prod = a →
        t.prod = a → Multiset.Rel Associated s t

/-- For rings without zero divisors `OnlyOne` is the notion of Mathlib. -/
theorem onlyOne_iff (R : Type*) [CommRing R] [IsDomain R] :
    OnlyOne R ↔ UniqueFactorizationMonoid R := by
  constructor
  · intro h
    refine UniqueFactorizationMonoid.of_existsUnique_irreducible_factors (fun a ha => ?_) ?_
    · by_cases hu : IsUnit a
      · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.2 hu).symm⟩
      · obtain ⟨s, hs, e⟩ := (h a ha hu).1
        exact ⟨s, hs, .of_eq e⟩
    · intro f g hf hg e
      induction f using Multiset.induction_on with
      | empty =>
        rcases g.empty_or_exists_mem with rfl | ⟨q, hq⟩
        · exact .zero
        · exact absurd (isUnit_of_dvd_unit (Multiset.dvd_prod hq)
            (associated_one_iff_isUnit.1 (by simpa using e.symm))) (hg q hq).not_isUnit
      | cons q f _ =>
        -- move the factor with an inverse into the first irreducible factor
        obtain ⟨u, hu⟩ := e
        have hq := hf q (Multiset.mem_cons_self _ _)
        have hq' : Irreducible (q * u) := (irreducible_mul_units u).2 hq
        have hf' : ∀ b ∈ (q * u) ::ₘ f, Irreducible b := fun b hb => by
          rcases Multiset.mem_cons.1 hb with rfl | hb
          · exact hq'
          · exact hf b (Multiset.mem_cons_of_mem hb)
        have e' : ((q * u) ::ₘ f).prod = g.prod := by
          rw [← hu, Multiset.prod_cons, Multiset.prod_cons]; ring
        have h0 : g.prod ≠ 0 := Multiset.prod_ne_zero fun h => (hg 0 h).ne_zero rfl
        have hn : ¬ IsUnit g.prod := by
          rw [← e', Multiset.prod_cons]
          exact fun h => hq'.not_isUnit (isUnit_of_mul_isUnit_left h)
        have r := (h g.prod h0 hn).2 _ g hf' hg e' rfl
        obtain ⟨b, g', hb, hr, rfl⟩ := Multiset.rel_cons_left.1 r
        exact .cons ((associated_mul_unit_right q u u.isUnit).trans hb) hr
  · intro _ a ha hu
    exact ⟨((WfDvdMonoid.not_isUnit_iff_exists_factors_eq a ha).1 hu).imp fun s h => ⟨h.1, h.2.1⟩,
      fun s t hs ht es et =>
        UniqueFactorizationMonoid.factors_unique hs ht (.of_eq (es.trans et.symm))⟩

/-- Unique factorisation passes to polynomials in one letter and in any finite number of letters. -/
theorem pass (R : Type*) [CommRing R] [IsDomain R] (h : OnlyOne R) :
    OnlyOne R[X] ∧ ∀ n : ℕ, OnlyOne (MvPolynomial (Fin n) R) := by
  have := (onlyOne_iff R).1 h
  exact ⟨(onlyOne_iff _).2 inferInstance, fun n => (onlyOne_iff _).2 inferInstance⟩

open HiddenSix in
/-- An element of the size `4`, `6` or `9` cannot be split in the ring `D`, since no element has the size `2`
or `3`. -/
theorem irreducible_D {x : D} (h : x.norm = 4 ∨ x.norm = 6 ∨ x.norm = 9) : Irreducible x := by
  refine ⟨fun hu => ?_, fun a b e => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.2 hu
    omega
  · have hn : a.norm * b.norm = x.norm := by rw [← Zsqrtd.norm_mul, ← e]
    have ha := size_nonneg a
    have hb := size_nonneg b
    have na := size_ne a
    have nb := size_ne b
    have u : ∀ y : D, y.norm = 1 → IsUnit y := fun y hy => (unit_iff y).2 (size_one hy)
    by_cases h1 : a.norm = 1
    · exact Or.inl (u a h1)
    · refine Or.inr (u b ?_)
      have hx : 0 < x.norm := by omega
      have h9 : a.norm ≤ 9 := (Int.le_of_dvd hx ⟨_, hn.symm⟩).trans (by omega)
      generalize a.norm = N at *
      interval_cases N <;> omega

/-- An irreducible constant is irreducible among the polynomials over an integral domain. -/
theorem irreducible_C' {R : Type*} [CommRing R] [IsDomain R] {r : R} (h : Irreducible r) :
    Irreducible (C r) := by
  refine ⟨fun hu => h.not_isUnit (isUnit_C.1 hu), fun f g e => ?_⟩
  have h0 : f * g ≠ 0 := by rw [← e]; exact C_ne_zero.2 h.ne_zero
  have hd := congrArg natDegree e
  rw [natDegree_C, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hd
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (show f.natDegree = 0 by omega)
  obtain ⟨b, rfl⟩ := natDegree_eq_zero.1 (show g.natDegree = 0 by omega)
  rw [← C_mul] at e
  exact (h.isUnit_or_isUnit (C_injective e)).imp isUnit_C.2 isUnit_C.2

open HiddenSix in
/-- `which-rings`: factorisation is unique for the polynomials in `X` over `ℤ`, in `X` and `Y` over `ℚ`,
in `X`, `Y` and `Z` over `ℤ`, and in `ℤ`. It is not for the polynomials over the ring `D` of the numbers
`a + b w` with `w = i √5`. The reasons: for rings without zero divisors it passes to polynomials in one
letter and in any finite number of letters. It holds for `ℤ` and for every field. In `D` the products
`2 · 3` and `(1 + w)(1 - w)` are equal, the four factors are irreducible, also as constant polynomials,
and `2` is neither `1 + w` nor `1 - w` times an element with an inverse. -/
theorem which_rings :
    (OnlyOne ℤ[X] ∧ OnlyOne (MvPolynomial (Fin 2) ℚ) ∧ OnlyOne (MvPolynomial (Fin 3) ℤ) ∧
      ¬ OnlyOne D[X] ∧ OnlyOne ℤ) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R], OnlyOne R →
      OnlyOne R[X] ∧ ∀ n : ℕ, OnlyOne (MvPolynomial (Fin n) R)) ∧
    (∀ (K : Type*) [Field K], OnlyOne K) ∧
    (w ^ 2 = -5 ∧ ∃ φ : D →+* ℂ, Function.Injective φ ∧
      ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * (Complex.I * (√5 : ℝ))) ∧
    ¬ OnlyOne D ∧
    ((2 : D) * 3 = (1 + w) * (1 - w) ∧
      (∀ x ∈ ({2, 3, 1 + w, 1 - w} : Set D), Irreducible x ∧ Irreducible (C x)) ∧
      ¬ Associated 2 (1 + w) ∧ ¬ Associated 2 (1 - w) ∧
      ¬ Associated (C 2) (C (1 + w)) ∧ ¬ Associated (C 2) (C (1 - w))) := by
  obtain ⟨φ, hφ, hφ'⟩ := embeds
  have : IsDomain D := hφ.isDomain φ
  have hw : w ^ 2 = -5 := by decide
  have six : (2 : D) * 3 = (1 + w) * (1 - w) := by linear_combination hw
  have irr : ∀ x ∈ ({2, 3, 1 + w, 1 - w} : Set D), Irreducible x ∧ Irreducible (C x) := by
    have h : ∀ x ∈ ({2, 3, 1 + w, 1 - w} : Set D), Irreducible x := by
      rintro x (rfl | rfl | rfl | rfl) <;> exact irreducible_D (by decide)
    exact fun x hx => ⟨h x hx, irreducible_C' (h x hx)⟩
  have n1 : ¬ (2 : D) ∣ 1 + w := by
    rintro ⟨x, hx⟩
    have := congrArg Zsqrtd.re hx
    simp [w] at this
    omega
  have n2 : ¬ (2 : D) ∣ 1 - w := by
    rintro ⟨x, hx⟩
    have := congrArg Zsqrtd.re hx
    simp [w] at this
    omega
  have nC : ∀ x : D, ¬ (2 : D) ∣ x → ¬ Associated (C 2) (C x) := fun x hx h =>
    hx (by simpa using (C_dvd_iff_dvd_coeff _ _).1 h.dvd 0)
  -- two factorisations whose first factor on the left is no factor on the right
  have two : ∀ (R : Type) [CommRing R] [IsDomain R] (a b c d : R), Irreducible a → Irreducible b →
      Irreducible c → Irreducible d → a * b = c * d → ¬ Associated a c → ¬ Associated a d →
      ¬ OnlyOne R := by
    intro R _ _ a b c d ha hb hc hd e h1 h2 h
    have r := (h (a * b) (mul_ne_zero ha.ne_zero hb.ne_zero)
      (fun hu => ha.not_isUnit (isUnit_of_mul_isUnit_left hu))).2 {a, b} {c, d}
      (by simp [ha, hb]) (by simp [hc, hd]) (by simp) (by simp [e])
    obtain ⟨x, hx, hax⟩ := Multiset.exists_mem_of_rel_of_mem r (show a ∈ ({a, b} : Multiset R) by simp)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1 hax
    · exact h2 hax
  have i := fun x hx => (irr x hx).1
  have iC := fun x hx => (irr x hx).2
  have eC : (C 2 * C 3 : D[X]) = C (1 + w) * C (1 - w) := by rw [← C_mul, ← C_mul, six]
  exact ⟨⟨(onlyOne_iff _).2 inferInstance, (onlyOne_iff _).2 inferInstance,
      (onlyOne_iff _).2 inferInstance,
      two _ _ _ _ _ (iC 2 (by simp)) (iC 3 (by simp)) (iC (1 + w) (by simp)) (iC (1 - w) (by simp)) eC
        (nC _ n1) (nC _ n2), (onlyOne_iff _).2 inferInstance⟩, fun R _ _ => pass R,
    fun K _ => (onlyOne_iff K).2 inferInstance, ⟨hw, φ, hφ, hφ'⟩,
    two _ _ _ _ _ (i 2 (by simp)) (i 3 (by simp)) (i (1 + w) (by simp)) (i (1 - w) (by simp)) six
      (fun h => n1 h.dvd) (fun h => n2 h.dvd),
    six, irr, fun h => n1 h.dvd, fun h => n2 h.dvd, nC _ n1, nC _ n2⟩

end Arche.Drills.Items.TwoKinds
