import Arche.Developments.WhatIsAValue.Claim1
import Arche.Developments.WhatIsAValue.Claim3
import Arche.Lessons.First.W6Points.Kernels
import Arche.Developments.WhatIsAValue.Claim5
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.points.first.what-is-a-value.yaml`.

`Ideal.span {a}` is the ideal of all multiples of `a`, and for `n > 0` `ZMod n` is the ring of remainders on division by `n`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatIsAValue

open Polynomial
open Arche.Developments.WhatIsAValue
open Arche.Lessons.First.W6Points

/-! ### Which sets of zeros occur? -/

/-- Evaluation at `i` of the polynomials over a field `F` that lies in the real numbers. -/
noncomputable def atI {F : Type*} [Field F] (ι : F →+* ℝ) : F[X] →+* ℂ :=
  eval₂RingHom (Complex.ofRealHom.comp ι) Complex.I

/-- The polynomials with the value `0` at `i` are the multiples of `X² + 1`. -/
theorem atI_eq_zero {F : Type*} [Field F] (ι : F →+* ℝ) (f : F[X]) : atI ι f = 0 ↔ X ^ 2 + 1 ∣ f := by
  have h0 : atI ι (X ^ 2 + 1) = 0 := by simp [atI]
  constructor
  · intro h
    have hm : (X ^ 2 + 1 : F[X]).Monic := by monicity!
    have hd : (X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!
    -- the remainder is `c + dX`
    have hr : (f %ₘ (X ^ 2 + 1)).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f hm (fun h1 => by rw [h1] at hd; simp at hd)
      omega
    obtain ⟨d, c, hdc⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
    have hs := modByMonic_add_div f (X ^ 2 + 1)
    have hz : atI ι (C d * X + C c) = 0 := by
      rw [← hdc, ← h]
      conv_rhs => rw [← hs]
      rw [map_add, map_mul, h0, zero_mul, add_zero]
    have hz' : ((ι d : ℝ) : ℂ) * Complex.I + (ι c : ℝ) = 0 := by simpa [atI] using hz
    have hre := congrArg Complex.re hz'
    have him := congrArg Complex.im hz'
    simp at hre him
    rw [← modByMonic_eq_zero_iff_dvd hm, hdc, hre, him]
    simp
  · rintro ⟨q, rfl⟩
    rw [map_mul, h0, zero_mul]

/-- `dev.ring.points.first.what-is-a-value/kernels-in-one-variable`. The multiples of `X` and of `X² + 1` are what a
ring homomorphism to a field sends to `0`, namely the value at `0` and the value at `i`. For the multiples of `X²` and
of `X² - 1` there is no such homomorphism, whatever the field. -/
theorem kernels_in_one_variable :
    (∃ (K : Type) (_ : Field K) (φ : ℚ[X] →+* K), {f | φ f = 0} = {f | X ∣ f}) ∧
    (¬ ∃ (K : Type*) (_ : Field K) (φ : ℚ[X] →+* K), {f | φ f = 0} = {f | X ^ 2 ∣ f}) ∧
    (¬ ∃ (K : Type*) (_ : Field K) (φ : ℚ[X] →+* K), {f | φ f = 0} = {f | X ^ 2 - 1 ∣ f}) ∧
    (∃ (K : Type) (_ : Field K) (φ : ℚ[X] →+* K), {f | φ f = 0} = {f | X ^ 2 + 1 ∣ f}) ∧
    -- the explanation
    (∀ f : ℚ[X], f.eval 0 = 0 ↔ X ∣ f) ∧
    (∀ f : ℚ[X], aeval Complex.I f = 0 ↔ X ^ 2 + 1 ∣ f) ∧
    (∀ (K : Type*) [Field K] (φ : ℚ[X] →+* K), φ (X ^ 2) = 0 → φ X = 0) ∧
    (∀ (K : Type*) [Field K] (φ : ℚ[X] →+* K), φ ((X - 1) * (X + 1)) = 0 → φ (X - 1) = 0 ∨ φ (X + 1) = 0) ∧
    ((X - 1) * (X + 1) = (X ^ 2 - 1 : ℚ[X]) ∧ ¬ (X ^ 2 : ℚ[X]) ∣ X ∧
      ¬ (X ^ 2 - 1 : ℚ[X]) ∣ X - 1 ∧ ¬ (X ^ 2 - 1 : ℚ[X]) ∣ X + 1) := by
  have h0 : ∀ f : ℚ[X], f.eval 0 = 0 ↔ X ∣ f := fun f => by rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have hi : ∀ f : ℚ[X], aeval Complex.I f = 0 ↔ X ^ 2 + 1 ∣ f := fun f => by
    rw [← atI_eq_zero (algebraMap ℚ ℝ), aeval_def, atI, coe_eval₂RingHom]
    exact Eq.congr_left (congrArg (fun j => eval₂ j Complex.I f) (Subsingleton.elim _ _))
  -- a polynomial of degree 2 divides no polynomial of degree 1
  have nd : ∀ p q : ℚ[X], p.natDegree = 2 → q.natDegree = 1 → ¬ p ∣ q := fun p q hp hq h => by
    have := natDegree_le_of_dvd h (by rintro rfl; simp at hq)
    omega
  have n1 : ¬ (X ^ 2 : ℚ[X]) ∣ X := nd _ _ (by compute_degree!) (by compute_degree!)
  have n2 : ¬ (X ^ 2 - 1 : ℚ[X]) ∣ X - 1 := nd _ _ (by compute_degree!) (by compute_degree!)
  have n3 : ¬ (X ^ 2 - 1 : ℚ[X]) ∣ X + 1 := nd _ _ (by compute_degree!) (by compute_degree!)
  have e : (X - 1) * (X + 1) = (X ^ 2 - 1 : ℚ[X]) := by ring
  refine ⟨⟨ℚ, inferInstance, evalRingHom 0, Set.ext h0⟩, ?_, ?_,
    ⟨ℂ, inferInstance, (aeval Complex.I : ℚ[X] →ₐ[ℚ] ℂ).toRingHom, Set.ext hi⟩, h0, hi, ?_, ?_, e, n1, n2, n3⟩
  · rintro ⟨K, _, φ, h⟩
    have h1 : φ (X ^ 2) = 0 := (Set.ext_iff.1 h _).2 (dvd_refl _)
    rw [map_pow] at h1
    exact n1 ((Set.ext_iff.1 h X).1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  · rintro ⟨K, _, φ, h⟩
    have h1 : φ (X ^ 2 - 1) = 0 := (Set.ext_iff.1 h _).2 (dvd_refl _)
    rw [← e, map_mul, mul_eq_zero] at h1
    exact h1.elim (fun h2 => n2 ((Set.ext_iff.1 h _).1 h2)) fun h2 => n3 ((Set.ext_iff.1 h _).1 h2)
  · intro K _ φ h
    rw [map_pow] at h
    exact (pow_eq_zero_iff two_ne_zero).1 h
  · intro K _ φ h
    rwa [map_mul, mul_eq_zero] at h

/-- The definition of a prime ideal in the words of the drills. -/
theorem prime_def (R : Type*) [CommRing R] (P : Ideal R) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h => ⟨h.ne_top, fun _ _ => h.mem_or_mem⟩, fun h => ⟨h.1, fun {a b} => h.2 a b⟩⟩

/-- The definition of a maximal ideal in the words of the drills. -/
theorem maximal_def (R : Type*) [CommRing R] (M : Ideal R) :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : Ideal R, M ≤ J → J = M ∨ J = ⊤ := by
  constructor
  · intro h
    exact ⟨h.ne_top, fun J hJ => (eq_or_lt_of_le hJ).imp Eq.symm (h.1.2 J)⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨h, fun J hJ => (k J hJ.le).resolve_left hJ.ne'⟩⟩

/-- `dev.ring.points.first.what-is-a-value/prime-ideals-of-integers`. The first and the last ideal are prime, the
other two are not. The first conjunct says that prime means what the question says. -/
theorem prime_ideals_of_integers :
    (∀ (R : Type*) [CommRing R] (P : Ideal R),
      P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P) ∧
    ((⊥ : Ideal ℤ).IsPrime ∧ ¬ (Ideal.span {(1 : ℤ)}).IsPrime ∧ ¬ (Ideal.span {(9 : ℤ)}).IsPrime ∧
      (Ideal.span {(7 : ℤ)}).IsPrime) ∧
    -- the explanation
    (∀ a b : ℤ, a * b = 0 → a = 0 ∨ b = 0) ∧ (∀ a b : ℤ, 7 ∣ a * b → 7 ∣ a ∨ 7 ∣ b) ∧
    Ideal.span {(1 : ℤ)} = ⊤ ∧ (3 * 3 ∈ Ideal.span {(9 : ℤ)} ∧ 3 ∉ Ideal.span {(9 : ℤ)}) := by
  have h9 : 3 * 3 ∈ Ideal.span {(9 : ℤ)} ∧ 3 ∉ Ideal.span {(9 : ℤ)} := by
    simp only [Ideal.mem_span_singleton]; decide
  have h7 : (Ideal.span {(7 : ℤ)}).IsPrime := (Claim3.prime_iff 7).2 (Or.inr (by norm_num))
  have h1 : Ideal.span {(1 : ℤ)} = ⊤ := Ideal.span_singleton_one
  refine ⟨prime_def, ⟨?_, fun h => h.ne_top h1, fun h => ?_, h7⟩, fun a b => mul_eq_zero.1, fun a b h => ?_, h1, h9⟩
  · simpa using (Claim3.prime_iff 0).2 (Or.inl rfl)
  · exact (h.mem_or_mem h9.1).elim h9.2 h9.2
  · simpa only [Ideal.mem_span_singleton] using h7.mem_or_mem (Ideal.mem_span_singleton.2 h)

/-! ### Prime or maximal? -/

/-- Every ideal of `ℤ/12` consists of the multiples of `1, 2, 3, 4, 6` or `0`. -/
theorem ideal_twelve (I : Ideal (ZMod 12)) :
    ∃ d ∈ ({1, 2, 3, 4, 6, 0} : Finset (ZMod 12)), I = Ideal.span {d} := by
  -- the inverse image in the integers consists of the multiples of one number
  obtain ⟨n, hn⟩ := Claim3.ideal_eq (I.comap (Int.castRingHom (ZMod 12)))
  have hI : I = Ideal.span {(n : ZMod 12)} := by
    rw [← Ideal.map_comap_of_surjective (Int.castRingHom (ZMod 12)) (ZMod.intCast_surjective (n := 12)) I,
      hn, Ideal.map_span]
    simp
  have key : ∀ a : ZMod 12, ∃ d ∈ ({1, 2, 3, 4, 6, 0} : Finset (ZMod 12)), a ∣ d ∧ d ∣ a := by
    simp only [dvd_def]; decide
  obtain ⟨d, hd, h1, h2⟩ := key n
  exact ⟨d, hd, hI.trans (le_antisymm (Ideal.span_singleton_le_span_singleton.2 h2)
    (Ideal.span_singleton_le_span_singleton.2 h1))⟩

/-- `dev.ring.points.first.what-is-a-value/ideals-of-twelve`. The numbers `6, 2, 2`, the list of the ideals, the
quotient by the multiples of a divisor `d`, and that this is a domain, and then a field, only for `d = 2, 3`. -/
theorem ideals_of_twelve :
    (Nat.card (Ideal (ZMod 12)) = 6 ∧ {P : Ideal (ZMod 12) | P.IsPrime}.ncard = 2 ∧
      {M : Ideal (ZMod 12) | M.IsMaximal}.ncard = 2) ∧
    ((∀ (R : Type*) [CommRing R] (P : Ideal R),
        P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P) ∧
      ∀ (R : Type*) [CommRing R] (M : Ideal R), M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J, M ≤ J → J = M ∨ J = ⊤) ∧
    -- the explanation
    (Set.univ : Set (Ideal (ZMod 12))) =
      (fun d => Ideal.span {d}) '' (({1, 2, 3, 4, 6, 0} : Finset (ZMod 12)) : Set (ZMod 12)) ∧
    (∀ d : ℕ, d ∣ 12 → Nonempty (ZMod 12 ⧸ Ideal.span {(d : ZMod 12)} ≃+* ZMod d)) ∧
    ∀ d : ℕ, d ∣ 12 → ((IsDomain (ZMod d) ↔ d = 2 ∨ d = 3) ∧ (IsField (ZMod d) ↔ d = 2 ∨ d = 3)) := by
  classical
  let S : Finset (ZMod 12) := {1, 2, 3, 4, 6, 0}
  let s : ZMod 12 → Ideal (ZMod 12) := fun d => Ideal.span {d}
  have hu : (Set.univ : Set (Ideal (ZMod 12))) = s '' (S : Set (ZMod 12)) := by
    refine (Set.eq_univ_of_forall fun I => ?_).symm
    obtain ⟨d, hd, rfl⟩ := ideal_twelve I
    exact ⟨d, hd, rfl⟩
  have inj : Set.InjOn s (S : Set (ZMod 12)) := by
    intro a ha b hb hab
    have h1 : b ∣ a := Ideal.span_singleton_le_span_singleton.1 (le_of_eq hab)
    have h2 : a ∣ b := Ideal.span_singleton_le_span_singleton.1 (le_of_eq hab.symm)
    have key : ∀ a ∈ S, ∀ b ∈ S, b ∣ a → a ∣ b → a = b := by simp only [dvd_def]; decide
    exact key a ha b hb h1 h2
  have pr : ∀ d ∈ S, (s d).IsPrime ↔ d ∈ ({2, 3} : Finset (ZMod 12)) := by
    intro d hd
    rw [prime_def, Ne, Ideal.eq_top_iff_one]
    simp only [s, Ideal.mem_span_singleton, dvd_def]
    revert d
    decide +kernel
  have hp : {P : Ideal (ZMod 12) | P.IsPrime} = s '' (({2, 3} : Finset (ZMod 12)) : Set (ZMod 12)) := by
    ext P
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := ideal_twelve P
      exact ⟨d, (pr d hd).1 h, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (pr d ((by decide : ({2, 3} : Finset (ZMod 12)) ⊆ S) hd)).2 hd
  have hm : {M : Ideal (ZMod 12) | M.IsMaximal} = {P : Ideal (ZMod 12) | P.IsPrime} := by
    ext M
    refine ⟨fun h => Ideal.IsMaximal.isPrime h, fun h => ?_⟩
    have : M.IsPrime := h
    have : IsDomain (ZMod 12 ⧸ M) := (Ideal.Quotient.isDomain_iff_prime M).2 h
    have : Finite (ZMod 12 ⧸ M) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).2 (Finite.isField_of_domain _)
  have cp : {P : Ideal (ZMod 12) | P.IsPrime}.ncard = 2 := by
    rw [hp, Set.InjOn.ncard_image (inj.mono (by decide : ({2, 3} : Finset (ZMod 12)) ⊆ S)),
      Set.ncard_coe_finset]
    decide
  refine ⟨⟨?_, cp, by rw [hm, cp]⟩, ⟨prime_def, maximal_def⟩, hu, fun d hd => ?_, fun d hd => ?_⟩
  · rw [← Set.ncard_univ, hu, Set.InjOn.ncard_image inj, Set.ncard_coe_finset]
    decide
  · have hk : RingHom.ker (ZMod.castHom hd (ZMod d)) = Ideal.span {(d : ZMod 12)} := by
      ext x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      rw [RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by push_cast; rfl⟩
      · rintro ⟨k, hk⟩
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
        have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((d * k : ℤ)) n 12).1 (by push_cast; exact hk.symm)
        have h' : (d : ℤ) ∣ n - d * k := (Int.natCast_dvd_natCast.2 hd).trans h
        exact (dvd_sub_left (dvd_mul_right _ _)).1 h'
    rw [← hk]
    exact ⟨RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective hd)⟩
  · have hd' : d ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    have h2 : IsField (ZMod 2) := by have := Fact.mk Nat.prime_two; exact Field.toIsField _
    have h3 : IsField (ZMod 3) := by have := Fact.mk Nat.prime_three; exact Field.toIsField _
    have dom : IsDomain (ZMod d) → d = 2 ∨ d = 3 := by
      intro h
      rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at hd'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
      rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (zero_ne_one (α := ZMod 1)) (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (mul_eq_zero.1 (by decide : (2 : ZMod 4) * 2 = 0)) (by decide)
      · exact absurd (mul_eq_zero.1 (by decide : (2 : ZMod 6) * 3 = 0)) (by decide)
      · exact absurd (mul_eq_zero.1 (by decide : (3 : ZMod 12) * 4 = 0)) (by decide)
    have fld : d = 2 ∨ d = 3 → IsField (ZMod d) := by rintro (rfl | rfl); exacts [h2, h3]
    exact ⟨⟨dom, fun h => (fld h).isDomain⟩, ⟨fun h => dom h.isDomain, fld⟩⟩

/-- Putting `X = 0` in the polynomials in `X` and `Y`. Here `X` has the number `0` and `Y` the number `1`. -/
noncomputable def putZero : MvPolynomial (Fin 2) ℚ →+* ℚ[X] :=
  (MvPolynomial.aeval ![0, X] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X]).toRingHom

theorem putZero_surjective : Function.Surjective putZero := fun f =>
  ⟨aeval (MvPolynomial.X 1) f, by
    change MvPolynomial.aeval ![0, X] (aeval (MvPolynomial.X 1) f) = f
    rw [← aeval_algHom_apply]
    simp⟩

/-- The polynomials that become `0` if one puts `X = 0` are the multiples of `X`. -/
theorem ker_putZero : RingHom.ker putZero = Ideal.span {MvPolynomial.X 0} := by
  apply le_antisymm
  · intro f hf
    let q := Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})
    -- modulo `X`, a polynomial is what is left after `X = 0`
    have e : ((q.comp (aeval (MvPolynomial.X 1))).comp (MvPolynomial.aeval ![0, X])) = q := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · have : q (MvPolynomial.X 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        simp [this]
      · simp
    have h : q f = 0 := by
      rw [← e]
      change q (aeval (MvPolynomial.X 1) (putZero f)) = 0
      rw [RingHom.mem_ker.1 hf, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [putZero]

/-- The kernel of a surjective map to a domain that is no field is prime and not maximal. -/
theorem prime_not_maximal {R D : Type*} [CommRing R] [CommRing D] [IsDomain D] (hD : ¬ IsField D) (f : R →+* D)
    (hf : Function.Surjective f) : (RingHom.ker f).IsPrime ∧ ¬ (RingHom.ker f).IsMaximal := by
  refine ⟨RingHom.ker_isPrime f, fun h => hD ?_⟩
  exact (RingHom.quotientKerEquivOfSurjective hf).symm.toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 h)

/-- `dev.ring.points.first.what-is-a-value/prime-and-not-maximal`. The first two ideals are prime and not maximal, the
other two are maximal. Also the maps of the explanation with their kernels. -/
theorem prime_and_not_maximal :
    (((⊥ : Ideal ℤ).IsPrime ∧ ¬ (⊥ : Ideal ℤ).IsMaximal) ∧
      ((Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)}).IsPrime ∧
        ¬ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)}).IsMaximal) ∧
      (Ideal.span {(X ^ 2 + 1 : ℝ[X])}).IsMaximal ∧ (Ideal.span {(3 : ℤ)}).IsMaximal) ∧
    ((∀ (R : Type*) [CommRing R] (P : Ideal R),
        P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P) ∧
      ∀ (R : Type*) [CommRing R] (M : Ideal R), M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J, M ≤ J → J = M ∨ J = ⊤) ∧
    -- the explanation
    (IsDomain ℤ ∧ ¬ IsField ℤ) ∧ (IsDomain ℚ[X] ∧ ¬ IsField ℚ[X]) ∧
    (Function.Surjective putZero ∧ RingHom.ker putZero = Ideal.span {MvPolynomial.X 0}) ∧
    (Function.Surjective (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ) ∧
      RingHom.ker (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom = Ideal.span {X ^ 2 + 1}) ∧
    Nat.card (ℤ ⧸ Ideal.span {(3 : ℤ)}) = 3 := by
  have hs : Function.Surjective (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ) := fun z =>
    ⟨C z.re + C z.im * X, by simp [Complex.re_add_im]⟩
  have hk : RingHom.ker (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom = Ideal.span {X ^ 2 + 1} := by
    ext f
    rw [Ideal.mem_span_singleton, ← atI_eq_zero (RingHom.id ℝ)]
    exact Iff.rfl
  have p0 : (⊥ : Ideal ℤ).IsPrime := Kernels.domain_iff.1 inferInstance
  have p3 : (Ideal.span {(3 : ℤ)}).IsPrime := (Claim3.prime_iff 3).2 (Or.inr Nat.prime_three)
  refine ⟨⟨⟨p0, Kernels.not_maximal⟩, ?_, ?_, ?_⟩, ⟨prime_def, maximal_def⟩, ⟨inferInstance, Int.not_isField⟩,
    ⟨inferInstance, Polynomial.not_isField ℚ⟩, ⟨putZero_surjective, ker_putZero⟩, ⟨hs, hk⟩, ?_⟩
  · rw [← ker_putZero]
    exact prime_not_maximal (Polynomial.not_isField ℚ) _ putZero_surjective
  · rw [← hk]
    exact Kernels.kernel_maximal _ hs
  · exact p3.isMaximal (by simp)
  · rw [Nat.card_congr (Int.quotientSpanEquivZMod 3).toEquiv, Nat.card_zmod]
    rfl

/-! ### Read off the values -/

/-- `dev.ring.points.first.what-is-a-value/read-gaussian-integers`. There is exactly one ring homomorphism from the
numbers `a + bi` with integers `a` and `b` to `ℤ/5` with `i ↦ 2`, and the images are `0, 4, 4, 2`. `⟨a, b⟩` is the number
`a + bi`. -/
theorem read_gaussian_integers :
    (∃! φ : GaussianInt →+* ZMod 5, φ ⟨0, 1⟩ = 2) ∧
    (∀ φ : GaussianInt →+* ZMod 5, φ ⟨0, 1⟩ = 2 →
      φ ⟨3, 1⟩ = 0 ∧ φ ⟨1, 4⟩ = 4 ∧ φ (⟨1, 1⟩ ^ 2) = 4 ∧ φ 7 = 2 ∧
      ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * 2) ∧
    -- the calculations of the question and the explanation
    ((2 : ZMod 5) ^ 2 = 4 ∧ (4 : ZMod 5) = -1 ∧ (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩) := by
  have key : ∀ φ : GaussianInt →+* ZMod 5, φ ⟨0, 1⟩ = 2 → ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * 2 := by
    intro φ h a b
    have e : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * ⟨0, 1⟩ := by
      ext <;> simp
    rw [e, map_add, map_mul, map_intCast, map_intCast, h]
  have sq : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by rw [pow_two]; ext <;> simp
  refine ⟨⟨Zsqrtd.lift ⟨2, by decide⟩, ?_, fun ψ h => ?_⟩, fun φ h => ⟨?_, ?_, ?_, ?_, key φ h⟩,
    by decide, by decide, sq⟩
  · change ((0 : ℤ) : ZMod 5) + ((1 : ℤ) : ZMod 5) * 2 = 2
    decide
  · refine RingHom.ext fun z => ?_
    obtain ⟨a, b⟩ := z
    exact key ψ h a b
  · rw [key φ h]; decide
  · rw [key φ h]; decide
  · rw [sq, key φ h]; decide
  · rw [map_ofNat]; decide

/-- `dev.ring.points.first.what-is-a-value/value-at-the-conjugate`. For every such polynomial `a = 3` and `b = 4`,
because the value at the conjugate is the conjugate of the value. There is such a polynomial, `11 - 4X`. -/
theorem value_at_the_conjugate :
    (∀ f : ℝ[X], aeval (2 + Complex.I) f = 3 - 4 * Complex.I →
      ∀ a b : ℝ, aeval (2 - Complex.I) f = a + b * Complex.I ↔ a = 3 ∧ b = 4) ∧
    (∀ (f : ℝ[X]) (z : ℂ), aeval (starRingEnd ℂ z) f = starRingEnd ℂ (aeval z f)) ∧
    aeval (2 + Complex.I) (11 - 4 * X : ℝ[X]) = 3 - 4 * Complex.I := by
  refine ⟨fun f h a b => ?_, Claim5.value_conj, ?_⟩
  · have e : (2 - Complex.I : ℂ) = starRingEnd ℂ (2 + Complex.I) := by
      apply Complex.ext <;> simp
    rw [e, Claim5.value_conj, h, Complex.ext_iff]
    simp [eq_comm]
  · simp only [map_sub, map_mul, aeval_X, map_ofNat]
    ring

/-! ### What do the values see? -/

/-- `dev.ring.points.first.what-is-a-value/zero-at-every-place`. Every ring homomorphism from `ℤ/72` to a field sends
`6`, `12` and `30` to `0`. The one to `ℤ/3` sends `8` to `2`, which is not `0`. -/
theorem zero_at_every_place :
    (∀ (K : Type*) [Field K] (φ : ZMod 72 →+* K), φ 6 = 0 ∧ φ 12 = 0 ∧ φ 30 = 0) ∧
    (IsField (ZMod 3) ∧ ∃ φ : ZMod 72 →+* ZMod 3, φ 8 = 2 ∧ φ 8 ≠ 0) ∧
    -- the explanation
    ((6 : ZMod 72) ^ 3 = 0 ∧ (12 : ZMod 72) = 2 * 6 ∧ (30 : ZMod 72) = 5 * 6) ∧
    ∀ (K : Type*) [Field K] (x : K), x ^ 3 = 0 → x = 0 := by
  refine ⟨fun K _ φ => ?_, ⟨?_, ZMod.castHom (by norm_num) (ZMod 3), ?_⟩, by decide,
    fun K _ x h => (pow_eq_zero_iff three_ne_zero).1 h⟩
  · have h6 : φ 6 = 0 := (pow_eq_zero_iff three_ne_zero).1 (by rw [← map_pow, show (6 : ZMod 72) ^ 3 = 0 by decide, map_zero])
    refine ⟨h6, ?_, ?_⟩
    · rw [show (12 : ZMod 72) = 2 * 6 by decide, map_mul, h6, mul_zero]
    · rw [show (30 : ZMod 72) = 5 * 6 by decide, map_mul, h6, mul_zero]
  · have := Fact.mk Nat.prime_three
    exact Field.toIsField _
  · rw [map_ofNat]
    decide

/-- `dev.ring.points.first.what-is-a-value/where-do-they-agree`. The remainders of `84` and `24` are equal at `2` and
`5` and different at `7` and `11`. In general they are equal exactly if `p` divides `60`. Among the primes these are `2`, `3` and `5` only. -/
theorem where_do_they_agree :
    (84 % 2 = 24 % 2 ∧ 84 % 7 ≠ 24 % 7 ∧ 84 % 5 = 24 % 5 ∧ 84 % 11 ≠ 24 % 11) ∧
    (∀ p : ℕ, 84 % p = 24 % p ↔ p ∣ 84 - 24) ∧
    (∀ p : ℕ, p.Prime → (84 % p = 24 % p ↔ p = 2 ∨ p = 3 ∨ p = 5)) ∧
    84 - 24 = 60 ∧ 60 = 2 ^ 2 * 3 * 5 := by
  have h : ∀ p : ℕ, 84 % p = 24 % p ↔ p ∣ 84 - 24 := fun p =>
    eq_comm.trans (Nat.modEq_iff_dvd' (by norm_num))
  exact ⟨by decide, h, fun p hp => (h p).trans (Claim1.primes_sixty p hp), by norm_num, by norm_num⟩

end Arche.Drills.Items.WhatIsAValue
