import Arche.Developments.InADenominator.Claim3
import Arche.Lessons.First.W6Points.LocalPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.points.near.around-a-prime`, stated in the opening.
`q.num` and `q.den` are the numerator and the denominator of the rational number `q` in lowest terms, and
`Localization.mk a s` is the fraction `a/s`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions
open Arche.Developments.InADenominator

/-- For a set `A` of prime numbers, the rational numbers whose denominator in lowest terms is divisible by no element
of `A`. They form a subring of `ℚ`. -/
def seen (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) : Subring ℚ where
  carrier := {q | ∀ p ∈ A, ¬ p ∣ q.den}
  zero_mem' := fun p hp h => (hA p hp).one_lt.ne' (Nat.dvd_one.1 h)
  one_mem' := fun p hp h => (hA p hp).one_lt.ne' (Nat.dvd_one.1 h)
  neg_mem' := fun {x} hx p hp h => hx p hp (by rwa [Rat.neg_den] at h)
  add_mem' := fun {x y} hx hy p hp h =>
    ((hA p hp).dvd_mul.1 (h.trans (Rat.add_den_dvd x y))).elim (hx p hp) (hy p hp)
  mul_mem' := fun {x y} hx hy p hp h =>
    ((hA p hp).dvd_mul.1 (h.trans (Rat.mul_den_dvd x y))).elim (hx p hp) (hy p hp)

theorem mem_seen {A : Set ℕ} {hA : ∀ p ∈ A, p.Prime} {q : ℚ} : q ∈ seen A hA ↔ ∀ p ∈ A, ¬ p ∣ q.den := Iff.rfl

/-- A fraction whose denominator is divisible by no element of `A` lies in the ring, in lowest terms or not. (If `A` is
empty, `b = 0` is allowed too, and `a / 0 = 0` in Lean.) -/
theorem div_mem {A : Set ℕ} {hA : ∀ p ∈ A, p.Prime} (a b : ℤ) (hb : ∀ p ∈ A, ¬ (p : ℤ) ∣ b) :
    (a / b : ℚ) ∈ seen A hA := by
  intro p hp h
  have := Rat.den_dvd a b
  rw [Rat.divInt_eq_div] at this
  exact hb p hp ((Int.natCast_dvd_natCast.2 h).trans this)

/-- An element of the ring has an inverse there exactly if it is not `0` and its inverse in `ℚ` lies in the ring. -/
theorem isUnit_iff {T : Subring ℚ} (x : T) : IsUnit x ↔ (x : ℚ) ≠ 0 ∧ (x : ℚ)⁻¹ ∈ T := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have e : (x : ℚ) * y = 1 := congrArg Subtype.val hy
    exact ⟨left_ne_zero_of_mul_eq_one e, by rw [inv_eq_of_mul_eq_one_right e]; exact y.2⟩
  · rintro ⟨h0, h⟩
    exact .of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem prime_mem : ∀ p ∈ ({5} : Set ℕ), p.Prime := by
  rintro p rfl
  exact Nat.prime_five

/-- `ℤ₍₅₎`, the rational numbers whose denominator in lowest terms is not divisible by `5`. -/
def Z5 : Subring ℚ := seen {5} prime_mem

theorem mem_Z5 {q : ℚ} : q ∈ Z5 ↔ ¬ 5 ∣ q.den := by
  rw [Z5, mem_seen]
  simp

/-- The ideal of the multiples of `5` in `ℤ`. -/
abbrev five : Ideal ℤ := Ideal.span {5}

instance five_prime : five.IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).2 (Nat.prime_iff_prime_int.1 Nat.prime_five)

theorem mem_five {n : ℤ} : n ∈ five ↔ 5 ∣ n := Ideal.mem_span_singleton

theorem zero_not : (0 : ℤ) ∉ five.primeCompl := fun h => h five.zero_mem

theorem fractions_eq : Claim3.fractionsIn five.primeCompl zero_not = Z5 := by
  ext q
  rw [mem_Z5]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    exact mem_Z5.1 (div_mem a s fun p hp => by
      obtain rfl : p = 5 := hp
      exact fun h => hs (mem_five.2 h))
  · intro h
    exact ⟨q.num, q.den, fun h' => h (by exact_mod_cast mem_five.1 h'), by
      rw [Int.cast_natCast]; exact (Rat.num_div_den q).symm⟩

/-- `ℤ₍₅₎` is the ring of fractions of `ℤ` at the prime ideal `(5)`. -/
theorem local_equiv : ∃ e : Localization five.primeCompl ≃+* Z5,
    ∀ (a : ℤ) (s : five.primeCompl), (e (mk a s) : ℚ) = a / (s : ℤ) := by
  obtain ⟨e, he⟩ := Claim3.fractions_equiv five.primeCompl zero_not
  exact ⟨e.trans (RingEquiv.subringCongr fractions_eq), he⟩

/-- The value at `5`: a homomorphism to `ℤ/5` that sends `a/b` in lowest terms to `a` times the inverse of `b`. -/
theorem value : ∃ φ : Z5 →+* ZMod 5, ∀ x : Z5, φ x = (x : ℚ).num * ((x : ℚ).den : ZMod 5)⁻¹ := by
  have := Fact.mk Nat.prime_five
  obtain ⟨e, -⟩ := local_equiv
  obtain ⟨F, -⟩ := (fractions_universal five.primeCompl (Int.castRingHom (ZMod 5))).1.1.2 fun s hs =>
    isUnit_iff_ne_zero.2 fun h => hs (mem_five.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd s 5).1 h))
  let φ : Z5 →+* ZMod 5 := F.comp (e.symm : Z5 →+* _)
  refine ⟨φ, fun x => ?_⟩
  have hd : (((x : ℚ).den : ℕ) : ZMod 5) ≠ 0 := fun h => mem_Z5.1 x.2 ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h : x * ((x : ℚ).den : Z5) = ((x : ℚ).num : Z5) := Subtype.ext (by
    push_cast
    exact Rat.mul_den_eq_num _)
  have := congrArg φ h
  rw [map_mul, map_natCast, map_intCast] at this
  rw [← this, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- The claim `m1`. -/
theorem certificate :
    -- the values, and `3/10`, whose denominator becomes `0`
    ((1 * 2⁻¹ : ZMod 5) = 3 ∧ (7 * 3⁻¹ : ZMod 5) = 4 ∧ ((10 / 15 : ℚ) = 2 / 3 ∧ (2 * 3⁻¹ : ZMod 5) = 4) ∧
      (15 * 2⁻¹ : ZMod 5) = 0 ∧ (10 : ZMod 5) = 0) ∧
    -- the ring
    ((Z5 : Set ℚ) = {q : ℚ | ¬ 5 ∣ q.den} ∧
      (∃ φ : Z5 →+* ZMod 5, ∀ x : Z5, φ x = (x : ℚ).num * ((x : ℚ).den : ZMod 5)⁻¹) ∧
      ∃ e : Localization five.primeCompl ≃+* Z5,
        ∀ (a : ℤ) (s : five.primeCompl), (e (mk a s) : ℚ) = a / (s : ℤ)) ∧
    -- the inverses
    IsUnit (2 : Z5) ∧ IsUnit (7 : Z5) ∧ ¬ IsUnit (5 : Z5) ∧ ¬ IsUnit (10 : Z5) := by
  have m2 : (2 : ZMod 5) * 3 = 1 := by decide
  have m3 : (3 : ZMod 5) * 2 = 1 := by decide
  have v : (1 * 3 : ZMod 5) = 3 ∧ (7 * 2 : ZMod 5) = 4 ∧ (2 * 2 : ZMod 5) = 4 ∧ (15 * 3 : ZMod 5) = 0 ∧
      (10 : ZMod 5) = 0 := by decide
  have := Fact.mk Nat.prime_five
  refine ⟨?_, ⟨Set.ext fun q => mem_Z5, value, local_equiv⟩, ?_, ?_, ?_, ?_⟩
  · rw [inv_eq_of_mul_eq_one_right m2, inv_eq_of_mul_eq_one_right m3]
    exact ⟨v.1, v.2.1, ⟨by norm_num, v.2.2.1⟩, v.2.2.2⟩
  all_goals rw [isUnit_iff, mem_Z5]
  · change (2 : ℚ) ≠ 0 ∧ ¬ 5 ∣ ((2 : ℚ)⁻¹).den
    norm_num
  · change (7 : ℚ) ≠ 0 ∧ ¬ 5 ∣ ((7 : ℚ)⁻¹).den
    norm_num
  · change ¬ ((5 : ℚ) ≠ 0 ∧ ¬ 5 ∣ ((5 : ℚ)⁻¹).den)
    norm_num
  · change ¬ ((10 : ℚ) ≠ 0 ∧ ¬ 5 ∣ ((10 : ℚ)⁻¹).den)
    norm_num

end Arche.Developments.AroundAPrime.Claim1
