import Arche.Lessons.First.W6Points.Six
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.points.fractions.in-a-denominator`, stated in the table of "When are two
fractions equal?". `Localization.mk a s` is the fraction `a/s`.
-/

open Localization Polynomial LaurentPolynomial
open Arche.Lessons.First.W6Points Fractions

/-- The integers other than `0` as a set of denominators. -/
def nonzero : Submonoid ℤ where
  carrier := {n | n ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- The odd integers as a set of denominators. -/
def odds : Submonoid ℤ where
  carrier := {n | Odd n}
  one_mem' := odd_one
  mul_mem' := Odd.mul

/-- The fractions `a/s` with `s` in `S`, as a subring of the rational numbers. -/
def fractionsIn (S : Submonoid ℤ) (h0 : (0 : ℤ) ∉ S) : Subring ℚ where
  carrier := {q | ∃ a : ℤ, ∃ s ∈ S, q = a / s}
  zero_mem' := ⟨0, 1, S.one_mem, by simp⟩
  one_mem' := ⟨1, 1, S.one_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, hs, rfl⟩
    exact ⟨-a, s, hs, by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    have s0 : (s : ℚ) ≠ 0 := by rintro h; exact h0 (by rwa [Int.cast_eq_zero.1 h] at hs)
    have t0 : (t : ℚ) ≠ 0 := by rintro h; exact h0 (by rwa [Int.cast_eq_zero.1 h] at ht)
    exact ⟨a * t + b * s, s * t, S.mul_mem hs ht, by push_cast; field_simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    exact ⟨a * b, s * t, S.mul_mem hs ht, by push_cast; rw [div_mul_div_comm]⟩

/-- A ring of fractions of the integers without the denominator `0` consists of rational numbers. -/
theorem fractions_equiv (S : Submonoid ℤ) (h0 : (0 : ℤ) ∉ S) :
    ∃ e : Localization S ≃+* fractionsIn S h0, ∀ (a : ℤ) (s : S), (e (mk a s) : ℚ) = a / (s : ℤ) := by
  have ne : ∀ s ∈ S, ((s : ℤ) : ℚ) ≠ 0 := fun s hs h => h0 (by rwa [Int.cast_eq_zero.1 h] at hs)
  let f : ℤ →+* fractionsIn S h0 := Int.castRingHom _
  have hf : ∀ a, ((f a : fractionsIn S h0) : ℚ) = a := fun a => by simp [f]
  have inv : ∀ s ∈ S, ∃ i : fractionsIn S h0, (i : ℚ) = 1 / (s : ℚ) ∧ f s * i = 1 := fun s hs =>
    ⟨⟨1 / (s : ℚ), 1, s, hs, by simp⟩, rfl, Subtype.ext (by
      push_cast
      rw [hf, mul_one_div, div_self (ne s hs)])⟩
  have val : ∀ (a : ℤ) (s : ℤ), s ∈ S → ((f a * Ring.inverse (f s) : fractionsIn S h0) : ℚ) = a / s := by
    intro a s hs
    obtain ⟨i, hi, h1⟩ := inv s hs
    have e : Ring.inverse (f s) = i := by
      have := Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one i h1)
      calc Ring.inverse (f s) = f s * i * Ring.inverse (f s) := by rw [h1, one_mul]
        _ = f s * Ring.inverse (f s) * i := by ring
        _ = i := by rw [this, one_mul]
    rw [e]
    push_cast
    rw [hf, hi, mul_one_div]
  obtain ⟨e, he⟩ := (fractions_universal S f).2.2 ⟨fun s hs => by
      obtain ⟨i, -, h1⟩ := inv s hs
      exact IsUnit.of_mul_eq_one i h1,
    fun a ha => ⟨1, S.one_mem, by
      have := congrArg (Subtype.val : _ → ℚ) ha
      rw [hf] at this
      rw [one_mul]
      exact_mod_cast this⟩,
    fun ⟨q, a, s, hs, hq⟩ => ⟨a, s, hs, Subtype.ext (hq.trans (val a s hs).symm)⟩⟩
  refine ⟨e, fun a s => ?_⟩
  rw [← val a s s.2]
  exact congrArg _ (forced (F := (e : _ →+* fractionsIn S h0)) he a s)

theorem zero_nonzero : (0 : ℤ) ∉ nonzero := fun h => h rfl

theorem zero_ten : (0 : ℤ) ∉ Submonoid.powers (10 : ℤ) := by
  rintro ⟨n, hn⟩
  exact pow_ne_zero n (by norm_num : (10 : ℤ) ≠ 0) hn

theorem zero_odds : (0 : ℤ) ∉ odds := fun h => by
  have : Odd (0 : ℤ) := h
  revert this
  decide

/-- The ring of the finite decimals. -/
def decimals : Subring ℚ := fractionsIn (Submonoid.powers 10) zero_ten

/-- The ring of the fractions with an odd denominator. -/
def oddFractions : Subring ℚ := fractionsIn odds zero_odds

theorem mem_decimals (q : ℚ) : q ∈ decimals ↔ ∃ (a : ℤ) (k : ℕ), q = a / 10 ^ k := by
  constructor
  · rintro ⟨a, _, ⟨k, rfl⟩, h⟩
    exact ⟨a, k, by simpa using h⟩
  · rintro ⟨a, k, h⟩
    exact ⟨a, 10 ^ k, ⟨k, rfl⟩, by simpa using h⟩

theorem mem_oddFractions (q : ℚ) : q ∈ oddFractions ↔ ∃ a b : ℤ, Odd b ∧ q = a / b := Iff.rfl

/-- The claim `m3`. In each row the isomorphism is the obvious one. -/
theorem certificate :
    -- all denominators other than `0`
    ((nonzero : Set ℤ) = {n | n ≠ 0} ∧
      ∃ e : Localization nonzero ≃+* ℚ, ∀ (a : ℤ) (s : nonzero), e (mk a s) = a / (s : ℤ)) ∧
    -- the powers of `10`
    ((decimals : Set ℚ) = {q : ℚ | ∃ (a : ℤ) (k : ℕ), q = a / 10 ^ k} ∧
      ∃ e : Localization (Submonoid.powers (10 : ℤ)) ≃+* decimals,
        ∀ (a : ℤ) (s : Submonoid.powers (10 : ℤ)), (e (mk a s) : ℚ) = a / (s : ℤ)) ∧
    -- the odd numbers
    ((odds : Set ℤ) = {n | Odd n} ∧ (oddFractions : Set ℚ) = {q : ℚ | ∃ a b : ℤ, Odd b ∧ q = a / b} ∧
      ∃ e : Localization odds ≃+* oddFractions,
        ∀ (a : ℤ) (s : odds), (e (mk a s) : ℚ) = a / (s : ℤ)) ∧
    -- polynomials with the denominators `1, X, X², …`
    (∀ (R : Type*) [CommRing R], ∃ e : Localization (Submonoid.powers (X : R[X])) ≃+* R[T;T⁻¹],
      ∀ (f : R[X]) (n : ℕ), e (mk f ⟨X ^ n, n, rfl⟩) = toLaurent f * T (-n)) ∧
    -- the clock with six hours
    ((oneTwoFour : Set (ZMod 6)) = {1, 2, 4} ∧ Nonempty (Localization oneTwoFour ≃+* ZMod 3)) := by
  refine ⟨⟨rfl, ?_⟩, ⟨Set.ext mem_decimals, fractions_equiv _ _⟩, ⟨rfl, rfl, fractions_equiv _ _⟩,
    fun R _ => ?_, rfl, ?_⟩
  · obtain ⟨e, he⟩ := fractions_equiv nonzero zero_nonzero
    have top : fractionsIn nonzero zero_nonzero = ⊤ := (Subring.eq_top_iff' _).2 fun q =>
      ⟨q.num, q.den, Int.natCast_ne_zero.2 q.den_nz, by
        rw [Int.cast_natCast]
        exact (Rat.num_div_den q).symm⟩
    exact ⟨e.trans ((RingEquiv.subringCongr top).trans Subring.topEquiv), he⟩
  · let e := IsLocalization.algEquiv (Submonoid.powers (X : R[X]))
      (Localization (Submonoid.powers (X : R[X]))) R[T;T⁻¹]
    refine ⟨e.toRingEquiv, fun f n => ?_⟩
    change e (mk f ⟨X ^ n, n, rfl⟩) = _
    have h1 : e (mk f ⟨X ^ n, n, rfl⟩) * T n = toLaurent f := by
      have hX : e (mk (X ^ n) 1) = T n := by
        rw [mk_one_eq_algebraMap, AlgEquiv.commutes]
        exact toLaurent_X_pow n
      rw [← hX, ← map_mul]
      have := mk_mul_den f (⟨X ^ n, n, rfl⟩ : Submonoid.powers (X : R[X]))
      rw [this, mk_one_eq_algebraMap, AlgEquiv.commutes]
      rfl
    rw [← h1, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  · obtain ⟨φ, -⟩ := Six.residues_three
    exact ⟨φ⟩

end Arche.Developments.InADenominator.Claim3
