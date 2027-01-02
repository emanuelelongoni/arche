import Arche.Developments.InADenominator.Claim3
import Arche.Lessons.First.W6Points.AdjoinInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.points.fractions.in-a-denominator.yaml`.

`Localization S` is the ring of fractions of a commutative ring with the denominators `S`, and `Localization.mk a s`
is the fraction `a/s`. `ZMod n` is the ring of remainders on division by `n`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.InADenominator

open Localization
open Arche.Developments.InADenominator
open Arche.Lessons.First.W6Points Fractions

/-! ### Which are equal? -/

/-- `dev.ring.points.fractions.in-a-denominator/equal-to-one`. With the denominators `1, 2, 4` in `ℤ/6`, the fractions
`4/1` and `5/2` are equal to `1/1`, and `2/1` and `3/4` are not. Equality of fractions means what the question says. -/
theorem equal_to_one :
    (((oneTwoFour : Set (ZMod 6)) = {1, 2, 4} ∧ ∀ a ∈ oneTwoFour, ∀ b ∈ oneTwoFour, a * b ∈ oneTwoFour) ∧
      ∀ (a b : ZMod 6) (s t : oneTwoFour), mk a s = mk b t ↔ ∃ u ∈ oneTwoFour, u * (a * t - b * s) = 0) ∧
    ((mk 4 1 : Localization oneTwoFour) = mk 1 1 ∧ (mk 2 1 : Localization oneTwoFour) ≠ mk 1 1 ∧
      (mk 5 ⟨2, two_mem⟩ : Localization oneTwoFour) = mk 1 1 ∧
      (mk 3 ⟨4, Or.inr (Or.inr rfl)⟩ : Localization oneTwoFour) ≠ mk 1 1) ∧
    -- the explanation
    ((∀ (a : ZMod 6) (s : oneTwoFour), mk a s = mk 1 1 ↔ ∃ u ∈ oneTwoFour, u * (a - s) = 0) ∧
      (4 : ZMod 6) - 1 = 3 ∧ (5 : ZMod 6) - 2 = 3 ∧ (2 : ZMod 6) * 3 = 0 ∧
      (2 : ZMod 6) - 1 = 1 ∧ (3 : ZMod 6) - 4 = -1 ∧
      ∀ u ∈ oneTwoFour, u * 1 ≠ 0 ∧ u * (-1) ≠ 0) := by
  have key : ∀ (a : ZMod 6) (s : oneTwoFour), mk a s = mk 1 1 ↔ ∃ u ∈ oneTwoFour, u * (a - s) = 0 := by
    intro a s
    rw [mk_eq_iff]
    simp only [Submonoid.coe_one, mul_one, one_mul]
  have none : ∀ u ∈ oneTwoFour, u * 1 ≠ 0 ∧ u * (-1) ≠ 0 := by
    intro u hu
    change u = 1 ∨ u = 2 ∨ u = 4 at hu
    revert u
    decide
  refine ⟨⟨⟨rfl, fun a ha b hb => oneTwoFour.mul_mem ha hb⟩, mk_eq_iff⟩, ⟨?_, ?_, ?_, ?_⟩,
    key, by decide, by decide, by decide, by decide, by decide, none⟩
  · exact (key _ _).2 ⟨2, two_mem, by change (2 : ZMod 6) * (4 - 1) = 0; decide⟩
  · rw [Ne, key]
    rintro ⟨u, hu, h⟩
    exact (none u hu).1 h
  · exact (key _ _).2 ⟨2, two_mem, by change (2 : ZMod 6) * (5 - 2) = 0; decide⟩
  · rw [Ne, key]
    rintro ⟨u, hu, h⟩
    exact (none u hu).2 h

/-- The set `A` contains `1` and with any two elements their product. -/
def Allowed (A : Set ℤ) : Prop := 1 ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A

/-- `dev.ring.points.fractions.in-a-denominator/allowed-denominators`. The integers that are not divisible by `5` and
the set of `1` and `-1` are such sets. The number `1` with all prime numbers, and the integers that are not divisible by
`6`, are not. -/
theorem allowed_denominators :
    (Allowed {n | ¬ 5 ∣ n} ∧ ¬ Allowed {n | n = 1 ∨ ∃ p : ℕ, p.Prime ∧ n = p} ∧ ¬ Allowed {n | ¬ 6 ∣ n} ∧
      Allowed {1, -1}) ∧
    -- the explanation
    ((∀ a b : ℤ, 5 ∣ a * b → 5 ∣ a ∨ 5 ∣ b) ∧
      Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℤ) * 3 = 6 ∧ ¬ Nat.Prime 6 ∧ ¬ (6 : ℤ) ∣ 2 ∧ ¬ (6 : ℤ) ∣ 3) := by
  have five : ∀ a b : ℤ, 5 ∣ a * b → 5 ∣ a ∨ 5 ∣ b := fun a b =>
    (Nat.prime_iff_prime_int.1 Nat.prime_five).dvd_or_dvd
  refine ⟨⟨⟨by change ¬ (5 : ℤ) ∣ 1; norm_num, fun a ha b hb h => (five a b h).elim ha hb⟩,
    fun h => ?_, fun h => ?_, ?_⟩, five, by norm_num⟩
  · rcases h.2 2 (Or.inr ⟨2, Nat.prime_two, rfl⟩) 3 (Or.inr ⟨3, Nat.prime_three, rfl⟩) with h | ⟨p, hp, h⟩
    · norm_num at h
    · have : p = 6 := by omega
      rw [this] at hp
      norm_num at hp
  · exact h.2 2 (by change ¬ (6 : ℤ) ∣ 2; norm_num) 3 (by change ¬ (6 : ℤ) ∣ 3; norm_num) (by norm_num)
  · refine ⟨Or.inl rfl, ?_⟩
    rintro a (rfl | rfl) b (rfl | rfl) <;> simp

/-! ### What does it cost? -/

/-- If `s` gets an inverse under a surjective map `f` that sends only elements to `0` that a power of `s` kills, then
the fractions with the powers of `s` below are the target of `f`. -/
theorem fractions_are {R T : Type*} [CommRing R] [CommRing T] (s : R) (f : R →+* T) (hu : IsUnit (f s))
    (hk : ∀ a, f a = 0 → ∃ n : ℕ, s ^ n * a = 0) (hs : Function.Surjective f) :
    Nonempty (Localization (Submonoid.powers s) ≃+* T) := by
  obtain ⟨e, -⟩ := (fractions_universal (Submonoid.powers s) f).2.2 ⟨by
      rintro _ ⟨n, rfl⟩
      simpa using hu.pow n,
    fun a ha => (hk a ha).imp' (s ^ ·) fun n h => ⟨⟨n, rfl⟩, h⟩,
    fun t => (hs t).imp fun a ha => ⟨1, Submonoid.one_mem _, by simp [ha]⟩⟩
  exact ⟨e⟩

theorem card_of {R T : Type*} [CommRing R] [CommRing T] {s : R}
    (h : Nonempty (Localization (Submonoid.powers s) ≃+* T)) :
    Nat.card (Localization (Submonoid.powers s)) = Nat.card T :=
  h.elim fun e => Nat.card_congr e.toEquiv

/-- `dev.ring.points.fractions.in-a-denominator/how-many-hours-are-left`. The numbers of fractions are `3, 4, 12, 1`.
Equality of fractions means what the question says. The powers of `2` kill exactly the multiples of `3`, and the powers
of `3` exactly the multiples of `4`, and the rings that are left are `ℤ/3`, `ℤ/4` and `ℤ/12`. -/
theorem how_many_hours_are_left :
    (Nat.card (Localization (Submonoid.powers (2 : ZMod 12))) = 3 ∧
      Nat.card (Localization (Submonoid.powers (3 : ZMod 12))) = 4 ∧
      Nat.card (Localization (Submonoid.powers (5 : ZMod 12))) = 12 ∧
      Nat.card (Localization (Submonoid.powers (6 : ZMod 12))) = 1) ∧
    (∀ (s a b : ZMod 12) (t r : Submonoid.powers s),
      mk a t = mk b r ↔ ∃ n : ℕ, s ^ n * (a * r - b * t) = 0) ∧
    -- the explanation
    ((∀ a : ZMod 12, (∃ n : ℕ, 2 ^ n * a = 0) ↔ ∃ c, a = 3 * c) ∧ (4 : ZMod 12) * 3 = 0 ∧
      Nonempty (Localization (Submonoid.powers (2 : ZMod 12)) ≃+* ZMod 3) ∧ IsUnit (2 : ZMod 3)) ∧
    ((∀ a : ZMod 12, (∃ n : ℕ, 3 ^ n * a = 0) ↔ ∃ c, a = 4 * c) ∧
      Nonempty (Localization (Submonoid.powers (3 : ZMod 12)) ≃+* ZMod 4)) ∧
    ((5 : ZMod 12) * 5 = 1 ∧ Nonempty (Localization (Submonoid.powers (5 : ZMod 12)) ≃+* ZMod 12)) ∧
    ((6 : ZMod 12) * 6 = 0 ∧ ∀ x y : Localization (Submonoid.powers (6 : ZMod 12)), x = y) := by
  have k2 : ∀ a : ZMod 12, (∃ n : ℕ, 2 ^ n * a = 0) ↔ ∃ c, a = 3 * c := by
    refine fun a => ⟨fun ⟨n, h⟩ => ?_, fun h => ⟨2, by revert a; decide⟩⟩
    have cancel : ∀ b : ZMod 12, (∃ c, 2 * b = 3 * c) → ∃ c, b = 3 * c := by decide
    have pow : ∀ (m : ℕ) (b : ZMod 12), 2 ^ m * b = 0 → ∃ c, b = 3 * c := by
      intro m
      induction m with
      | zero => exact fun b hb => ⟨0, by simpa using hb⟩
      | succ m im => exact fun b hb => cancel b (im _ (by rw [← hb]; ring))
    exact pow n a h
  have k3 : ∀ a : ZMod 12, (∃ n : ℕ, 3 ^ n * a = 0) ↔ ∃ c, a = 4 * c := by
    refine fun a => ⟨fun ⟨n, h⟩ => ?_, fun h => ⟨1, by revert a; decide⟩⟩
    have cancel : ∀ b : ZMod 12, (∃ c, 3 * b = 4 * c) → ∃ c, b = 4 * c := by decide
    have pow : ∀ (m : ℕ) (b : ZMod 12), 3 ^ m * b = 0 → ∃ c, b = 4 * c := by
      intro m
      induction m with
      | zero => exact fun b hb => ⟨0, by simpa using hb⟩
      | succ m im => exact fun b hb => cancel b (im _ (by rw [← hb]; ring))
    exact pow n a h
  have u2 : IsUnit (2 : ZMod 3) := .of_mul_eq_one 2 (by decide)
  have e2 : Nonempty (Localization (Submonoid.powers (2 : ZMod 12)) ≃+* ZMod 3) :=
    fractions_are 2 (ZMod.castHom (by decide) (ZMod 3)) (by rw [map_ofNat]; exact u2)
      (fun a h => ⟨2, by revert a; decide⟩) (ZMod.castHom_surjective _)
  have e3 : Nonempty (Localization (Submonoid.powers (3 : ZMod 12)) ≃+* ZMod 4) :=
    fractions_are 3 (ZMod.castHom (by decide) (ZMod 4))
      (by rw [map_ofNat]; exact .of_mul_eq_one 3 (by decide))
      (fun a h => ⟨1, by revert a; decide⟩) (ZMod.castHom_surjective _)
  have e5 : Nonempty (Localization (Submonoid.powers (5 : ZMod 12)) ≃+* ZMod 12) :=
    fractions_are 5 (RingHom.id _) (.of_mul_eq_one 5 (by decide)) (fun a h => ⟨0, by simpa using h⟩)
      Function.surjective_id
  have eq6 : ∀ x y : Localization (Submonoid.powers (6 : ZMod 12)), x = y := by
    intro x y
    induction x using Localization.induction_on with | _ x
    induction y using Localization.induction_on with | _ y
    exact (mk_eq_iff _ _ _ _).2 ⟨0, ⟨2, by decide⟩, zero_mul _⟩
  refine ⟨⟨by rw [card_of e2, Nat.card_zmod], by rw [card_of e3, Nat.card_zmod],
      by rw [card_of e5, Nat.card_zmod], ?_⟩, fun s a b t r => ?_, ⟨k2, by decide, e2, u2⟩, ⟨k3, e3⟩,
    ⟨by decide, e5⟩, by decide, eq6⟩
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨eq6⟩, ⟨0⟩⟩
  · rw [mk_eq_iff]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨_, ⟨n, rfl⟩, h⟩⟩

/-- `dev.ring.points.fractions.in-a-denominator/which-become-zero`. Every ring homomorphism from `ℤ/30` to a commutative
ring in which the image of `6` has an inverse sends `5` and `15` to `0`. The remainder on division by `5` is such a
homomorphism, and it sends `6` to `1` and `3` to `3`, which are not `0`. -/
theorem which_become_zero :
    (∀ (T : Type*) [CommRing T] (f : ZMod 30 →+* T), IsUnit (f 6) → f 5 = 0 ∧ f 15 = 0) ∧
    (∃ f : ZMod 30 →+* ZMod 5, IsUnit (f 6) ∧ (f 6 = 1 ∧ f 6 ≠ 0) ∧ (f 3 = 3 ∧ f 3 ≠ 0)) ∧
    -- the explanation
    ((6 : ZMod 30) * 5 = 0 ∧ (6 : ZMod 30) * 15 = 0) ∧
    -- the note on `6`
    ∀ (T : Type*) [CommRing T], (1 : T) ≠ 0 → ¬ IsUnit (0 : T) := by
  refine ⟨fun T _ f h => ⟨h.mul_right_eq_zero.1 ?_, h.mul_right_eq_zero.1 ?_⟩,
    ⟨ZMod.castHom (by decide) _, ?_⟩, by decide, fun T _ h h0 => h (isUnit_zero_iff.1 h0).symm⟩
  · rw [← map_mul, show (6 : ZMod 30) * 5 = 0 by decide, map_zero]
  · rw [← map_mul, show (6 : ZMod 30) * 15 = 0 by decide, map_zero]
  · rw [map_ofNat, map_ofNat]
    exact ⟨.of_mul_eq_one 1 (by decide), by decide, by decide⟩

/-! ### Where does a fraction go? -/

/-- `dev.ring.points.fractions.in-a-denominator/values-of-fractions`. The four values are `5, 2, 4, 3`, with the
inverse in `ℤ/p`, and no denominator is divisible by its prime. -/
theorem values_of_fractions :
    ((1 * 3⁻¹ : ZMod 7) = 5 ∧ (3 * 4⁻¹ : ZMod 5) = 2 ∧ (1 * 3⁻¹ : ZMod 11) = 4 ∧
      (5 * 6⁻¹ : ZMod 13) = 3) ∧
    -- the inverses are the ones that the question means
    ((∀ x : ZMod 7, 3 * x = 1 ↔ x = 3⁻¹) ∧ (∀ x : ZMod 5, 4 * x = 1 ↔ x = 4⁻¹) ∧
      (∀ x : ZMod 11, 3 * x = 1 ↔ x = 3⁻¹) ∧ ∀ x : ZMod 13, 6 * x = 1 ↔ x = 6⁻¹) ∧
    (Nat.Prime 7 ∧ Nat.Prime 5 ∧ Nat.Prime 11 ∧ Nat.Prime 13) ∧
    -- the explanation
    ((3 : ZMod 7) * 5 = 1 ∧ ((4 : ZMod 5) * 4 = 1 ∧ (3 : ZMod 5) * 4 = 2) ∧ (3 : ZMod 11) * 4 = 1 ∧
      (6 : ZMod 13) * 11 = 1 ∧ (5 : ZMod 13) * 11 = 3) := by
  have m7 : (3 : ZMod 7) * 5 = 1 := by decide
  have m5 : (4 : ZMod 5) * 4 = 1 := by decide
  have m11 : (3 : ZMod 11) * 4 = 1 := by decide
  have m13 : (6 : ZMod 13) * 11 = 1 := by decide
  have v : ((1 * 5 : ZMod 7) = 5 ∧ (3 * 4 : ZMod 5) = 2 ∧ (1 * 4 : ZMod 11) = 4 ∧ (5 * 11 : ZMod 13) = 3) ∧
      (∀ x : ZMod 7, 3 * x = 1 ↔ x = 5) ∧ (∀ x : ZMod 5, 4 * x = 1 ↔ x = 4) ∧
      (∀ x : ZMod 11, 3 * x = 1 ↔ x = 4) ∧ ∀ x : ZMod 13, 6 * x = 1 ↔ x = 11 := by decide
  have e : (3 : ZMod 5) * 4 = 2 ∧ (5 : ZMod 13) * 11 = 3 := by decide
  have f5 := Fact.mk Nat.prime_five
  have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have f11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have f13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [inv_eq_of_mul_eq_one_right m7, inv_eq_of_mul_eq_one_right m5, inv_eq_of_mul_eq_one_right m11,
    inv_eq_of_mul_eq_one_right m13]
  exact ⟨v.1, v.2, ⟨f7.out, f5.out, f11.out, f13.out⟩, m7, ⟨m5, e.1⟩, m11, m13, e.2⟩

/-- There is a ring homomorphism to `T` exactly if every odd integer has an inverse in `T`. -/
theorem maps_from_odd (T : Type*) [CommRing T] :
    Nonempty (Claim3.oddFractions →+* T) ↔ ∀ b : ℤ, Odd b → IsUnit (b : T) := by
  obtain ⟨e, -⟩ := Claim3.fractions_equiv Claim3.odds Claim3.zero_odds
  have h := (fractions_universal Claim3.odds (Int.castRingHom T)).1.1
  constructor
  · rintro ⟨φ⟩
    exact h.1 ⟨φ.comp (e.toRingHom : _ →+* Claim3.oddFractions), fun a => by
      rw [mk_one_eq_algebraMap]
      exact RingHom.congr_fun (RingHom.ext_int
        ((φ.comp (e.toRingHom : _ →+* Claim3.oddFractions)).comp (algebraMap ℤ _)) (Int.castRingHom T)) a⟩
  · intro hb
    obtain ⟨F, -⟩ := h.2 hb
    exact ⟨F.comp (e.symm.toRingHom : Claim3.oddFractions →+* _)⟩

/-- `dev.ring.points.fractions.in-a-denominator/maps-from-odd-denominators`. The fractions `a/b` with integers `a` and
`b`, where `b` is odd, form a subring of `ℚ`. There is a ring homomorphism from it to `ℤ/2`, to `ℤ/4` and to `ℚ`, and
none to `ℤ/3`. In general there is one to a commutative ring exactly if every odd integer has an inverse there. -/
theorem maps_from_odd_denominators :
    (Claim3.oddFractions : Set ℚ) = {q : ℚ | ∃ a b : ℤ, Odd b ∧ q = a / b} ∧
    (Nonempty (Claim3.oddFractions →+* ZMod 2) ∧ Nonempty (Claim3.oddFractions →+* ZMod 4) ∧
      ¬ Nonempty (Claim3.oddFractions →+* ZMod 3) ∧ Nonempty (Claim3.oddFractions →+* ℚ)) ∧
    -- the explanation
    (∀ (T : Type*) [CommRing T],
      Nonempty (Claim3.oddFractions →+* T) ↔ ∀ b : ℤ, Odd b → IsUnit (b : T)) ∧
    ((∀ b : ℤ, Odd b → (b : ZMod 2) = 1) ∧ (∀ b : ℤ, Odd b → (b : ZMod 4) = 1 ∨ (b : ZMod 4) = 3) ∧
      (3 : ZMod 4) * 3 = 1 ∧ Odd (3 : ℤ) ∧ (3 : ZMod 3) = 0 ∧ ¬ IsUnit (0 : ZMod 3)) := by
  have o2 : ∀ b : ℤ, Odd b → (b : ZMod 2) = 1 := by
    rintro _ ⟨k, rfl⟩
    push_cast
    generalize (k : ZMod 2) = x
    revert x; decide
  have o4 : ∀ b : ℤ, Odd b → (b : ZMod 4) = 1 ∨ (b : ZMod 4) = 3 := by
    rintro _ ⟨k, rfl⟩
    push_cast
    generalize (k : ZMod 4) = x
    revert x; decide
  have n3 : ¬ IsUnit (0 : ZMod 3) := fun h => absurd (isUnit_zero_iff.1 h) (by decide)
  refine ⟨rfl, ⟨(maps_from_odd _).2 fun b hb => ?_, (maps_from_odd _).2 fun b hb => ?_, fun h => ?_,
    ⟨Claim3.oddFractions.subtype⟩⟩, fun T _ => maps_from_odd T, o2, o4, by decide, by decide, by decide, n3⟩
  · rw [o2 b hb]; exact isUnit_one
  · rcases o4 b hb with h | h <;> rw [h]
    · exact isUnit_one
    · exact .of_mul_eq_one 3 (by decide)
  · have := (maps_from_odd _).1 h 3 (by decide)
    rw [show ((3 : ℤ) : ZMod 3) = 0 by decide] at this
    exact n3 this

/-! ### Impose an inverse -/

open Polynomial in
/-- `dev.ring.points.fractions.in-a-denominator/half-on-four-hours`. The quotient of the polynomials over `ℤ/4` by the
multiples of `2X - 1` has exactly one element. In every commutative ring to which `ℤ/4` maps and in which some `x`
satisfies `2x = 1`, one has `1 = (2x)(2x) = 4x² = 0`, and so every element is `0`. -/
theorem half_on_four_hours :
    Nat.card ((ZMod 4)[X] ⧸ Ideal.span {C (2 : ZMod 4) * X - 1}) = 1 ∧
    ∀ (T : Type*) [CommRing T] (f : ZMod 4 →+* T) (x : T), f 2 * x = 1 →
      ((1 : T) = (f 2 * x) * (f 2 * x) ∧ (f 2 * x) * (f 2 * x) = f 4 * x ^ 2 ∧ f 4 * x ^ 2 = 0) ∧
      ∀ a : T, a = 0 := by
  refine ⟨?_, fun T _ f x h => ?_⟩
  · have : Subsingleton ((ZMod 4)[X] ⧸ Ideal.span {C (2 : ZMod 4) * X - 1}) :=
      (AdjoinInverse.adjoin_inverse (2 : ZMod 4)).2.2.2 ⟨2, by decide⟩
    exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩
  · have h4 : f 4 = 0 := by rw [show (4 : ZMod 4) = 0 by decide, map_zero]
    have h22 : f 2 * f 2 = f 4 := by rw [← map_mul]; congr 1
    have h1 : (1 : T) = (f 2 * x) * (f 2 * x) := by rw [h, one_mul]
    have h2 : (f 2 * x) * (f 2 * x) = f 4 * x ^ 2 := by rw [← h22]; ring
    have h3 : f 4 * x ^ 2 = 0 := by rw [h4, zero_mul]
    exact ⟨⟨h1, h2, h3⟩, fun a => by rw [← mul_one a, h1, h2, h3, mul_zero]⟩

/-- The number `q` can be written as `a₀ + a₁ · 1/6 + … + aₙ · (1/6)ⁿ` with integers `a₀, …, aₙ`. -/
def WithSixth (q : ℚ) : Prop :=
  ∃ (n : ℕ) (a : ℕ → ℤ), q = ∑ i ∈ Finset.range (n + 1), (a i : ℚ) * (1 / 6) ^ i

/-- Such a sum can be written with the denominator `6ⁿ`. -/
theorem common_denominator (n : ℕ) (a : ℕ → ℤ) :
    ∃ b : ℤ, ∑ i ∈ Finset.range (n + 1), (a i : ℚ) * (1 / 6) ^ i = b / 6 ^ n := by
  induction n with
  | zero => exact ⟨a 0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b * 6 + a (n + 1), ?_⟩
    rw [Finset.sum_range_succ, hb]
    push_cast
    rw [one_div_pow, pow_succ]
    field_simp

/-- Conversely `b/6ⁿ` is such a sum with one term. -/
theorem withSixth_of (b : ℤ) (n : ℕ) : WithSixth (b / 6 ^ n) := by
  refine ⟨n, fun i => if i = n then b else 0, ?_⟩
  rw [Finset.sum_eq_single n (fun i _ h => by simp [h]) (fun h => by simp at h)]
  simp [div_eq_mul_inv]

/-- `dev.ring.points.fractions.in-a-denominator/numbers-made-with-a-sixth`. The numbers `1/4`, `5/9` and `7/12` can be
written in this way, and `1/10` cannot, because every prime factor of the denominator in lowest terms is `2` or `3`. -/
theorem numbers_made_with_a_sixth :
    (WithSixth (1 / 4) ∧ WithSixth (5 / 9) ∧ ¬ WithSixth (1 / 10) ∧ WithSixth (7 / 12)) ∧
    -- the explanation
    ((∀ (n : ℕ) (a : ℕ → ℤ),
        ∃ b : ℤ, ∑ i ∈ Finset.range (n + 1), (a i : ℚ) * (1 / 6) ^ i = b / 6 ^ n) ∧
      ∀ q : ℚ, WithSixth q → ∀ p : ℕ, p.Prime → p ∣ q.den → p = 2 ∨ p = 3) ∧
    ((1 / 4 : ℚ) = 9 / 36 ∧ (5 / 9 : ℚ) = 20 / 36 ∧ (7 / 12 : ℚ) = 21 / 36) := by
  have den : ∀ q : ℚ, WithSixth q → ∀ p : ℕ, p.Prime → p ∣ q.den → p = 2 ∨ p = 3 := by
    rintro q ⟨n, a, h⟩ p hp hd
    obtain ⟨b, hb⟩ := common_denominator n a
    have h6 : (q.den : ℤ) ∣ 6 ^ n := by
      have := Rat.den_dvd b (6 ^ n)
      rw [Rat.divInt_eq_div] at this
      push_cast at this
      rwa [← hb, ← h] at this
    have : p ∣ 6 := hp.dvd_of_dvd_pow (hd.trans (by exact_mod_cast h6))
    rw [show 6 = 2 * 3 by norm_num, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three] at this
    exact this
  refine ⟨⟨?_, ?_, fun h => ?_, ?_⟩, ⟨common_denominator, den⟩, by norm_num⟩
  · convert withSixth_of 9 2 using 1; norm_num
  · convert withSixth_of 20 2 using 1; norm_num
  · have := den _ h 5 Nat.prime_five (by norm_num)
    omega
  · convert withSixth_of 21 2 using 1; norm_num

end Arche.Drills.Items.InADenominator
