import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Units modulo a power of two

For `e ≥ 3` the units modulo `2 ^ e` are the classes `± 5 ^ i`, so they are not cyclic. That they are
not cyclic is also proved by repeated squaring.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPowersOfTwo

open Subgroup

/-- The number of units modulo `2 ^ (n + 1)`. -/
theorem card_units (n : ℕ) : Nat.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- The square of an odd number is `1` modulo `8`, and each further squaring gains a factor `2`. -/
theorem repeated_squaring (a : ℤ) (k : ℕ) :
    ∃ x : ℤ, (1 + 2 * a) ^ 2 ^ (k + 1) = 1 + 2 ^ (k + 3) * x := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := (Int.even_mul_succ_self a).two_dvd
    exact ⟨b, by linear_combination 4 * hb⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x + 2 ^ (k + 2) * x ^ 2, ?_⟩
    rw [pow_succ 2 (k + 1), pow_mul, hx]
    ring

/-- `grp.homs.units-mod-power-of-two.proof-repeated-squaring`: `e - 2` squarings of an odd number reach
`1` modulo `2 ^ e`, so no unit has order `2 ^ (e - 1)`, the order of the group. -/
theorem exponent_bound (e : ℕ) (he : 3 ≤ e) :
    (∀ u : (ZMod (2 ^ e))ˣ, u ^ 2 ^ (e - 2) = 1) ∧
    Nat.card (ZMod (2 ^ e))ˣ = 2 ^ (e - 1) ∧ ¬ IsCyclic (ZMod (2 ^ e))ˣ := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 3 := ⟨e - 3, by omega⟩
  have card : Nat.card (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 2) := card_units (n + 2)
  have bound : ∀ u : (ZMod (2 ^ (n + 3)))ˣ, u ^ 2 ^ (n + 1) = 1 := by
    intro u
    obtain ⟨v, hv⟩ := ZMod.intCast_surjective (u : ZMod (2 ^ (n + 3)))
    have cop : IsCoprime ((2 ^ (n + 3) : ℕ) : ℤ) v :=
      (ZMod.isUnit_intCast_iff_isCoprime v _).mp (hv ▸ u.isUnit)
    have odd : Odd v := by
      rw [← Int.not_even_iff_odd]
      intro even
      have two : (2 : ℤ) ∣ ((2 ^ (n + 3) : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self 2 (by omega)
      have := cop.isUnit_of_dvd' two even.two_dvd
      exact absurd (Int.isUnit_iff.mp this) (by norm_num)
    obtain ⟨a, ha⟩ := odd
    obtain ⟨x, hx⟩ := repeated_squaring a n
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, ← hv, ha, add_comm (2 * a) 1, ← Int.cast_pow, hx]
    have zero : (2 : ZMod (2 ^ (n + 3))) ^ (n + 3) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 ^ (n + 3))
    push_cast
    rw [zero, zero_mul, add_zero]
  refine ⟨bound, card, fun cyclic => ?_⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyclic
  have le : orderOf g ≤ 2 ^ (n + 1) :=
    Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one (bound g))
  rw [hg, card] at le
  exact absurd le (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) (by omega)))

/-- The cited lemma on powers near one, for `5 = 1 + 4`: `5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) w`, `w` odd. -/
theorem power_of_five (k : ℕ) : ∃ w : ℤ, Odd w ∧ (5 : ℤ) ^ 2 ^ k = 1 + 2 ^ (k + 2) * w := by
  induction k with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ k ih =>
    obtain ⟨w, hw, eq⟩ := ih
    refine ⟨w + 2 * (2 ^ k * w ^ 2), hw.add_even (even_two_mul _), ?_⟩
    rw [pow_succ 2 k, pow_mul, eq]
    ring

/-- The class of a sign, as a unit. -/
def sign (n : ℕ) : ℤˣ →* (ZMod n)ˣ := Units.map (Int.castRingHom (ZMod n) : ℤ →* ZMod n)

theorem sign_val (n : ℕ) (s : ℤˣ) : ((sign n s : (ZMod n)ˣ) : ZMod n) = ((s : ℤ) : ZMod n) := rfl

theorem sign_neg_one (n : ℕ) : sign n (-1) = -1 := Units.ext (by rw [sign_val]; simp)

/-- `grp.homs.units-mod-power-of-two.proof-split-off-minus-one`: the powers of `5` are `1` modulo `4`
and `-1` is not, so the `2 ^ (e - 1)` classes `± 5 ^ i` are distinct, and they are all the units.
Parts 2 and 3 are read off from this list. -/
theorem units_mod_power_of_two :
    ((∀ u : (ZMod 2)ˣ, u = 1) ∧ (∀ x : ZMod 4, IsUnit x ↔ x = 1 ∨ x = 3) ∧
      IsCyclic (ZMod 4)ˣ ∧ Nat.card (ZMod 4)ˣ = 2) ∧
    ∀ e : ℕ, 3 ≤ e →
      ((∀ u : (ZMod (2 ^ e))ˣ, ∃! t : ℤˣ × ℕ,
          t.2 < 2 ^ (e - 2) ∧ (u : ZMod (2 ^ e)) = ((t.1 : ℤ) : ZMod (2 ^ e)) * 5 ^ t.2) ∧
        (∃ v : (ZMod (2 ^ e))ˣ, (v : ZMod (2 ^ e)) = 5 ∧
          Nat.card (zpowers (-1 : (ZMod (2 ^ e))ˣ)) = 2 ∧ Nat.card (zpowers v) = 2 ^ (e - 2) ∧
          (zpowers (-1 : (ZMod (2 ^ e))ˣ)).Normal ∧ (zpowers v).Normal ∧
          zpowers (-1 : (ZMod (2 ^ e))ˣ) ⊓ zpowers v = ⊥ ∧
          zpowers (-1 : (ZMod (2 ^ e))ˣ) ⊔ zpowers v = ⊤) ∧
        Nonempty ((ZMod (2 ^ e))ˣ ≃*
          Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (e - 2))))) ∧
      ((∀ u : (ZMod (2 ^ e))ˣ, u ^ 2 ^ (e - 2) = 1) ∧
        (∀ x : ZMod (2 ^ e), x ^ 2 = 1 ↔
          x = 1 ∨ x = -1 ∨ x = 2 ^ (e - 1) + 1 ∨ x = 2 ^ (e - 1) - 1) ∧
        [(1 : ZMod (2 ^ e)), -1, 2 ^ (e - 1) + 1, 2 ^ (e - 1) - 1].Nodup ∧
        ¬ IsCyclic (ZMod (2 ^ e))ˣ) := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨3, 3, by decide, by decide⟩, fun x => mem_zpowers_iff.mpr ?_⟩
    have : ∀ x : (ZMod 4)ˣ, x = 1 ∨ x = ⟨3, 3, by decide, by decide⟩ := by decide
    rcases this x with rfl | rfl
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  intro e he
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 3 := ⟨e - 3, by omega⟩
  rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega]
  have card : Nat.card (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 2) := card_units (n + 2)
  -- The unit `5` and its order.
  have order5 : orderOf (5 : ZMod (2 ^ (n + 3))) = 2 ^ (n + 1) := ZMod.orderOf_five (n + 1)
  obtain ⟨v, hv⟩ : IsUnit (5 : ZMod (2 ^ (n + 3))) :=
    IsUnit.of_pow_eq_one (pow_orderOf_eq_one _) (by rw [order5]; positivity)
  have order : orderOf v = 2 ^ (n + 1) := by rw [← orderOf_units, hv, order5]
  -- Reduction modulo `4`.
  have four : 4 ∣ 2 ^ (n + 3) := ⟨2 ^ (n + 1), by ring⟩
  let red : (ZMod (2 ^ (n + 3)))ˣ →* (ZMod 4)ˣ := ZMod.unitsMap four
  have red_five : red v = 1 := by
    refine Units.ext ?_
    change ZMod.castHom four (ZMod 4) v = 1
    rw [hv, map_ofNat]
    decide
  have red_sign : ∀ s : ℤˣ, red (sign _ s) = sign 4 s := fun s => by
    refine Units.ext ?_
    change ZMod.castHom four (ZMod 4) ((s : ℤ) : ZMod (2 ^ (n + 3))) = ((s : ℤ) : ZMod 4)
    rw [map_intCast]
  have sign_injective : ∀ s t : ℤˣ, sign 4 s = sign 4 t → s = t := by decide
  -- The units `± 5 ^ i` are distinct.
  let f : ℤˣ × Fin (2 ^ (n + 1)) → (ZMod (2 ^ (n + 3)))ˣ := fun t => sign _ t.1 * v ^ (t.2 : ℕ)
  have injective : Function.Injective f := by
    rintro ⟨s, i⟩ ⟨t, j⟩ eq
    have eq : sign _ s * v ^ (i : ℕ) = sign _ t * v ^ (j : ℕ) := eq
    have signs : s = t := by
      have := congrArg red eq
      simp only [map_mul, map_pow, red_five, one_pow, mul_one, red_sign] at this
      exact sign_injective s t this
    subst signs
    have powers := mul_left_cancel eq
    have : (i : ℕ) = j := pow_injOn_Iio_orderOf (by simp [order]) (by simp [order]) powers
    rw [Fin.ext this]
  -- They are as many as the units.
  have surjective : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, ?_⟩).2
    rw [← Nat.card_eq_fintype_card (α := (ZMod (2 ^ (n + 3)))ˣ), card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_units_int]
    ring
  have form : ∀ u : (ZMod (2 ^ (n + 3)))ˣ, ∃ s : ℤˣ, ∃ i < 2 ^ (n + 1), u = sign _ s * v ^ i :=
    fun u => by
      obtain ⟨⟨s, i⟩, h⟩ := surjective u
      exact ⟨s, i, i.2, h.symm⟩
  -- The two subgroups.
  have red_neg : red (-1) ≠ 1 := by
    rw [← sign_neg_one, red_sign]
    decide
  have neg_ne : (-1 : (ZMod (2 ^ (n + 3)))ˣ) ≠ 1 := fun h => red_neg (by rw [h, map_one])
  have neg_sq : (-1 : (ZMod (2 ^ (n + 3)))ˣ) ^ 2 = 1 := by simp
  have order_neg : orderOf (-1 : (ZMod (2 ^ (n + 3)))ˣ) = 2 := orderOf_eq_prime neg_sq neg_ne
  have sign_mem : ∀ s : ℤˣ, sign (2 ^ (n + 3)) s = 1 ∨ sign (2 ^ (n + 3)) s = -1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (sign_neg_one _)
  have red_power : ∀ x ∈ zpowers v, red x = 1 := by
    rintro _ ⟨k, rfl⟩
    change red (v ^ k) = 1
    rw [map_zpow, red_five, one_zpow]
  have in_neg : ∀ x ∈ zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ), x = 1 ∨ x = -1 := by
    rintro _ ⟨k, rfl⟩
    change (-1 : (ZMod (2 ^ (n + 3)))ˣ) ^ k = 1 ∨ (-1 : (ZMod (2 ^ (n + 3)))ˣ) ^ k = -1
    rcases Int.even_or_odd k with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  have meet : zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ) ⊓ zpowers v = ⊥ := by
    refine (eq_bot_iff_forall _).mpr fun x hx => ?_
    rcases in_neg x hx.1 with h | h
    · exact h
    · exact absurd (h ▸ red_power x hx.2) red_neg
  have join : zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ) ⊔ zpowers v = ⊤ := by
    refine (eq_top_iff' _).mpr fun u => ?_
    obtain ⟨s, i, -, rfl⟩ := form u
    refine mul_mem_sup ?_ (pow_mem (mem_zpowers v) i)
    rcases sign_mem s with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact mem_zpowers _
  have size_neg : Nat.card (zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ)) = 2 :=
    (Nat.card_zpowers _).trans order_neg
  have size_five : Nat.card (zpowers v) = 2 ^ (n + 1) := (Nat.card_zpowers _).trans order
  -- The unit `5 ^ (2 ^ n)` is `2 ^ (n + 2) + 1`.
  have zero : (2 : ZMod (2 ^ (n + 3))) ^ (n + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (n + 3))
  have middle : ((v ^ 2 ^ n : (ZMod (2 ^ (n + 3)))ˣ) : ZMod (2 ^ (n + 3))) = 2 ^ (n + 2) + 1 := by
    obtain ⟨w, ⟨y, hy⟩, eq⟩ := power_of_five n
    have := congrArg (Int.cast : ℤ → ZMod (2 ^ (n + 3))) eq
    rw [hy] at this
    push_cast at this
    rw [Units.val_pow_eq_pow_val, hv, this]
    linear_combination (y : ZMod (2 ^ (n + 3))) * zero
  have neg_middle : ((-(v ^ 2 ^ n) : (ZMod (2 ^ (n + 3)))ˣ) : ZMod (2 ^ (n + 3))) =
      2 ^ (n + 2) - 1 := by
    rw [Units.val_neg, middle]
    linear_combination -zero
  have middle_sq : (v ^ 2 ^ n) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← order, pow_orderOf_eq_one]
  have middle_ne : v ^ 2 ^ n ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one h)
    rw [order] at this
    exact absurd this (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have red_middle : red (v ^ 2 ^ n) = 1 := red_power _ (pow_mem (mem_zpowers v) _)
  have middle_ne_neg : v ^ 2 ^ n ≠ -1 := fun h => red_neg (h ▸ red_middle)
  -- Part 3, first sentence.
  have bound : ∀ u : (ZMod (2 ^ (n + 3)))ˣ, u ^ 2 ^ (n + 1) = 1 := by
    intro u
    obtain ⟨s, i, -, rfl⟩ := form u
    have even : s ^ 2 ^ (n + 1) = 1 := by rw [pow_succ', pow_mul, Int.units_sq, one_pow]
    rw [mul_pow, ← map_pow, even, map_one, one_mul, ← pow_mul, mul_comm, pow_mul, ← order,
      pow_orderOf_eq_one, one_pow]
  -- The square roots of `1`.
  have roots : ∀ u : (ZMod (2 ^ (n + 3)))ˣ, u ^ 2 = 1 →
      u = 1 ∨ u = -1 ∨ u = v ^ 2 ^ n ∨ u = -(v ^ 2 ^ n) := by
    intro u hu
    obtain ⟨s, i, hi, rfl⟩ := form u
    have square : v ^ (2 * i) = 1 := by
      rw [mul_pow, ← map_pow, Int.units_sq, map_one, one_mul, ← pow_mul, mul_comm] at hu
      exact hu
    have dvd : 2 * 2 ^ n ∣ 2 * i := by
      rw [← pow_succ', ← order]
      exact orderOf_dvd_of_pow_eq_one square
    obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos dvd
    have : j < 2 := by
      rw [pow_succ] at hi
      exact Nat.lt_of_mul_lt_mul_left hi
    rcases sign_mem s with h | h <;> interval_cases j <;> simp [h]
  refine ⟨⟨?_, ⟨v, hv, size_neg, size_five, inferInstance, inferInstance, meet, join⟩, ?_⟩,
    bound, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨s, i, hi, rfl⟩ := form u
    refine ⟨(s, i), ⟨hi, by rw [Units.val_mul, sign_val, Units.val_pow_eq_pow_val, hv]⟩, ?_⟩
    rintro ⟨t, j⟩ ⟨hj, eq⟩
    have same : f (s, ⟨i, hi⟩) = f (t, ⟨j, hj⟩) := by
      refine Units.ext (eq.trans ?_)
      change _ = ((sign _ t * v ^ j : (ZMod (2 ^ (n + 3)))ˣ) : ZMod (2 ^ (n + 3)))
      rw [Units.val_mul, sign_val, Units.val_pow_eq_pow_val, hv]
    have := injective same
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    rw [this.1, this.2]
  · -- The internal direct product.
    let g : zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ) × zpowers v →* (ZMod (2 ^ (n + 3)))ˣ :=
      (zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ)).subtype.coprod (zpowers v).subtype
    have bijective : Function.Bijective g := by
      constructor
      · refine (injective_iff_map_eq_one g).mpr ?_
        rintro ⟨x, y⟩ h
        have h : (x : (ZMod (2 ^ (n + 3)))ˣ) * y = 1 := h
        have hy : (y : (ZMod (2 ^ (n + 3)))ˣ) = 1 := by
          rw [← mem_bot, ← meet]
          refine ⟨?_, y.2⟩
          rw [eq_inv_of_mul_eq_one_right h]
          exact (zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ)).inv_mem x.2
        have hx : (x : (ZMod (2 ^ (n + 3)))ˣ) = 1 := by rwa [hy, mul_one] at h
        exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
      · intro u
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp (join ▸ mem_top u)
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    exact ⟨(MulEquiv.ofBijective g bijective).symm.trans (MulEquiv.prodCongr
      (mulEquivOfCyclicCardEq (by rw [size_neg]; simp))
      (mulEquivOfCyclicCardEq (by rw [size_five]; simp)))⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨u, rfl⟩ : IsUnit x := IsUnit.of_pow_eq_one hx two_ne_zero
      rcases roots u (Units.ext hx) with h | h | h | h
      · exact Or.inl (by rw [h, Units.val_one])
      · exact Or.inr (Or.inl (by rw [h]; simp))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, middle])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, neg_middle])))
    · have square : (2 ^ (n + 2) + 1 : ZMod (2 ^ (n + 3))) ^ 2 = 1 := by
        rw [← middle, ← Units.val_pow_eq_pow_val, middle_sq, Units.val_one]
      rintro (rfl | rfl | rfl | rfl)
      · simp
      · simp
      · exact square
      · rw [← neg_middle, Units.val_neg, _root_.neg_sq, middle, square]
  · -- The four classes are distinct.
    have distinct : [(1 : (ZMod (2 ^ (n + 3)))ˣ), -1, v ^ 2 ^ n, -(v ^ 2 ^ n)].Nodup := by
      have h1 : (1 : (ZMod (2 ^ (n + 3)))ˣ) ≠ -(v ^ 2 ^ n) := fun h =>
        middle_ne_neg (by rw [h, neg_neg])
      have h2 : (-1 : (ZMod (2 ^ (n + 3)))ˣ) ≠ -(v ^ 2 ^ n) := fun h =>
        middle_ne (neg_injective h).symm
      have h3 : v ^ 2 ^ n ≠ -(v ^ 2 ^ n) := fun h => by
        have := congrArg red h
        rw [← neg_one_mul, map_mul, red_middle, mul_one] at this
        exact red_neg this.symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨neg_ne.symm, middle_ne.symm, h1⟩, ⟨middle_ne_neg.symm, h2⟩, h3⟩
    have := distinct.map (Units.val_injective (α := ZMod (2 ^ (n + 3))))
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, neg_middle,
      middle, Units.val_neg, Units.val_one] at this
    exact this
  · -- Two different subgroups of order `2`.
    intro cyclic
    have order_middle : orderOf (v ^ 2 ^ n) = 2 := orderOf_eq_prime middle_sq middle_ne
    have same : zpowers (v ^ 2 ^ n) = zpowers (-1 : (ZMod (2 ^ (n + 3)))ˣ) :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [size_neg, Nat.card_zpowers, order_middle])
    rcases in_neg _ (same ▸ mem_zpowers _) with h | h
    · exact middle_ne h
    · exact middle_ne_neg h

end Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPowersOfTwo
