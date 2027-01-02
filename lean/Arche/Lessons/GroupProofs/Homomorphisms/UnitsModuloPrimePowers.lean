import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Primitive roots modulo powers of an odd prime

Two constructions of a generator of the units modulo `p ^ e`: a product of two elements of coprime
orders, and a primitive root modulo `p` that lifts to all powers of `p`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPrimePowers

open Subgroup

/-- The integer `g` is a primitive root modulo `n`: its class generates the group of units. -/
def IsPrimitive (g : ℤ) (n : ℕ) : Prop :=
  ∃ u : (ZMod n)ˣ, (u : ZMod n) = g ∧ ∀ x : (ZMod n)ˣ, x ∈ zpowers u

/-- The number of units modulo a power of `p`. -/
theorem card_units {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card (ZMod (p ^ (n + 1)))ˣ = (p - 1) * p ^ n := by
  have := Fact.mk hp
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp, mul_comm]

/-- An element whose order is the order of the group generates the group. -/
theorem generates {G : Type*} [Group G] [Finite G] {b : G} (h : orderOf b = Nat.card G) (x : G) :
    x ∈ zpowers b := by
  have : zpowers b = ⊤ := eq_top_of_card_eq _ ((Nat.card_zpowers b).trans h)
  exact this ▸ mem_top x

/-- A primitive root exists modulo a prime. -/
theorem exists_primitive {p : ℕ} (hp : p.Prime) : ∃ g : ℤ, IsPrimitive g p := by
  obtain ⟨u, hu⟩ := (ZMod.isCyclic_units_prime hp).exists_generator
  obtain ⟨g, hg⟩ := ZMod.intCast_surjective (u : ZMod p)
  exact ⟨g, u, hg.symm, hu⟩

theorem coprime_of_primitive {p : ℕ} {g : ℤ} (hg : IsPrimitive g p) : IsCoprime (p : ℤ) g := by
  obtain ⟨u, hu, -⟩ := hg
  exact (ZMod.isUnit_intCast_iff_isCoprime g p).mp (hu ▸ u.isUnit)

/-- The class of a primitive root modulo `p` is a unit modulo `p ^ (n + 1)`, and reduction modulo `p`
shows that `p - 1` divides its order. -/
theorem exists_lift {p : ℕ} (hp : p.Prime) {g : ℤ} (hg : IsPrimitive g p) (n : ℕ) :
    ∃ b : (ZMod (p ^ (n + 1)))ˣ, (b : ZMod (p ^ (n + 1))) = g ∧ p - 1 ∣ orderOf b := by
  have := Fact.mk hp
  have unit : IsUnit (g : ZMod (p ^ (n + 1))) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact (coprime_of_primitive hg).pow_left
  obtain ⟨b, hb⟩ := unit
  obtain ⟨u, hu, gen⟩ := hg
  have image : ZMod.unitsMap (dvd_pow_self p n.succ_ne_zero) b = u := by
    refine Units.ext ?_
    change ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) b = u
    rw [hb, map_intCast, hu]
  have order : orderOf u = p - 1 := by
    rw [← Nat.card_zpowers, (eq_top_iff' _).mpr gen, card_top, Nat.card_eq_fintype_card,
      ZMod.card_units]
  exact ⟨b, hb, order ▸ image ▸ orderOf_map_dvd _ b⟩

/-- `grp.homs.units-mod-odd-prime-power.proof-coprime-orders`: the order of `g` modulo `p ^ e` is a
multiple of `p - 1` and a divisor of `(p - 1) p ^ (e - 1)`; a power of `g` has order `p - 1`, `1 + p`
has order `p ^ (e - 1)`, and the product of the two has the product of the orders. -/
theorem primitive_root_from_coprime_orders (p e : ℕ) (hp : p.Prime) (odd : p ≠ 2) (he : 1 ≤ e) :
    (∀ g : ℤ, IsPrimitive g p → ∃ k ≤ e - 1,
      orderOf (g : ZMod (p ^ e)) = (p - 1) * p ^ k ∧
      orderOf ((g ^ p ^ k : ℤ) : ZMod (p ^ e)) = p - 1 ∧
      IsPrimitive (g ^ p ^ k * (1 + p)) (p ^ e)) ∧
    IsCyclic (ZMod (p ^ e))ˣ ∧ Nat.card (ZMod (p ^ e))ˣ = (p - 1) * p ^ (e - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have := Fact.mk hp
  rw [Nat.add_sub_cancel]
  have pred_pos : 0 < p - 1 := by have := hp.two_le; omega
  have main : ∀ g : ℤ, IsPrimitive g p → ∃ k ≤ n,
      orderOf (g : ZMod (p ^ (n + 1))) = (p - 1) * p ^ k ∧
      orderOf ((g ^ p ^ k : ℤ) : ZMod (p ^ (n + 1))) = p - 1 ∧
      IsPrimitive (g ^ p ^ k * (1 + p)) (p ^ (n + 1)) := by
    intro g hg
    obtain ⟨b, hb, m, hm⟩ := exists_lift hp hg n
    -- The order of `g` is `(p - 1) p ^ k`.
    have dvd : (p - 1) * m ∣ (p - 1) * p ^ n := by
      rw [← hm, ← card_units hp n]
      exact orderOf_dvd_natCard b
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left pred_pos dvd)
    -- The order of its power is `p - 1`.
    have orderh : orderOf (b ^ p ^ k) = p - 1 := by
      rw [orderOf_pow_of_dvd (pow_pos hp.pos k).ne' (hm ▸ Dvd.intro_left _ rfl), hm,
        Nat.mul_div_cancel _ (pow_pos hp.pos k)]
    -- The unit `1 + p`.
    have order1 : orderOf (1 + p : ZMod (p ^ (n + 1))) = p ^ n :=
      ZMod.orderOf_one_add_prime hp odd n
    obtain ⟨a, ha⟩ : IsUnit (1 + p : ZMod (p ^ (n + 1))) :=
      IsUnit.of_pow_eq_one (pow_orderOf_eq_one _) (order1 ▸ (pow_pos hp.pos n).ne')
    have ordera : orderOf a = p ^ n := by rw [← orderOf_units, ha, order1]
    have coprime : (p - 1).Coprime (p ^ n) :=
      Nat.Coprime.pow_right n ((Nat.coprime_self_sub_left hp.pos).mpr (Nat.coprime_one_left p))
    have full : orderOf (b ^ p ^ k * a) = Nat.card (ZMod (p ^ (n + 1)))ˣ := by
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [orderh, ordera]),
        orderh, ordera, card_units hp]
    refine ⟨k, hk, ?_, ?_, b ^ p ^ k * a, ?_, generates full⟩
    · rw [← hb, orderOf_units, hm]
    · rw [Int.cast_pow, ← hb, ← Units.val_pow_eq_pow_val, orderOf_units, orderh]
    · push_cast
      rw [ha, hb]
  refine ⟨main, ?_, card_units hp n⟩
  obtain ⟨g, hg⟩ := exists_primitive hp
  obtain ⟨k, -, -, -, w, -, gen⟩ := main g hg
  exact ⟨w, gen⟩

/-- The first two terms of the binomial expansion of `(g + q) ^ (m + 1)`, modulo `q ^ 2`. -/
theorem binomial_two_terms (g q : ℤ) (m : ℕ) :
    ∃ z : ℤ, (g + q) ^ (m + 1) = g ^ (m + 1) + (m + 1) * g ^ m * q + q ^ 2 * z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(m + 1) * g ^ m + z * (g + q), ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

/-- The first claim: if `c ^ (p - 1) = 1 + p u` with `p ∤ u`, that power has order `p ^ n` modulo
`p ^ (n + 1)`, which forces the order of `c` to be `(p - 1) p ^ n`. -/
theorem primitive_lifts {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) {c : ℤ} (hc : IsPrimitive c p)
    (condition : ¬ c ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2]) (n : ℕ) : IsPrimitive c (p ^ (n + 1)) := by
  have := Fact.mk hp
  have pred_pos : 0 < p - 1 := by have := hp.two_le; omega
  have fermat : c ^ (p - 1) ≡ 1 [ZMOD p] :=
    Int.ModEq.pow_card_sub_one_eq_one hp (coprime_of_primitive hc).symm
  obtain ⟨u, hu⟩ := fermat.symm.dvd
  have not_dvd : ¬ (p : ℤ) ∣ u := by
    rintro ⟨v, rfl⟩
    exact condition (Int.modEq_iff_dvd.mpr ⟨v, by rw [hu]; ring⟩).symm
  have eq : c ^ (p - 1) = 1 + p * u := by linarith
  obtain ⟨b, hb, m, hm⟩ := exists_lift hp hc n
  have power : orderOf (b ^ (p - 1)) = p ^ n := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, hb, ← Int.cast_pow, eq]
    push_cast
    exact ZMod.orderOf_one_add_mul_prime hp odd u not_dvd n
  have quotient : orderOf (b ^ (p - 1)) = m := by
    rw [orderOf_pow_of_dvd pred_pos.ne' (Dvd.intro _ hm.symm), hm, Nat.mul_div_cancel_left _ pred_pos]
  refine ⟨b, hb, generates ?_⟩
  rw [hm, ← quotient, power, card_units hp]

/-- The second claim: if `g ^ (p - 1) ≡ 1` modulo `p ^ 2`, then `(g + p) ^ (p - 1)` is
`1 - p g ^ (p - 2)`, which is not `1`. -/
theorem shifted_condition {p : ℕ} (hp : p.Prime) {g : ℤ} (hg : IsPrimitive g p)
    (fails : g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2]) :
    IsPrimitive (g + p) p ∧ ¬ (g + p) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · obtain ⟨u, hu, gen⟩ := hg
    exact ⟨u, by rw [hu]; push_cast; simp, gen⟩
  · intro holds
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    have pred : p - 1 = m + 1 := by omega
    rw [pred] at fails holds
    obtain ⟨z, hz⟩ := binomial_two_terms g p m
    obtain ⟨x, hx⟩ := fails.symm.dvd
    obtain ⟨y, hy⟩ := holds.symm.dvd
    have cast : (m : ℤ) + 1 = p - 1 := by rw [hm]; push_cast; ring
    rw [cast] at hz
    have cancelled : (p : ℤ) * g ^ m = p * (p * (g ^ m + x + z - y)) := by linear_combination hx - hy + hz
    have dvd : (p : ℤ) ∣ g ^ m := ⟨_, mul_left_cancel₀ prime.ne_zero cancelled⟩
    have := (coprime_of_primitive hg).isUnit_of_dvd' dvd_rfl (prime.dvd_of_dvd_pow dvd)
    exact prime.not_isUnit this

/-- `grp.homs.units-mod-odd-prime-power.proof-lift-a-generator`: one of `g` and `g + p` satisfies the
condition modulo `p ^ 2`, and it then generates the units modulo every power of `p`. -/
theorem primitive_root_lifts (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    (∀ g : ℤ, IsPrimitive g p → ¬ g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] →
      ∀ e : ℕ, 1 ≤ e → IsPrimitive g (p ^ e)) ∧
    (∀ g : ℤ, IsPrimitive g p →
      ¬ g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] ∨
      IsPrimitive (g + p) p ∧ ¬ (g + p) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2]) ∧
    ∀ e : ℕ, 1 ≤ e →
      IsCyclic (ZMod (p ^ e))ˣ ∧ Nat.card (ZMod (p ^ e))ˣ = (p - 1) * p ^ (e - 1) := by
  have first : ∀ g : ℤ, IsPrimitive g p → ¬ g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] →
      ∀ e : ℕ, 1 ≤ e → IsPrimitive g (p ^ e) := by
    intro g hg condition e he
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    exact primitive_lifts hp odd hg condition n
  have second : ∀ g : ℤ, IsPrimitive g p →
      ¬ g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] ∨
      IsPrimitive (g + p) p ∧ ¬ (g + p) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    intro g hg
    by_cases condition : g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2]
    · exact Or.inr (shifted_condition hp hg condition)
    · exact Or.inl condition
  refine ⟨first, second, fun e he => ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := exists_primitive hp
    obtain ⟨c, hc, condition⟩ : ∃ c : ℤ, IsPrimitive c p ∧ ¬ c ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
      rcases second g hg with h | h
      · exact ⟨g, hg, h⟩
      · exact ⟨g + p, h⟩
    obtain ⟨w, -, gen⟩ := first c hc condition e he
    exact ⟨w, gen⟩
  · obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    exact card_units hp n

end Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPrimePowers
