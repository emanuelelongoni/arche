import Mathlib

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Clock

/-- A Sylow 2-subgroup has order two, so Burnside transfer gives a normal half. -/
theorem half_of_a_group {G : Type*} [Group G] {m : ℕ} (size : Nat.card G = 2 * m)
    (odd : Odd m) : ∃ H : Subgroup G, H.Normal ∧ H.index = 2 ∧ Nat.card H = m := by
  have hm := odd.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let P : Sylow 2 G := Classical.arbitrary _
  have pc : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, size, Nat.factorization_mul (by decide) hm.ne',
      add_apply, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ m by
        obtain ⟨k, hk⟩ := odd; omega), Nat.Prime.factorization_self Nat.prime_two]
    simp
  have fac : (Nat.card G).minFac = 2 := by
    apply le_antisymm (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (by omega))
    exact (Nat.minFac_prime (by omega : Nat.card G ≠ 1)).two_le
  have cy := isCyclic_of_prime_card pc
  let H := (MonoidHom.transferSylow P (cy.normalizer_le_centralizer fac)).ker
  have index : H.index = 2 := (cy.isComplement' fac).symm.index_eq_card.trans pc
  have hh := H.index_mul_card
  rw [index, size] at hh
  exact ⟨H, inferInstance, index, by omega⟩

variable {m : ℕ}

structure Rule (m : ℕ) where
  t : ZMod m
  c : ZMod m
  tt : t * t = 1
  tc : t * c = c

@[ext]
structure Pair (r : Rule m) where
  k : ZMod m
  i : Bool

namespace Pair

variable {r : Rule m}

instance : Mul (Pair r) where
  mul x y := ⟨x.k + (if x.i then r.t * y.k else y.k) +
    (if x.i && y.i then r.c else 0), x.i ^^ y.i⟩

instance : One (Pair r) := ⟨⟨0, false⟩⟩
instance : Inv (Pair r) where
  inv x := ⟨if x.i then -(r.t * x.k) - r.c else -x.k, x.i⟩

theorem prod (x y : Pair r) : x * y = ⟨x.k + (if x.i then r.t * y.k else y.k) +
    (if x.i && y.i then r.c else 0), x.i ^^ y.i⟩ := rfl

instance : Group (Pair r) where
  mul_assoc := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, k⟩
    cases i <;> cases j <;> cases k <;>
      simp [prod, mul_add, ← mul_assoc, r.tt, r.tc] <;> abel
  one_mul := by
    intro x
    simp [show (1 : Pair r) = ⟨0, false⟩ from rfl, prod]
  mul_one := by
    intro x
    simp [show (1 : Pair r) = ⟨0, false⟩ from rfl, prod]
  inv_mul_cancel := by
    rintro ⟨x, i⟩
    cases i <;> simp [show (1 : Pair r) = ⟨0, false⟩ from rfl, prod, Inv.inv]; abel

variable (r)
def a : Pair r := ⟨1, false⟩
def b : Pair r := ⟨0, true⟩

theorem apow (n : ℕ) : a r ^ n = ⟨n, false⟩ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih => rw [pow_succ, ih]; simp [a, prod]

variable [NeZero m]

theorem card : Nat.card (Pair r) = 2 * m := by
  let e : Pair r ≃ ZMod m × Bool :=
    ⟨fun x => (x.k, x.i), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  simp [mul_comm]

omit [NeZero m] in
theorem a_order : orderOf (a r) = m := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, apow, ZMod.natCast_self]
    rfl
  · rw [← ZMod.natCast_eq_zero_iff]
    simpa only [apow, show (1 : Pair r) = ⟨0, false⟩ from rfl] using
      congrArg k (pow_orderOf_eq_one (a r))

theorem outside : b r ∉ Subgroup.zpowers (a r) := by
  have : Finite (Pair r) := Nat.finite_of_card_ne_zero (by rw [card]; exact mul_ne_zero (by decide) (NeZero.ne m))
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  rintro ⟨n, h⟩
  simp [apow, b] at h

theorem conjugate : b r * a r * (b r)⁻¹ = a r ^ r.t.val := by
  rw [mul_inv_eq_iff_eq_mul, apow]
  simp [a, b, prod]

theorem square : b r ^ 2 = a r ^ r.c.val := by
  simp [apow, pow_two, b, prod]

end Pair

theorem necessary {G : Type*} [Group G] [NeZero m] (a b : G) (t c : ZMod m)
    (ha : orderOf a = m) (conj : b * a * b⁻¹ = a ^ t.val)
    (sq : b ^ 2 = a ^ c.val) : t ^ 2 = 1 ∧ t * c = c := by
  have h (n : ℕ) : b * a ^ n * b⁻¹ = a ^ (t.val * n) := by
    rw [pow_mul, ← conj, conj_pow]
  have h₁ : a ^ (t.val * t.val) = a ^ 1 := by
    rw [← h, ← conj, pow_one]
    calc
      _ = b ^ 2 * a * (b ^ 2)⁻¹ := by rw [pow_two]; group
      _ = a := by rw [sq, (Commute.pow_self a c.val).eq]; group
  have h₂ : a ^ (t.val * c.val) = a ^ c.val := by
    rw [← h, ← sq]
    group
  rw [pow_eq_pow_iff_modEq, ha, ← ZMod.natCast_eq_natCast_iff] at h₁ h₂
  simpa [pow_two] using And.intro h₁ h₂

theorem two_numbers (m : ℕ) [NeZero m] (t c : ZMod m) :
    (∃ (G : Type) (_ : Group G) (a b : G), Nat.card G = 2 * m ∧ orderOf a = m ∧
      b ∉ Subgroup.zpowers a ∧ b * a * b⁻¹ = a ^ t.val ∧ b ^ 2 = a ^ c.val) ↔
      t ^ 2 = 1 ∧ t * c = c := by
  constructor
  · rintro ⟨G, g, a, b, _, ha, _, hc, hs⟩
    exact necessary a b t c ha hc hs
  · rintro ⟨ht, hc⟩
    let r : Rule m := ⟨t, c, by rwa [pow_two] at ht, hc⟩
    exact ⟨Pair r, inferInstance, Pair.a r, Pair.b r, Pair.card r, Pair.a_order r,
      Pair.outside r, Pair.conjugate r, Pair.square r⟩

end Arche.Lessons.Astra.ClaimsSmallGroups1.Clock
