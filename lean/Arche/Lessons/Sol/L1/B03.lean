import Mathlib

/-!
Certificates for witnesses of refuted claims in the foundations cluster (batch L1/B03).
-/

namespace Arche.Lessons.Sol.L1.B03

open Equiv

/-! ### No element of order equal to the group order -/

lemma s3_orders : ∀ x : Perm (Fin 3), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
  intro x
  have h : x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by revert x; decide
  rcases h with h | h | h
  · exact Or.inl (orderOf_eq_one_iff.mpr h)
  · exact Or.inr (Or.inl (orderOf_eq_prime h.1 h.2))
  · exact Or.inr (Or.inr (orderOf_eq_prime h.1 h.2))

lemma all_orders_of_card_le_three (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) :
    ∀ d, d ∣ Nat.card G → ∃ g : G, orderOf g = d := by
  intro d hd
  have key : ∀ p : ℕ, p.Prime → Nat.card G = p → ∃ g : G, orderOf g = d := by
    intro p hp hc
    rw [hc] at hd
    rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
    · exact ⟨1, orderOf_one⟩
    · have : Fact d.Prime := ⟨hp⟩
      exact exists_prime_orderOf_dvd_card' d (by rw [hc])
  rcases hG with h | h | h
  · rw [h] at hd
    exact ⟨1, by rw [orderOf_one, Nat.dvd_one.mp hd]⟩
  · exact key 2 Nat.prime_two h
  · exact key 3 Nat.prime_three h

/-- grp.foundations.false-element-of-group-order.witness -/
theorem element_of_group_order_witness :
    (Nat.card (Perm (Fin 3)) = 6 ∧
      (∀ x : Perm (Fin 3), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (Finset.univ.filter (fun x : Perm (Fin 3) => x = 1)).card = 1 ∧
      (Finset.univ.filter (fun x : Perm (Fin 3) => x ^ 2 = 1 ∧ x ≠ 1)).card = 3 ∧
      (Finset.univ.filter (fun x : Perm (Fin 3) => x ^ 3 = 1 ∧ x ≠ 1)).card = 2 ∧
      (¬ ∃ x : Perm (Fin 3), orderOf x = 6)) ∧
    (Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      (∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1) ∧
      (¬ ∃ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 4)) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ x : QuaternionGroup 2, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4) ∧
      (∃ x : QuaternionGroup 2, orderOf x = 1) ∧ (∃ x : QuaternionGroup 2, orderOf x = 2) ∧
      (∃ x : QuaternionGroup 2, orderOf x = 4)) ∧
    (∀ (G : Type) [Group G] [Finite G], (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) →
      (∃ g : G, orderOf g = Nat.card G) ∧ ∀ d, d ∣ Nat.card G → ∃ g : G, orderOf g = d) ∧
    (∀ (G : Type) [Group G] [Finite G] (g : G), orderOf g = Nat.card G →
      Subgroup.zpowers g = ⊤) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], ∃ g : G, orderOf g = Nat.card G) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], ∀ d, d ∣ Nat.card G → ∃ g : G, orderOf g = d) := by
  have hS : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hS6 : ¬ ∃ x : Perm (Fin 3), orderOf x = 6 := by
    rintro ⟨x, hx⟩
    rcases s3_orders x with h | h | h <;> omega
  have q : ∀ x : QuaternionGroup 2, x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 4 = 1 ∧ x ^ 2 ≠ 1) := by
    decide
  have q4 : ∀ x : QuaternionGroup 2, x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := by
    intro x h1 h2
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h1)
  refine ⟨⟨hS, s3_orders, by decide, by decide, by decide, hS6⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    refine ⟨by rw [Nat.card_eq_fintype_card]; decide, h2, ?_⟩
    rintro ⟨x, hx⟩
    have := orderOf_dvd_of_pow_eq_one (h2 x)
    rw [hx] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
  · refine ⟨by rw [Nat.card_eq_fintype_card]; decide, ?_, ⟨1, orderOf_one⟩, ?_, ?_⟩
    · intro x
      rcases q x with h | h | h
      · exact Or.inl (orderOf_eq_one_iff.mpr h)
      · exact Or.inr (Or.inl (orderOf_eq_prime h.1 h.2))
      · exact Or.inr (Or.inr (q4 x h.1 h.2))
    · exact ⟨QuaternionGroup.a 2, orderOf_eq_prime (by decide) (by decide)⟩
    · exact ⟨QuaternionGroup.a 1, q4 _ (by decide) (by decide)⟩
  · intro G _ _ h
    exact ⟨all_orders_of_card_le_three G h _ dvd_rfl, all_orders_of_card_le_three G h⟩
  · intro G _ _ g hg
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hg]
  · intro h
    obtain ⟨g, hg⟩ := h (Perm (Fin 3))
    exact hS6 ⟨g, hg.trans hS⟩
  · intro h
    exact hS6 (h (Perm (Fin 3)) 6 (by rw [hS]))

/-! ### No element of order equal to the exponent -/

lemma comm_of_card_le_five (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  intro a b
  have hpos : 0 < Nat.card G := Nat.card_pos
  have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h1 | h1 | h1 | h1
  · have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · exact prime 2 Nat.prime_two h1
  · exact prime 3 Nat.prime_three h1
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h1]; norm_num)
    exact this.is_comm.comm a b
  · exact prime 5 Nat.prime_five h1

/-- grp.foundations.false-element-of-order-exponent.witness -/
theorem element_of_order_exponent_witness :
    ((∀ x : Perm (Fin 3), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (∃ x : Perm (Fin 3), orderOf x = 1) ∧ (∃ x : Perm (Fin 3), orderOf x = 2) ∧
      (∃ x : Perm (Fin 3), orderOf x = 3) ∧
      Monoid.exponent (Perm (Fin 3)) = 6 ∧ (¬ ∃ x : Perm (Fin 3), orderOf x = 6) ∧
      (∀ x y : Perm (Fin 3), orderOf x = 2 → orderOf y = 3 → ¬ Commute x y)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], ∃ g : G, orderOf g = Monoid.exponent G) ∧
    (∀ (G : Type) [CommGroup G] [Finite G], ∃ g : G, orderOf g = Monoid.exponent G) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 →
      (∀ a b : G, a * b = b * a) ∧ ∃ g : G, orderOf g = Monoid.exponent G) := by
  have h2 : ∃ x : Perm (Fin 3), orderOf x = 2 :=
    ⟨swap 0 1, orderOf_eq_prime (by decide) (by decide)⟩
  have h3 : ∃ x : Perm (Fin 3), orderOf x = 3 :=
    ⟨swap 0 1 * swap 1 2, orderOf_eq_prime (by decide) (by decide)⟩
  have hexp : Monoid.exponent (Perm (Fin 3)) = 6 := by
    apply Nat.dvd_antisymm
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      decide
    · obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := h3
      have d2 := Monoid.order_dvd_exponent a
      have d3 := Monoid.order_dvd_exponent b
      rw [ha] at d2
      rw [hb] at d3
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) d2 d3
  have hno : ¬ ∃ x : Perm (Fin 3), orderOf x = 6 := by
    rintro ⟨x, hx⟩
    rcases s3_orders x with h | h | h <;> omega
  have hab : ∀ (G : Type) [CommGroup G] [Finite G], ∃ g : G, orderOf g = Monoid.exponent G := by
    intro G _ _
    exact Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite
  refine ⟨⟨s3_orders, ⟨1, orderOf_one⟩, h2, h3, hexp, hno, ?_⟩, ?_, hab, ?_⟩
  · intro x y hx hy hc
    apply hno
    refine ⟨x * y, ?_⟩
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; norm_num), hx, hy]
  · intro h
    obtain ⟨g, hg⟩ := h (Perm (Fin 3))
    exact hno ⟨g, hg.trans hexp⟩
  · intro G _ _ hG
    have hc := comm_of_card_le_five G hG
    refine ⟨hc, ?_⟩
    let : CommGroup G := { ‹Group G› with mul_comm := hc }
    exact hab G

/-! ### Element with only its inverse of the same order -/

/-- grp.foundations.false-element-with-only-its-inverse-is-central.witness -/
theorem element_with_only_its_inverse_witness :
    let c : Perm (Fin 3) := swap 0 1 * swap 1 2
    let a : Perm (Fin 3) := swap 0 1
    ((∀ x : Perm (Fin 3), orderOf x = 3 ↔ x = c ∨ x = c⁻¹) ∧ orderOf c = 3 ∧ c ≠ c⁻¹ ∧
      c * a = swap 0 2 ∧ a * c = swap 1 2 ∧ c * a ≠ a * c ∧ a * c * a⁻¹ = c⁻¹ ∧
      (∀ x : Perm (Fin 3), x * c * x⁻¹ = c ∨ x * c * x⁻¹ = c⁻¹) ∧
      (∀ x y : Perm (Fin 3), (y = c ∨ y = c⁻¹) → (x * y * x⁻¹ = c ∨ x * y * x⁻¹ = c⁻¹))) ∧
    (¬ ∀ (G : Type) [Group G] (c : G), (∀ x : G, orderOf x = orderOf c → x = c ∨ x = c⁻¹) →
      ∀ g : G, Commute c g) := by
  intro c a
  have h3 : ∀ x : Perm (Fin 3), orderOf x = 3 ↔ x = c ∨ x = c⁻¹ := by
    intro x
    have key : ∀ x : Perm (Fin 3), (x ^ 3 = 1 ∧ x ≠ 1) ↔ x = c ∨ x = c⁻¹ := by decide
    rw [← key x, orderOf_eq_prime_iff]
  have hc : orderOf c = 3 := (h3 c).mpr (Or.inl rfl)
  refine ⟨⟨h3, hc, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro h
  have := h (Perm (Fin 3)) c (fun x hx => (h3 x).mp (hx.trans hc)) a
  exact absurd this.eq (by decide)

/-! ### Number of elements of order d -/

/-- grp.foundations.false-elements-of-order-d-count-divides-order.witness -/
theorem elements_of_order_d_count_witness :
    (Nat.card (Multiplicative (ZMod 3)) = 3 ∧
      Nat.card {x : Multiplicative (ZMod 3) // orderOf x = 3} = 2 ∧ Nat.totient 3 = 2 ∧ ¬ (2 ∣ 3) ∧
      Nat.card {x : Multiplicative (ZMod 3) // x ^ 3 = 1} = 3 ∧
      Nat.card {x : Multiplicative (ZMod 3) // x ^ 3 = 1 ∧ x ≠ 1} = 2) ∧
    (∀ (G : Type) [Group G] [Finite G], (Nat.card G = 1 ∨ Nat.card G = 2) →
      ∀ x y : G, orderOf x = orderOf y → x = y) ∧
    (∀ n : ℕ, 0 < n → ¬ (0 ∣ n)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), (∃ g : G, orderOf g = d) →
      Nat.card {x : G // orderOf x = d} ∣ Nat.card G) := by
  have hc : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have e : ∀ x : Multiplicative (ZMod 3), orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 :=
    fun x => orderOf_eq_prime_iff
  have h2 : Nat.card {x : Multiplicative (ZMod 3) // x ^ 3 = 1 ∧ x ≠ 1} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h1 : Nat.card {x : Multiplicative (ZMod 3) // orderOf x = 3} = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), h2]
  refine ⟨⟨hc, h1, by decide, by decide, ?_, h2⟩, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro G _ _ hG x y hxy
    rcases hG with h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact Subsingleton.elim _ _
    · obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.mp h
      have two : ∀ z : G, z ≠ 1 → ∀ w : G, w ≠ 1 → z = w := by
        intro z hz w hw
        have mem : ∀ t : G, t = a ∨ t = b := by
          intro t
          have : t ∈ ({a, b} : Set G) := by rw [huniv]; trivial
          simpa using this
        rcases mem 1 with h1 | h1 <;> rcases mem z with h2 | h2 <;> rcases mem w with h3 | h3 <;>
          simp_all
      by_cases hx : x = 1
      · subst hx
        rw [orderOf_one] at hxy
        exact (orderOf_eq_one_iff.mp hxy.symm).symm
      · by_cases hy : y = 1
        · subst hy
          rw [orderOf_one] at hxy
          exact orderOf_eq_one_iff.mp hxy
        · exact two x hx y hy
  · intro n hn h
    exact (Nat.pos_iff_ne_zero.mp hn) (zero_dvd_iff.mp h)
  · intro h
    have hg : ∃ g : Multiplicative (ZMod 3), orderOf g = 3 :=
      ⟨Multiplicative.ofAdd 1, (e _).mpr (by decide)⟩
    have := h (Multiplicative (ZMod 3)) 3 hg
    rw [h1, hc] at this
    exact absurd this (by decide)

/-! ### Equal size subgroups of a cyclic group -/

/-- grp.foundations.false-equal-size-subgroups-of-cyclic-equal.witness -/
theorem equal_size_subgroups_witness :
    IsAddCyclic ℤ ∧
    AddSubgroup.zmultiples (2 : ℤ) ≠ AddSubgroup.zmultiples (3 : ℤ) ∧
    (2 : ℤ) ∉ AddSubgroup.zmultiples (3 : ℤ) ∧
    (∃ e : ℤ ≃ AddSubgroup.zmultiples (2 : ℤ), ∀ k : ℤ, (e k : ℤ) = 2 * k) ∧
    (∃ e : ℤ ≃ AddSubgroup.zmultiples (3 : ℤ), ∀ k : ℤ, (e k : ℤ) = 3 * k) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → Nonempty (ℤ ≃ H)) ∧
    (¬ ∀ H K : AddSubgroup ℤ, Nonempty (H ≃ K) → H = K) := by
  have E : ∀ m : ℤ, m ≠ 0 → ∃ e : ℤ ≃ AddSubgroup.zmultiples m, ∀ k : ℤ, (e k : ℤ) = m * k := by
    intro m hm
    refine ⟨Equiv.ofBijective (fun k => ⟨m * k, ?_⟩) ⟨?_, ?_⟩, fun k => rfl⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [mul_comm]⟩
    · intro a b h
      exact mul_left_cancel₀ hm (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      exact ⟨k, Subtype.ext (by simpa [mul_comm] using hk)⟩
  have h23 : (2 : ℤ) ∉ AddSubgroup.zmultiples (3 : ℤ) := by
    rw [Int.mem_zmultiples_iff]; decide
  have hne : AddSubgroup.zmultiples (2 : ℤ) ≠ AddSubgroup.zmultiples (3 : ℤ) := by
    intro h
    exact h23 (h ▸ AddSubgroup.mem_zmultiples (2 : ℤ))
  obtain ⟨e2, he2⟩ := E 2 (by norm_num)
  obtain ⟨e3, he3⟩ := E 3 (by norm_num)
  refine ⟨inferInstance, hne, h23, ⟨e2, he2⟩, ⟨e3, he3⟩, ?_, ?_⟩
  · intro H hH
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
      (AddSubgroup.isAddCyclic H)
    subst hg
    have hg0 : g ≠ 0 := by
      intro h; apply hH; simp [h]
    exact ⟨(E g hg0).choose⟩
  · intro h
    exact hne (h _ _ ⟨e2.symm.trans e3⟩)

/-! ### Elements of infinite order -/

/-- grp.foundations.false-every-element-has-finite-order.witness -/
theorem every_element_has_finite_order_witness :
    (∀ m : ℕ, 1 ≤ m → m • (1 : ℤ) = (m : ℤ) ∧ m • (1 : ℤ) ≠ 0) ∧
    ¬ IsOfFinAddOrder (1 : ℤ) ∧
    (∃ B : GL (Fin 2) ℝ, (B : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] ∧ ¬ IsOfFinOrder B) ∧
    (¬ ∀ (G : Type) [Group G] (g : G), IsOfFinOrder g) := by
  have h1 : ∀ m : ℕ, 1 ≤ m → m • (1 : ℤ) = (m : ℤ) ∧ m • (1 : ℤ) ≠ 0 := by
    intro m hm
    have : m • (1 : ℤ) = (m : ℤ) := by simp
    refine ⟨this, ?_⟩
    rw [this]; omega
  have h2 : ¬ IsOfFinAddOrder (1 : ℤ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h⟩
    exact (h1 n hn).2 h
  refine ⟨h1, h2, ?_, ?_⟩
  · have hdet : Matrix.det !![(1:ℝ), 1; 0, 1] ≠ 0 := by
      simp [Matrix.det_fin_two]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl, ?_⟩
    have hpow : ∀ n : ℕ, (!![(1:ℝ), 1; 0, 1]) ^ n = !![1, (n : ℝ); 0, 1] := by
      intro n
      induction n with
      | zero => simp [Matrix.one_fin_two]
      | succ n ih =>
        rw [pow_succ, ih]
        simp [add_comm]
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    have h' := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    have hv : ((Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := rfl
    simp only [Units.val_pow_eq_pow_val, hv, hpow, Units.val_one] at h'
    simp at h'
    omega
  · intro h
    have := h (Multiplicative ℤ) (Multiplicative.ofAdd 1)
    exact h2 (isOfFinOrder_ofAdd_iff.mp this)

/-! ### The dyadic rationals -/

/-- The generator `1 / 2 ^ k`. -/
def half (k : ℕ) : ℚ := (1 / 2) ^ k

lemma half_eq (k l : ℕ) (h : k ≤ l) : half k = (2 ^ (l - k) : ℕ) • half l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, nsmul_eq_mul]
  unfold half
  push_cast
  rw [pow_add, mul_left_comm, ← mul_pow]
  norm_num

lemma half_injective : Function.Injective half := by
  intro a b h
  exact pow_right_injective₀ (by norm_num : (0:ℚ) < 1/2) (by norm_num) h

/-- The dyadic rationals as the subgroup generated by the `1 / 2 ^ k`. -/
def D : AddSubgroup ℚ := AddSubgroup.closure (Set.range half)

lemma mem_D_iff (q : ℚ) : q ∈ D ↔ ∃ (m : ℤ) (k : ℕ), q = m / 2 ^ k := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨1, k, by simp [half]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, k, rfl⟩ := hx
      obtain ⟨n, l, rfl⟩ := hy
      refine ⟨m * 2 ^ l + n * 2 ^ k, k + l, ?_⟩
      rw [pow_add]
      push_cast
      field_simp
    | neg x _ hx =>
      obtain ⟨m, k, rfl⟩ := hx
      exact ⟨-m, k, by push_cast; ring⟩
  · rintro ⟨m, k, rfl⟩
    have : (m : ℚ) / 2 ^ k = m • half k := by
      simp [half, zsmul_eq_mul, div_eq_mul_inv]
    rw [this]
    have hk : half k ∈ D := AddSubgroup.subset_closure (Set.mem_range_self k)
    exact zsmul_mem hk m

lemma no_finite_generates (F : Set ℚ) (hF : F.Finite) (hsub : F ⊆ Set.range half) :
    AddSubgroup.closure F ≠ D := by
  intro h
  have hfin : (half ⁻¹' F).Finite := hF.preimage half_injective.injOn
  obtain ⟨K, hK⟩ := hfin.bddAbove
  have hle : AddSubgroup.closure F ≤ AddSubgroup.zmultiples (half K) := by
    rw [AddSubgroup.closure_le]
    intro x hx
    obtain ⟨k, rfl⟩ := hsub hx
    have hk : k ≤ K := hK hx
    rw [half_eq k K hk]
    exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hmem : half (K + 1) ∈ AddSubgroup.closure F := by
    rw [h]; exact AddSubgroup.subset_closure ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hle hmem)
  have h2 : (m : ℚ) * 2 = 1 := by
    have hK0 : half K ≠ 0 := by unfold half; positivity
    have : half (K + 1) = half K * (1 / 2) := pow_succ _ _
    rw [this, zsmul_eq_mul, mul_comm (half K)] at hm
    have := mul_right_cancel₀ hK0 hm
    rw [this]; norm_num
  have : m * 2 = 1 := by exact_mod_cast h2
  omega

lemma generates_of_unbounded (Z : Set ℚ) (hZ : Z ⊆ Set.range half)
    (h : ∀ k, ∃ l, k ≤ l ∧ half l ∈ Z) : AddSubgroup.closure Z = D := by
  apply le_antisymm
  · exact AddSubgroup.closure_mono hZ
  · rw [D, AddSubgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨l, hkl, hl⟩ := h k
    rw [half_eq k l hkl]
    exact nsmul_mem (AddSubgroup.subset_closure hl) _

/-- grp.foundations.false-every-generating-set-contains-an-irredundant-one.witness -/
theorem every_generating_set_irredundant_witness :
    (∀ q : ℚ, q ∈ D ↔ ∃ (m : ℤ) (k : ℕ), q = m / 2 ^ k) ∧
    D = AddSubgroup.closure (Set.range half) ∧
    (∀ F : Set ℚ, F.Finite → F ⊆ Set.range half → AddSubgroup.closure F ≠ D) ∧
    (∀ Y : Set ℚ, Y ⊆ Set.range half → AddSubgroup.closure Y = D →
      Y.Infinite ∧ ∀ y ∈ Y, AddSubgroup.closure (Y \ {y}) = D) ∧
    (∀ n : ℕ, AddSubgroup.closure (half '' {k | n ≤ k}) = D) ∧
    AddSubgroup.closure (∅ : Set ℚ) ≠ D ∧
    (∀ F : Set ℚ, F.Finite → AddSubgroup.closure F ≠ D) ∧
    (¬ ∀ (G : Type) [AddGroup G] (X : Set G), AddSubgroup.closure X = ⊤ →
      ∃ Y ⊆ X, AddSubgroup.closure Y = ⊤ ∧ ∀ y ∈ Y, AddSubgroup.closure (Y \ {y}) ≠ ⊤) ∧
    (¬ ∀ (G : Type) [AddGroup G] (X : Set G), AddSubgroup.closure X = ⊤ →
      ∃ F ⊆ X, F.Finite ∧ AddSubgroup.closure F = ⊤) := by
  have tr : ∀ Y : Set D, AddSubgroup.closure Y = ⊤ ↔
      AddSubgroup.closure (Subtype.val '' Y : Set ℚ) = D := by
    intro Y
    have hm : (AddSubgroup.closure Y).map D.subtype =
        AddSubgroup.closure (Subtype.val '' Y : Set ℚ) := D.subtype.map_closure Y
    have ht : (⊤ : AddSubgroup D).map D.subtype = D := by
      rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
    constructor
    · intro h
      rw [← hm, h, ht]
    · intro h
      apply AddSubgroup.map_injective D.subtype_injective
      rw [hm, h, ht]
  let X : Set D := Subtype.val ⁻¹' Set.range half
  have himX : (Subtype.val '' X : Set ℚ) = Set.range half := by
    apply Set.image_preimage_eq_of_subset
    rw [Subtype.range_coe_subtype]
    exact AddSubgroup.subset_closure
  have hX : AddSubgroup.closure X = ⊤ := (tr X).mpr (by rw [himX]; rfl)
  have sub : ∀ Y : Set D, Y ⊆ X → (Subtype.val '' Y : Set ℚ) ⊆ Set.range half :=
    fun Y h => (Set.image_mono h).trans himX.subset
  have hinfinite : ∀ Y : Set ℚ, Y ⊆ Set.range half → AddSubgroup.closure Y = D →
      Y.Infinite ∧ ∀ y ∈ Y, AddSubgroup.closure (Y \ {y}) = D := ?irr
  case irr =>
    intro Y hY hgen
    have hinf : Y.Infinite := fun hf => no_finite_generates Y hf hY hgen
    refine ⟨hinf, ?_⟩
    rintro y hy
    obtain ⟨k, rfl⟩ := hY hy
    apply generates_of_unbounded _ (Set.sdiff_subset.trans hY)
    intro n
    by_contra hcon
    push Not at hcon
    apply hinf
    apply Set.Finite.subset (((Set.finite_Iio n).image half).union (Set.finite_singleton (half k)))
    intro z hz
    by_cases hzk : z = half k
    · exact Or.inr hzk
    · left
      obtain ⟨l, rfl⟩ := hY hz
      refine ⟨l, ?_, rfl⟩
      by_contra hl
      exact hcon l (not_lt.mp hl) ⟨hz, hzk⟩

  have nofg : ∀ F : Set ℚ, F.Finite → AddSubgroup.closure F ≠ D := by
    intro F hF h
    have each : ∀ q ∈ D, ∃ k, q ∈ AddSubgroup.closure {half k} := by
      intro q hq
      obtain ⟨m, k, rfl⟩ := (mem_D_iff q).1 hq
      refine ⟨k, AddSubgroup.mem_closure_singleton.2 ⟨m, ?_⟩⟩
      unfold half
      rw [zsmul_eq_mul, div_pow, one_pow, mul_one_div]
    have mono : ∀ k l, k ≤ l →
        AddSubgroup.closure {half k} ≤ AddSubgroup.closure {half l} := by
      intro k l hkl
      rw [AddSubgroup.closure_le, Set.singleton_subset_iff, half_eq k l hkl]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure rfl) _
    have inD : ∀ x ∈ F, x ∈ D := fun x hx => h ▸ AddSubgroup.subset_closure hx
    choose g hg using fun x (hx : x ∈ F) => each x (inD x hx)
    have : Finite F := hF.to_subtype
    obtain ⟨K, hK⟩ := (Set.finite_range fun x : F => g x.1 x.2).bddAbove
    have hle : AddSubgroup.closure F ≤ AddSubgroup.closure {half K} := by
      rw [AddSubgroup.closure_le]
      intro x hx
      exact mono _ _ (hK ⟨⟨x, hx⟩, rfl⟩) (hg x hx)
    have hsub : ({half K} : Set ℚ) ⊆ Set.range half :=
      Set.singleton_subset_iff.2 (Set.mem_range_self K)
    exact no_finite_generates {half K} (Set.finite_singleton _) hsub
      (le_antisymm (AddSubgroup.closure_mono hsub) (h ▸ hle))
  refine ⟨mem_D_iff, rfl, no_finite_generates, hinfinite, ?_, ?_, nofg, ?_, ?_⟩
  · intro n
    apply generates_of_unbounded _ (Set.image_subset_range _ _)
    intro k
    exact ⟨max k n, le_max_left _ _, ⟨max k n, le_max_right k n, rfl⟩⟩
  · exact no_finite_generates ∅ Set.finite_empty (Set.empty_subset _)
  · intro h
    obtain ⟨Y, hYX, hY, hirr⟩ := h D X hX
    have h1 := (hinfinite _ (sub Y hYX) ((tr Y).mp hY))
    obtain ⟨_, y, hy, rfl⟩ := h1.1.nonempty
    refine hirr y hy ((tr _).mpr ?_)
    rw [Set.image_sdiff Subtype.val_injective, Set.image_singleton]
    exact h1.2 _ (Set.mem_image_of_mem _ hy)
  · intro h
    obtain ⟨F, hFX, hF, hgen⟩ := h D X hX
    exact no_finite_generates _ (hF.image _) (sub F hFX) ((tr F).mp hgen)

/-! ### Groups without a maximal subgroup -/

lemma rat_no_coatom (M : AddSubgroup ℚ) (hM : IsCoatom M) : False := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra! h
    exact hM.1 ((AddSubgroup.eq_top_iff' M).mpr h)
  have hsup : M ⊔ AddSubgroup.zmultiples x = ⊤ := by
    apply hM.2
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    apply hx
    rw [h]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)
  have dec : ∀ y : ℚ, ∃ a ∈ M, ∃ n : ℤ, y = a + n • x := by
    intro y
    have : y ∈ M ⊔ AddSubgroup.zmultiples x := by rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp this
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    exact ⟨a, ha, n, hab.symm⟩
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ M := by
    obtain ⟨a, ha, n, h⟩ := dec (x / 2)
    refine ⟨1 - 2 * n, by omega, ?_⟩
    have : (1 - 2 * n) • x = (2 : ℤ) • a := by
      simp only [zsmul_eq_mul] at h ⊢
      push_cast
      linear_combination 2 * h
    rw [this]
    exact zsmul_mem ha _
  have all : ∀ y : ℚ, y ∈ M := by
    intro y
    obtain ⟨a, ha, n, h⟩ := dec (y / d)
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    have : y = d • a + n • (d • x) := by
      simp only [zsmul_eq_mul] at h ⊢
      field_simp at h
      linear_combination h
    rw [this]
    exact add_mem (zsmul_mem ha _) (zsmul_mem hd _)
  exact hx (all x)

/-- The multiples of `1 / n!`. -/
def H (n : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n.factorial : ℚ))

/-- The complex roots of unity of `2`-power order. -/
def P : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ (2 ^ k) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_pow, show 2 ^ (k + l) = 2 ^ k * 2 ^ l from pow_add _ _ _, pow_mul a, hk, one_pow,
      one_mul, mul_comm (2 ^ k), pow_mul b, hl, one_pow]
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

/-- The `2 ^ k`-th roots of unity inside `P`. -/
def mu (k : ℕ) : Subgroup P where
  carrier := {z | z ^ (2 ^ k) = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro a b ha hb
    change (a * b) ^ (2 ^ k) = 1
    have ha' : a ^ (2 ^ k) = 1 := ha
    have hb' : b ^ (2 ^ k) = 1 := hb
    have hab : Commute a b := by
      apply Subtype.ext
      exact mul_comm (a : ℂˣ) b
    rw [hab.mul_pow, ha', hb', mul_one]
  inv_mem' := by
    intro a ha
    change a⁻¹ ^ (2 ^ k) = 1
    have ha' : a ^ (2 ^ k) = 1 := ha
    rw [inv_pow, ha', inv_one]

lemma mu_mono : Monotone mu := by
  intro k l h z hz
  have hz' : z ^ (2 ^ k) = 1 := hz
  change z ^ (2 ^ l) = 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul, hz', one_pow]

noncomputable def zeta (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ))) (Complex.exp_ne_zero _)

lemma zeta_prim (k : ℕ) : IsPrimitiveRoot (zeta k) (2 ^ k) := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  exact Complex.isPrimitiveRoot_exp _ (by positivity)

lemma zeta_mem (k : ℕ) : zeta k ∈ P := ⟨k, (zeta_prim k).pow_eq_one⟩

lemma mu_strict (k : ℕ) : mu k < mu (k + 1) := by
  refine lt_of_le_of_ne (mu_mono (Nat.le_succ k)) ?_
  intro h
  have h1 : (⟨zeta (k+1), zeta_mem _⟩ : P) ∈ mu (k+1) :=
    Subtype.ext (by simpa using (zeta_prim (k+1)).pow_eq_one)
  rw [← h] at h1
  have h2 : zeta (k+1) ^ (2 ^ k) = 1 := by
    have := congrArg Subtype.val (show (⟨zeta (k+1), zeta_mem _⟩ : P) ^ (2^k) = 1 from h1)
    simpa using this
  have := Nat.le_of_dvd (by positivity) ((zeta_prim (k+1)).dvd_of_pow_eq_one _ h2)
  have : 2 ^ k < 2 ^ (k+1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  omega

lemma mu_ne_top (k : ℕ) : mu k ≠ ⊤ := fun h =>
  absurd (lt_of_lt_of_le (mu_strict k) le_top) (by rw [h]; exact lt_irrefl _)

/-- An element of `mu (k+1)` outside `mu k` generates everything in `mu (k+1)`. -/
lemma mu_le_of_mem (H : Subgroup P) (k : ℕ) (z : P) (hz : z ∈ H) (h1 : z ∈ mu (k+1))
    (h0 : z ∉ mu k) : mu (k+1) ≤ H := by
  have hord : orderOf (z : ℂˣ) = 2 ^ (k+1) := by
    have : orderOf z = 2 ^ (k+1) :=
      orderOf_eq_prime_pow (p := 2) (n := k) h0 h1
    rwa [Subgroup.orderOf_coe]
  have hprim : IsPrimitiveRoot (z : ℂˣ) (2 ^ (k+1)) := hord ▸ IsPrimitiveRoot.orderOf _
  intro w hw
  have hw' : (w : ℂˣ) ^ (2 ^ (k+1)) = 1 := by
    have := congrArg Subtype.val (show w ^ (2^(k+1)) = 1 from hw)
    simpa using this
  have : NeZero (2^(k+1)) := ⟨by positivity⟩
  have hmem : (w : ℂˣ) ∈ Subgroup.zpowers (z : ℂˣ) := by
    rw [hprim.zpowers_eq]
    exact (mem_rootsOfUnity _ _).mpr hw'
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have : z ^ n = w := Subtype.ext (by simpa using hn)
  exact this ▸ zpow_mem hz n

lemma exists_level (z : P) (k : ℕ) (h0 : z ∉ mu k) : ∃ j, k ≤ j ∧ z ∈ mu (j+1) ∧ z ∉ mu j := by
  classical
  have hex : ∃ n, z ∈ mu n := by
    obtain ⟨n, hn⟩ := z.2
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have hk : k < Nat.find hex := by
    by_contra h
    exact h0 (mu_mono (not_lt.mp h) (Nat.find_spec hex))
  refine ⟨Nat.find hex - 1, by omega, ?_, Nat.find_min hex (by omega)⟩
  have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  rw [this]
  exact Nat.find_spec hex

lemma proper_eq_mu (H : Subgroup P) (hH : H ≠ ⊤) : ∃ k, H = mu k := by
  classical
  have hex : ∃ k, ¬ mu k ≤ H := by
    by_contra! h
    apply hH
    rw [eq_top_iff]
    intro z _
    obtain ⟨n, hn⟩ := z.2
    exact h n (show z ∈ mu n from Subtype.ext (by simpa using hn))
  have h0 : mu 0 ≤ H := by
    intro z hz
    have : z = 1 := by
      have : z ^ (2 ^ 0) = 1 := hz
      simpa using this
    rw [this]; exact one_mem _
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · exact absurd h0 (h ▸ Nat.find_spec hex)
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hle : mu k ≤ H := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    exact not_not.mp this
  refine ⟨k, le_antisymm ?_ hle⟩
  intro z hz
  by_contra hzk
  obtain ⟨j, hkj, h1, h2⟩ := exists_level z k hzk
  have hj := mu_le_of_mem H j z hz h1 h2
  have : mu (k+1) ≤ H := le_trans (mu_mono (by omega)) hj
  exact Nat.find_spec hex (hk ▸ this)

lemma finite_mu (k : ℕ) : (mu k : Set P).Finite := by
  have hfin : (((↑) : ℂˣ → ℂ) ⁻¹' (Polynomial.nthRootsFinset (2^k) (1 : ℂ) : Set ℂ)).Finite :=
    (Finset.finite_toSet _).preimage Units.val_injective.injOn
  apply Set.Finite.subset (hfin.preimage (f := (Subtype.val : P → ℂˣ)) Subtype.val_injective.injOn)
  intro z hz
  have h := congrArg (fun w : P => ((w : ℂˣ) : ℂ)) (show z ^ (2^k) = 1 from hz)
  simp only [Set.mem_preimage, Finset.mem_coe]
  rw [Polynomial.mem_nthRootsFinset (by positivity)]
  simpa using h

/-- grp.foundations.false-every-group-has-maximal-subgroup.witness -/
theorem every_group_has_maximal_subgroup_witness :
    (Nontrivial ℚ ∧ ¬ ∃ M : AddSubgroup ℚ, IsCoatom M) ∧
    (Nontrivial P ∧ (¬ ∃ M : Subgroup P, IsCoatom M) ∧
      (∀ M : Subgroup P, M ≠ ⊤ → ∃ k, M = mu k) ∧ (∀ k, mu k < mu (k+1)) ∧
      (∀ k, mu k ≠ ⊤) ∧ (∀ k, (mu k : Set P).Finite)) ∧
    ((∀ n, H n ≠ ⊤) ∧ (∀ n, 1 ≤ n → H n ≤ H (n+1)) ∧
      (∀ q : ℚ, ∃ n, 1 ≤ n ∧ q ∈ H n) ∧
      (∀ (a : ℤ) (b : ℕ), 1 ≤ b → (a : ℚ) / b = (a * (b.factorial / b : ℕ)) / b.factorial)) ∧
    (¬ ∀ (G : Type) [Group G] [Nontrivial G], ∃ M : Subgroup G, IsCoatom M) := by
  have hP : Nontrivial P := by
    refine ⟨⟨zeta 1, zeta_mem 1⟩, 1, ?_⟩
    intro h
    have h' : zeta 1 = 1 := congrArg Subtype.val h
    have := (zeta_prim 1).pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero (by norm_num)
    exact this (by rw [h', one_pow])
  have hnoP : ¬ ∃ M : Subgroup P, IsCoatom M := by
    rintro ⟨M, hM⟩
    obtain ⟨k, rfl⟩ := proper_eq_mu M hM.1
    exact mu_ne_top (k+1) (hM.2 _ (mu_strict k))
  have frac : ∀ (a : ℤ) (b : ℕ), 1 ≤ b →
      (a : ℚ) / b = (a * (b.factorial / b : ℕ)) / b.factorial := by
    intro a b hb
    have hd : b ∣ b.factorial := Nat.dvd_factorial hb le_rfl
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have hf : (b.factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_div hd hb0]
    field_simp
  refine ⟨⟨inferInstance, fun ⟨M, hM⟩ => rat_no_coatom M hM⟩,
    ⟨hP, hnoP, proper_eq_mu, mu_strict, mu_ne_top, finite_mu⟩, ⟨?_, ?_, ?_, frac⟩, ?_⟩
  · intro n h
    have hmem : (1 : ℚ) / (2 * n.factorial) ∈ H n := by rw [h]; trivial
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    have h2 : (m : ℚ) * 2 = 1 := by
      rw [zsmul_eq_mul] at hm
      field_simp at hm
      linear_combination hm
    have : m * 2 = 1 := by exact_mod_cast h2
    omega
  · intro n _
    rw [H, AddSubgroup.zmultiples_le]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(n+1 : ℕ), ?_⟩
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [zsmul_eq_mul, Nat.factorial_succ]
    push_cast
    field_simp
  · intro q
    refine ⟨q.den, q.den_pos, AddSubgroup.mem_zmultiples_iff.mpr
      ⟨q.num * (q.den.factorial / q.den : ℕ), ?_⟩⟩
    have := frac q.num q.den q.den_pos
    rw [Rat.num_div_den] at this
    rw [zsmul_eq_mul, mul_one_div]
    push_cast
    exact this.symm
  · intro h
    have : Nontrivial (Multiplicative ℚ) := inferInstance
    obtain ⟨M, hM⟩ := h (Multiplicative ℚ)
    have : IsCoatom (AddSubgroup.toSubgroup.symm M) :=
      (OrderIso.isCoatom_iff (AddSubgroup.toSubgroup (A := ℚ)).symm M).mpr hM
    exact rat_no_coatom _ this

/-! ### Involutions -/

/-- grp.foundations.false-every-involution-is-central.witness -/
theorem every_involution_is_central_witness :
    let a : Perm (Fin 3) := swap 0 1
    let b : Perm (Fin 3) := swap 1 2
    (orderOf a = 2 ∧ orderOf b = 2 ∧ a * b ≠ b * a ∧
      ((a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0) ∧
      ((b * a) 0 = 2 ∧ (b * a) 1 = 0 ∧ (b * a) 2 = 1) ∧
      a * b * (b * a) = 1 ∧ orderOf (a * b) = 3 ∧ a * b * a⁻¹ = swap 0 2 ∧
      orderOf (a * b * a⁻¹) = 2 ∧ a * b * a⁻¹ ≠ a ∧ a * b * a⁻¹ ≠ b) ∧
    (¬ ∀ (G : Type) [Group G] (t : G), orderOf t = 2 → ∀ x : G, Commute t x) := by
  intro a b
  have o2 : ∀ x : Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 :=
    fun x h1 h2 => orderOf_eq_prime h1 h2
  have ha : orderOf a = 2 := o2 a (by decide) (by decide)
  refine ⟨⟨ha, o2 b (by decide) (by decide), by decide, by decide, by decide, by decide,
    orderOf_eq_prime (by decide) (by decide), by decide,
    o2 _ (by decide) (by decide), by decide, by decide⟩, ?_⟩
  intro h
  exact absurd (h (Perm (Fin 3)) a ha b).eq (by decide)

/-! ### Monoids that are not groups -/

open scoped Pointwise in
/-- grp.foundations.false-every-monoid-is-a-group.witness -/
theorem every_monoid_is_a_group_witness :
    ((∀ a b c : ℤ, a * b * c = a * (b * c)) ∧ (∀ a : ℤ, 1 * a = a ∧ a * 1 = a) ∧
      (¬ ∃ b : ℤ, 2 * b = 1)) ∧
    ((∀ a b c : ℕ, a + b + c = a + (b + c)) ∧ (∀ a : ℕ, 0 + a = a ∧ a + 0 = a) ∧
      (∀ b : ℕ, 1 + b ≥ 1) ∧ (¬ ∃ b : ℕ, 1 + b = 0)) ∧
    (∀ (G : Type) [Group G], (∀ A B C : Set G, A * B * C = A * (B * C)) ∧
      (∀ A : Set G, 1 * A = A ∧ A * 1 = A) ∧ ¬ ∃ B : Set G, (∅ : Set G) * B = 1) ∧
    (¬ ∀ (M : Type) [Monoid M] (a : M), IsUnit a) := by
  have h2 : ¬ ∃ b : ℤ, 2 * b = 1 := by
    rintro ⟨b, hb⟩; omega
  refine ⟨⟨fun a b c => mul_assoc a b c, fun a => ⟨one_mul a, mul_one a⟩, h2⟩,
    ⟨fun a b c => add_assoc a b c, fun a => ⟨zero_add a, add_zero a⟩, fun b => by omega,
      by rintro ⟨b, hb⟩; omega⟩, ?_, ?_⟩
  · intro G _
    refine ⟨fun A B C => mul_assoc A B C, fun A => ⟨one_mul A, mul_one A⟩, ?_⟩
    rintro ⟨B, hB⟩
    rw [Set.empty_mul] at hB
    have : (1 : G) ∈ (1 : Set G) := Set.one_mem_one
    rw [← hB] at this
    exact this
  · intro h
    obtain ⟨u, hu⟩ := h ℤ 2
    refine h2 ⟨(u⁻¹ : ℤˣ), ?_⟩
    rw [← hu]
    exact u.mul_inv

end Arche.Lessons.Sol.L1.B03
