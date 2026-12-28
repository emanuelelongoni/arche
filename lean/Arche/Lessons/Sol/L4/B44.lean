import Mathlib

/-!
Witnesses of false claims about direct and semidirect products.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Arche.Lessons.Sol.L4.B44

open Subgroup Equiv

/-! ### Shared lemmas -/

/-- In a group with at most three elements a subgroup is trivial or everything. -/
lemma small_subgroup {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 3) (H : Subgroup G) :
    H = ⊥ ∨ H = ⊤ := by
  have hd := H.card_subgroup_dvd_card
  have h1 : 0 < Nat.card H := Nat.card_pos
  have h2 : 0 < Nat.card G := Nat.card_pos
  have h3 : Nat.card H = 1 ∨ Nat.card H = Nat.card G := by
    obtain ⟨k, hk⟩ := hd
    generalize Nat.card H = a at hk h1 ⊢
    generalize Nat.card G = n at hk h h2 ⊢
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have ha : a ≤ 3 := le_trans (Nat.le_of_dvd h2 ⟨k, hk⟩) h
    have hk3 : k ≤ 3 := le_trans (Nat.le_of_dvd h2 ⟨a, by rw [hk, mul_comm]⟩) h
    interval_cases a <;> interval_cases k <;> omega
  rcases h3 with h3 | h3
  · exact Or.inl (H.eq_bot_of_card_eq h3)
  · exact Or.inr (H.eq_top_of_card_eq h3)

/-- Recognition of an internal direct product. -/
lemma recognise {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (hi : H ⊓ K = ⊥) (hs : H ⊔ K = ⊤) : Nonempty (G ≃* H × K) := by
  have hd : Disjoint H K := disjoint_iff.mpr hi
  have comm : ∀ (h : H) (k : K), Commute (H.subtype h) (K.subtype k) := fun h k =>
    Subgroup.commute_of_normal_of_disjoint H K inferInstance inferInstance hd _ _ h.2 k.2
  let f := MonoidHom.noncommCoprod H.subtype K.subtype comm
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, k⟩ hf
    have hf' : (h : G) * (k : G) = 1 := hf
    have hk : (h : G) ∈ K := by
      rw [eq_inv_of_mul_eq_one_left hf']; exact inv_mem k.2
    have h1 : (h : G) = 1 := by
      have : (h : G) ∈ H ⊓ K := ⟨h.2, hk⟩
      rwa [hi, mem_bot] at this
    have k1 : (k : G) = 1 := by simpa [h1] using hf'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext k1)
  have surj : Function.Surjective f := by
    intro g
    have hg : g ∈ H ⊔ K := hs ▸ mem_top g
    obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup_of_normal_left.mp hg
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  exact ⟨(MulEquiv.ofBijective f ⟨inj, surj⟩).symm⟩

/-! ### Only one factor normal -/

abbrev S3 := Perm (Fin 3)
abbrev A3 : Subgroup S3 := alternatingGroup (Fin 3)
def t12 : S3 := swap 0 1
def c3 : S3 := swap 0 1 * swap 1 2
abbrev K2 : Subgroup S3 := zpowers t12

lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_A3 : Nat.card A3 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_K2 : Nat.card K2 = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma mem_K2 (x : S3) (hx : x ∈ K2) : x = 1 ∨ x = t12 := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
  have h2 : t12 ^ (2 : ℤ) = 1 := by decide
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

lemma A3_K2_inf : A3 ⊓ K2 = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨ha, hk⟩
  rcases mem_K2 x hk with rfl | rfl
  · exact one_mem _
  · exact absurd ha (show ¬ (t12 ∈ A3) by rw [Perm.mem_alternatingGroup]; decide)

lemma A3_K2_sup : A3 ⊔ K2 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  by_cases hg : g ∈ A3
  · exact Subgroup.mem_sup_left hg
  · have h2 : g * t12 ∈ A3 := by
      rw [Perm.mem_alternatingGroup] at hg ⊢
      have ht : Perm.sign t12 = -1 := by decide
      rcases Int.units_eq_one_or (Perm.sign g) with h | h
      · exact absurd h hg
      · rw [map_mul, h, ht]; rfl
    have : g = (g * t12) * t12 := by
      rw [mul_assoc, show t12 * t12 = 1 by decide, mul_one]
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left h2) (Subgroup.mem_sup_right (mem_zpowers _))

/-- grp.products.false-one-normal-suffices.witness -/
theorem oneNormal :
    (A3.Normal ∧ A3 ⊔ K2 = ⊤ ∧ A3 ⊓ K2 = ⊥ ∧ ¬ K2.Normal ∧
      (¬ ∀ a b : S3, a * b = b * a) ∧
      (∀ a b : A3 × K2, a * b = b * a) ∧
      Nonempty (A3 ≃* Multiplicative (ZMod 3)) ∧ Nonempty (K2 ≃* Multiplicative (ZMod 2)) ∧
      (∀ a b : Multiplicative (ZMod 3) × Multiplicative (ZMod 2), a * b = b * a) ∧
      IsEmpty (S3 ≃* A3 × K2)) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal → H ⊔ K = ⊤ → H ⊓ K = ⊥ →
      Nonempty (G ≃* H × K)) ∧
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H.Normal → H ⊔ K = ⊤ → H ⊓ K = ⊥ →
      IsEmpty (G ≃* H × K) → 6 ≤ Nat.card G) ∧
    (Function.Bijective (fun p : A3 × K2 => (p.1 : S3) * (p.2 : S3)) ∧
      (¬ ∀ p q : A3 × K2, ((p * q).1 : S3) * ((p * q).2 : S3) =
        ((p.1 : S3) * p.2) * ((q.1 : S3) * q.2)) ∧
      (∀ h ∈ A3, ∀ k ∈ K2, h * k * h⁻¹ * k⁻¹ ∈ A3) ∧
      Subgroup.IsComplement' A3 K2) := by
  have hN : A3.Normal := inferInstance
  have p3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : IsCyclic A3 := isCyclic_of_prime_card card_A3
  have hK : IsCyclic K2 := inferInstance
  have eA : Nonempty (A3 ≃* Multiplicative (ZMod 3)) :=
    ⟨mulEquivOfCyclicCardEq (by rw [card_A3]; simp)⟩
  have eK : Nonempty (K2 ≃* Multiplicative (ZMod 2)) :=
    ⟨mulEquivOfCyclicCardEq (by rw [card_K2]; simp)⟩
  have hnc : ¬ ∀ a b : S3, a * b = b * a := fun h => absurd (h t12 c3) (by decide)
  have hcomm : ∀ a b : A3 × K2, a * b = b * a := by
    intro a b
    letI := hA.commGroup
    letI := hK.commGroup
    exact mul_comm a b
  have hiso : IsEmpty (S3 ≃* A3 × K2) := by
    constructor
    intro e
    apply hnc
    intro a b
    apply e.injective
    rw [map_mul, map_mul]
    exact hcomm _ _
  have hKn : ¬ K2.Normal := by
    intro h
    have := h.conj_mem t12 (mem_zpowers _) c3
    rcases mem_K2 _ this with h1 | h1
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have hcompl : Subgroup.IsComplement' A3 K2 := by
    apply isComplement'_of_card_mul_and_disjoint
    · rw [card_A3, card_K2, card_S3]
    · exact disjoint_iff.mpr A3_K2_inf
  refine ⟨⟨hN, A3_K2_sup, A3_K2_inf, hKn, hnc, hcomm, eA, eK, fun a b => mul_comm a b, hiso⟩,
    ?_, ?_, hcompl, ?_, ?_, hcompl⟩
  · intro h
    obtain ⟨e⟩ := h S3 A3 K2 hN A3_K2_sup A3_K2_inf
    exact hiso.false e
  · intro G _ _ H K hH hs hi he
    by_contra hlt
    have hab : ∀ a b : G, a * b = b * a := by
      have h0 : 0 < Nat.card G := Nat.card_pos
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      have cyc : IsCyclic G → ∀ a b : G, a * b = b * a := fun c a b => by
        letI := c.commGroup; exact mul_comm a b
      have prime : ∀ p, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
        intro p hp hc
        haveI : Fact p.Prime := ⟨hp⟩
        exact cyc (isCyclic_of_prime_card hc)
      rcases this with h | h | h | h | h
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
        intro a b; exact Subsingleton.elim _ _
      · exact prime 2 Nat.prime_two h
      · exact prime 3 Nat.prime_three h
      · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h).is_comm.comm
      · exact prime 5 Nat.prime_five h
    have : K.Normal := ⟨fun n hn g => by
      rw [hab g n, mul_inv_cancel_right]; exact hn⟩
    obtain ⟨e⟩ := recognise H K hi hs
    exact he.false e
  · intro h
    have key : ∀ p q : A3 × K2, ((p * q).1 : S3) * ((p * q).2 : S3) =
        ((p.1 : S3) * p.2) * ((q.1 : S3) * q.2) := h
    have hc : c3 ∈ A3 := by rw [Perm.mem_alternatingGroup]; decide
    have := key (1, ⟨t12, mem_zpowers _⟩) (⟨c3, hc⟩, 1)
    simp at this
    exact absurd this (by decide)
  · intro h hh k _
    have := hN.conj_mem h⁻¹ (inv_mem hh) k
    have h2 := mul_mem hh this
    simpa [mul_assoc] using h2

/-! ### Orders in a product -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-- grp.products.false-order-is-product-of-orders.witness -/
theorem orderProduct :
    (orderOf ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C 2 × C 2) = 2 ∧
      orderOf (Multiplicative.ofAdd 1 : C 2) * orderOf (Multiplicative.ofAdd 1 : C 2) = 4) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (g : G) (h : H),
      orderOf (g, h) = orderOf g * orderOf h) ∧
    (∀ (G H : Type*) [Group G] [Group H] (g : G) (h : H),
      (∀ k, orderOf g ∣ k → orderOf h ∣ k → (g, h) ^ k = 1) ∧
      orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) ∧
      (orderOf g ≠ 0 → orderOf h ≠ 0 →
        (orderOf (g, h) = orderOf g * orderOf h ↔ Nat.gcd (orderOf g) (orderOf h) = 1))) := by
  have h1 : orderOf (Multiplicative.ofAdd 1 : C 2) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h2 : orderOf ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C 2 × C 2) = 2 := by
    rw [Prod.orderOf_mk, h1, Nat.lcm_self]
  refine ⟨⟨h2, by rw [h1]⟩, ?_, ?_⟩
  · intro h
    have := h (C 2) (C 2) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    rw [h2, h1] at this
    omega
  · intro G H _ _ g h
    refine ⟨?_, Prod.orderOf_mk, ?_⟩
    · intro k hg hh
      rw [Prod.pow_mk, orderOf_dvd_iff_pow_eq_one.mp hg, orderOf_dvd_iff_pow_eq_one.mp hh]
      rfl
    · intro hg hh
      rw [Prod.orderOf_mk]
      constructor
      · intro e
        have hm := Nat.gcd_mul_lcm (orderOf g) (orderOf h)
        rw [e] at hm
        have hp : 0 < orderOf g * orderOf h := Nat.mul_pos (Nat.pos_of_ne_zero hg)
          (Nat.pos_of_ne_zero hh)
        exact Nat.eq_of_mul_eq_mul_right hp (by rw [hm, one_mul])
      · intro e
        exact Nat.Coprime.lcm_eq_mul e

/-! ### Orders multiply without coprimality -/

lemma card_zp (n : ℕ) [NeZero n] (a : ZMod n) :
    Nat.card (zpowers (Multiplicative.ofAdd a)) = addOrderOf a := by
  rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]

/-- grp.products.false-orders-multiply-without-coprime.witness -/
theorem ordersMultiply :
    (let H : Subgroup (C 4) := zpowers (Multiplicative.ofAdd 2);
      H.Normal ∧ Nat.card H = 2 ∧ Nat.card H * Nat.card H = Nat.card (C 4) ∧
      H ⊔ H = H ∧ H ≠ ⊤ ∧ H ⊓ H ≠ ⊥) ∧
    (let H : Subgroup (C 8) := zpowers (Multiplicative.ofAdd 2);
     let K : Subgroup (C 8) := zpowers (Multiplicative.ofAdd 4);
      H.Normal ∧ K.Normal ∧ H ≠ K ∧ Nat.card H = 4 ∧ Nat.card K = 2 ∧
      Nat.card H * Nat.card K = Nat.card (C 8) ∧ K ≤ H ∧ H ⊔ K = H ∧ H ≠ ⊤) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H.Normal → K.Normal →
      Nat.card H * Nat.card K = Nat.card G → H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H.Normal → K.Normal →
      Nat.card G ≤ 3 → Nat.card H * Nat.card K = Nat.card G → H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H.Normal → K.Normal →
      Nat.card H * Nat.card K = Nat.card G → H ⊓ K ≠ ⊥ →
      Nat.card (H ⊔ K : Subgroup G) < Nat.card G) := by
  have h24 : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  have c4 : Nat.card (C 4) = 4 := by simp
  have c8 : Nat.card (C 8) = 8 := by simp
  have cH4 : Nat.card (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 := by
    rw [card_zp, h24]
  have ne4 : zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≠ ⊤ := by
    intro h
    rw [h, card_top, c4] at cH4
    omega
  have cH8 : Nat.card (zpowers (Multiplicative.ofAdd (2 : ZMod 8))) = 4 := by
    rw [card_zp]
    have := addOrderOf_eq_prime_pow (p := 2) (n := 1) (x := (2 : ZMod 8)) (by decide) (by decide)
    simpa using this
  have cK8 : Nat.card (zpowers (Multiplicative.ofAdd (4 : ZMod 8))) = 2 := by
    rw [card_zp]; exact addOrderOf_eq_prime (by decide) (by decide)
  have le8 : zpowers (Multiplicative.ofAdd (4 : ZMod 8)) ≤
      zpowers (Multiplicative.ofAdd (2 : ZMod 8)) := by
    rw [zpowers_le]
    have : Multiplicative.ofAdd (4 : ZMod 8) = (Multiplicative.ofAdd (2 : ZMod 8)) ^ 2 := by decide
    rw [this]
    exact npow_mem_zpowers _ _
  have ne8 : zpowers (Multiplicative.ofAdd (2 : ZMod 8)) ≠ ⊤ := by
    intro h
    rw [h, card_top, c8] at cH8
    omega
  have inf4 : zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ⊓
      zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≠ ⊥ := by
    rw [inf_idem]
    intro h
    rw [h, card_bot] at cH4
    omega
  refine ⟨⟨inferInstance, cH4, by rw [cH4, c4], sup_idem _, ne4, inf4⟩,
    ⟨inferInstance, inferInstance, ?_, cH8, cK8, by rw [cH8, cK8, c8], le8, sup_of_le_left le8, ne8⟩,
    ?_, ?_, ?_⟩
  · intro h
    rw [h, cK8] at cH8
    omega
  · intro h
    exact inf4 (h (C 4) _ _ inferInstance inferInstance (by rw [cH4, c4])).1
  · intro G _ _ H K hH hK h3 hc
    have hG : 0 < Nat.card G := Nat.card_pos
    rcases small_subgroup h3 H with rfl | rfl
    · rw [card_bot, one_mul] at hc
      have : K = ⊤ := K.eq_top_of_card_eq hc
      subst this
      simp
    · rw [card_top] at hc
      have : Nat.card K = 1 := Nat.eq_of_mul_eq_mul_left hG (by rw [hc, mul_one])
      have : K = ⊥ := K.eq_bot_of_card_eq this
      subst this
      simp
  · intro G _ _ H K hH hK hc hne
    have e1 : Nat.card (H ⊔ K : Subgroup G) * K.relIndex H = Nat.card K * K.relIndex H *
        K.relIndex H ∧ True := by
      refine ⟨?_, trivial⟩
      have := relIndex_mul_relIndex ⊥ K (H ⊔ K) bot_le le_sup_right
      rw [relIndex_bot_left, relIndex_bot_left, relIndex_sup_right] at this
      rw [this]
    have e2 : Nat.card (H ⊔ K : Subgroup G) = Nat.card K * K.relIndex H := by
      have := relIndex_mul_relIndex ⊥ K (H ⊔ K) bot_le le_sup_right
      rw [relIndex_bot_left, relIndex_bot_left, relIndex_sup_right] at this
      exact this.symm
    have e3 : Nat.card (H ⊓ K : Subgroup G) * K.relIndex H = Nat.card H := by
      have := relIndex_mul_relIndex ⊥ (H ⊓ K) H bot_le inf_le_left
      rwa [relIndex_bot_left, relIndex_bot_left, inf_relIndex_left] at this
    have h1 : 1 < Nat.card (H ⊓ K : Subgroup G) := (H ⊓ K).one_lt_card_iff_ne_bot.mpr hne
    have hr : 0 < K.relIndex H := by
      rcases Nat.eq_zero_or_pos (K.relIndex H) with h0 | h0
      · rw [h0, mul_zero] at e3
        have : 0 < Nat.card H := Nat.card_pos
        omega
      · exact h0
    have hK0 : 0 < Nat.card K := Nat.card_pos
    have : K.relIndex H < Nat.card H := by
      rw [← e3]
      exact lt_mul_left hr h1
    rw [e2, ← hc, mul_comm (Nat.card H)]
    exact Nat.mul_lt_mul_of_pos_left this hK0

/-! ### Pairwise trivial intersections -/

abbrev V := C 2 × C 2
def va : V := (Multiplicative.ofAdd 1, 1)
def vb : V := (1, Multiplicative.ofAdd 1)

lemma card_order2 {G : Type*} [Group G] (g : G) (h1 : g ^ 2 = 1) (h2 : g ≠ 1) :
    Nat.card (zpowers g) = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime h1 h2

lemma mem_order2 {G : Type*} [Group G] {g x : G} (h1 : g ^ 2 = 1) (hx : x ∈ zpowers g) :
    x = 1 ∨ x = g := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
  have h2 : g ^ (2 : ℤ) = 1 := by exact_mod_cast h1
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

lemma inf_order2 {G : Type*} [Group G] {g k : G} (hg : g ^ 2 = 1) (hk : k ^ 2 = 1)
    (h : g ≠ k) : zpowers g ⊓ zpowers k = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  rw [mem_bot]
  rcases mem_order2 hg h1 with e | e
  · exact e
  · rcases mem_order2 hk h2 with f | f
    · exact f
    · exact absurd (e.symm.trans f) h

/-- grp.products.false-pairwise-trivial-suffices.witness -/
theorem pairwiseTrivial :
    (let H₁ : Subgroup V := zpowers va;
     let H₂ : Subgroup V := zpowers vb;
     let H₃ : Subgroup V := zpowers (va * vb);
      H₁.Normal ∧ H₂.Normal ∧ H₃.Normal ∧ H₁ ⊔ H₂ ⊔ H₃ = ⊤ ∧
      H₁ ⊓ H₂ = ⊥ ∧ H₁ ⊓ H₃ = ⊥ ∧ H₂ ⊓ H₃ = ⊥ ∧
      Nat.card (H₁ × H₂ × H₃) = 8 ∧ Nat.card V = 4 ∧ IsEmpty (V ≃* H₁ × H₂ × H₃) ∧
      H₃ ≤ H₁ ⊔ H₂ ∧ (H₁ ⊔ H₂) ⊓ H₃ ≠ ⊥ ∧
      va ∈ H₁ ∧ va ≠ 1 ∧ vb ∈ H₂ ∧ vb ≠ 1 ∧ va * vb ∈ H₃ ∧ va * vb ≠ 1 ∧
      va * vb * (va * vb) = 1) ∧
    (¬ ∀ (G : Type) [Group G] (H₁ H₂ H₃ : Subgroup G), H₁.Normal → H₂.Normal → H₃.Normal →
      H₁ ⊔ H₂ ⊔ H₃ = ⊤ → H₁ ⊓ H₂ = ⊥ → H₁ ⊓ H₃ = ⊥ → H₂ ⊓ H₃ = ⊥ →
      Nonempty (G ≃* H₁ × H₂ × H₃)) ∧
    (∀ (G ι : Type*) [Group G] (H : ι → Subgroup G), iSupIndep H →
      Pairwise (fun i j => H i ⊓ H j = ⊥)) := by
  have sa : va ^ 2 = 1 := by decide
  have sb : vb ^ 2 = 1 := by decide
  have sc : (va * vb) ^ 2 = 1 := by decide
  have na : va ≠ 1 := by decide
  have nb : vb ≠ 1 := by decide
  have nc : va * vb ≠ 1 := by decide
  have c1 := card_order2 va sa na
  have c2 := card_order2 vb sb nb
  have c3' := card_order2 (va * vb) sc nc
  have gen : zpowers va ⊔ zpowers vb = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have all : ∀ y : V, y = 1 ∨ y = va ∨ y = vb ∨ y = va * vb := by decide
    have := all x
    have ma : va ∈ zpowers va ⊔ zpowers vb := Subgroup.mem_sup_left (mem_zpowers _)
    have mb : vb ∈ zpowers va ⊔ zpowers vb := Subgroup.mem_sup_right (mem_zpowers _)
    rcases this with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ma
    · exact mb
    · exact mul_mem ma mb
  have le3 : zpowers (va * vb) ≤ zpowers va ⊔ zpowers vb := gen ▸ le_top
  have cprod : Nat.card (zpowers va × zpowers vb × zpowers (va * vb)) = 8 := by
    rw [Nat.card_prod, Nat.card_prod, c1, c2, c3']
  have cV : Nat.card V = 4 := by simp
  have noiso : IsEmpty (V ≃* zpowers va × zpowers vb × zpowers (va * vb)) := by
    constructor
    intro e
    have := Nat.card_congr e.toEquiv
    omega
  have i12 := inf_order2 sa sb (by decide)
  have i13 := inf_order2 sa sc (by decide)
  have i23 := inf_order2 sb sc (by decide)
  have gen3 : zpowers va ⊔ zpowers vb ⊔ zpowers (va * vb) = ⊤ := by rw [gen, top_sup_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, gen3, i12, i13, i23, cprod, cV, noiso, le3,
      ?_, mem_zpowers _, na, mem_zpowers _, nb, mem_zpowers _, nc, by decide⟩
    rw [inf_of_le_right le3]
    intro h
    rw [h, card_bot] at c3'
    omega
  · intro h
    obtain ⟨e⟩ := h V _ _ _ inferInstance inferInstance inferInstance gen3 i12 i13 i23
    exact noiso.false e
  · intro G ι _ H hH i j hij
    exact disjoint_iff.mp (hH.pairwiseDisjoint hij)

/-! ### Jointly coprime orders -/

/-- grp.products.false-pairwise-versus-jointly-coprime.witness -/
theorem jointlyCoprime :
    (Nat.gcd (Nat.gcd 2 2) 3 = 1 ∧ Nonempty (C 2 × C 2 × C 3 ≃* C 2 × C 6) ∧
      ¬ IsCyclic (C 2 × C 2 × C 3) ∧ (∀ x : C 2 × C 2 × C 3, orderOf x ∣ 6) ∧
      Nat.lcm (Nat.lcm 2 2) 3 = 6 ∧ Nat.card (C 2 × C 2 × C 3) = 12 ∧ ¬ IsCyclic (C 2 × C 2) ∧
      ∃ f : C 2 × C 2 →* C 2 × C 2 × C 3, Function.Injective f) ∧
    (¬ ∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = 1 → IsCyclic (C a × C b × C c)) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.lcm (Nat.lcm a b) c = a * b * c →
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c) ∧
    (∀ a b c : ℕ, Nat.gcd (Nat.gcd a b) c = 1 ↔ ∀ p, p.Prime → ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c)) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ¬ Nat.Coprime a b →
      Nat.lcm (Nat.lcm a b) c < a * b * c) := by
  have e6 : C 6 ≃* C 2 × C 3 :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder (show Nat.Coprime 2 3 by norm_num)).toAddEquiv).trans
      (MulEquiv.prodMultiplicative _ _)
  have six : ∀ x : C 2 × C 2 × C 3, x ^ 6 = 1 := by decide
  have ord : ∀ x : C 2 × C 2 × C 3, orderOf x ∣ 6 := fun x => orderOf_dvd_of_pow_eq_one (six x)
  have cd : Nat.card (C 2 × C 2 × C 3) = 12 := by simp
  have nc : ¬ IsCyclic (C 2 × C 2 × C 3) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have := ord g
    rw [hg, cd] at this
    exact absurd this (by decide)
  have nc2 : ¬ IsCyclic (C 2 × C 2) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have two : ∀ x : C 2 × C 2, x ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (two g)
    have c : Nat.card (C 2 × C 2) = 4 := by simp
    rw [hg, c] at this
    exact absurd this (by decide)
  have inj : ∃ f : C 2 × C 2 →* C 2 × C 2 × C 3, Function.Injective f :=
    ⟨MonoidHom.prodMap (MonoidHom.id _) (MonoidHom.inl (C 2) (C 3)), fun x y h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun z => z.2.1) h
      exact Prod.ext h1 h2⟩
  have le_l : ∀ x y : ℕ, 0 < x → 0 < y → Nat.lcm x y ≤ x * y := fun x y hx hy =>
    Nat.le_of_dvd (Nat.mul_pos hx hy) (Nat.lcm_dvd_mul x y)
  have pair : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.lcm (Nat.lcm a b) c = a * b * c →
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c := by
    intro a b c ha hb hc h
    have gl : ∀ x y : ℕ, 0 < x → 0 < y → x * y ≤ Nat.lcm x y → Nat.Coprime x y := by
      intro x y hx hy hle
      have m := Nat.gcd_mul_lcm x y
      have l0 : 0 < Nat.lcm x y := Nat.lcm_pos hx hy
      have : Nat.gcd x y ≤ 1 := by
        by_contra hg
        have : 2 * Nat.lcm x y ≤ Nat.gcd x y * Nat.lcm x y :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have g0 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx
      show Nat.gcd x y = 1
      omega
    have key : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Nat.lcm (Nat.lcm x y) z = x * y * z →
        Nat.Coprime x y := by
      intro x y z hx hy hz e
      apply gl x y hx hy
      have h1 : Nat.lcm (Nat.lcm x y) z ≤ Nat.lcm x y * z :=
        le_l _ _ (Nat.lcm_pos hx hy) hz
      rw [e] at h1
      exact Nat.le_of_mul_le_mul_right h1 hz
    refine ⟨key a b c ha hb hc h, key a c b ha hc hb ?_, key b c a hb hc ha ?_⟩
    · rw [Nat.lcm_assoc, Nat.lcm_comm c b, ← Nat.lcm_assoc, h]; ring
    · rw [Nat.lcm_comm, ← Nat.lcm_assoc, h]; ring
  refine ⟨⟨by decide, ⟨MulEquiv.prodCongr (MulEquiv.refl _) e6.symm⟩, nc, ord, by decide, cd, nc2,
    inj⟩, fun h => nc (h 2 2 3 (by decide)), pair, ?_, fun a b c ha hb hc h => ?_⟩
  · intro a b c
    constructor
    · rintro h p hp ⟨ha, hb, hc⟩
      have := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
      rw [h] at this
      exact hp.not_dvd_one this
    · intro h
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      have h1 := hd.trans (Nat.gcd_dvd_left _ _)
      exact h p hp ⟨h1.trans (Nat.gcd_dvd_left _ _), h1.trans (Nat.gcd_dvd_right _ _),
        hd.trans (Nat.gcd_dvd_right _ _)⟩
  · have l : Nat.lcm (Nat.lcm a b) c ≤ a * b * c :=
      le_trans (le_l _ _ (Nat.lcm_pos ha hb) hc) (Nat.mul_le_mul_right _ (le_l a b ha hb))
    exact lt_of_le_of_ne l (fun e => h (pair a b c ha hb hc e).1)

/-! ### Products of cyclic groups -/

lemma cyclic_le3 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 3) : IsCyclic G := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases this with h | h | h
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    infer_instance
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card h
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card h

/-- grp.products.false-product-of-cyclic-is-cyclic.witness -/
theorem productCyclic :
    (IsCyclic (C 2) ∧ Nat.card (C 2 × C 2) = 4 ∧ (∀ x : C 2 × C 2, orderOf x ≤ 2) ∧
      ¬ IsCyclic (C 2 × C 2)) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H], IsCyclic G → IsCyclic H → IsCyclic (G × H)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nontrivial G → Nontrivial H →
      4 ≤ Nat.card (G × H) ∧ (Nat.card (G × H) = 4 →
        Nat.card G = 2 ∧ Nat.card H = 2 ∧ Nonempty (G × H ≃* C 2 × C 2))) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → IsCyclic G) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], IsCyclic G → IsCyclic H →
      ¬ IsCyclic (G × H) → 4 ≤ Nat.card (G × H)) ∧
    ((∀ k : ℕ, ∃ i j : C 2, ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C 2 × C 2) ^ k
        = (i, j) ∧ i = j) ∧
      ((Multiplicative.ofAdd 1, 1) : C 2 × C 2) ∉
        zpowers ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C 2 × C 2)) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] (c : G) (d : H),
      orderOf (c, d) = Nat.lcm (orderOf c) (orderOf d) ∧
      (¬ Nat.Coprime (orderOf c) (orderOf d) → orderOf (c, d) < Nat.card G * Nat.card H)) := by
  have two : ∀ x : C 2 × C 2, x ^ 2 = 1 := by decide
  have cd : Nat.card (C 2 × C 2) = 4 := by simp
  have le2 : ∀ x : C 2 × C 2, orderOf x ≤ 2 := fun x =>
    Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (two x))
  have nc : ¬ IsCyclic (C 2 × C 2) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have := le2 g
    omega
  have c2 : IsCyclic (C 2) := inferInstance
  refine ⟨⟨c2, cd, le2, nc⟩, fun h => nc (h (C 2) (C 2) c2 c2), ?_,
    fun G _ _ h => cyclic_le3 h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro G H _ _ _ _ hG hH
    have g2 : 1 < Nat.card G := Finite.one_lt_card
    have h2 : 1 < Nat.card H := Finite.one_lt_card
    rw [Nat.card_prod]
    refine ⟨Nat.mul_le_mul g2 h2, fun h4 => ?_⟩
    have a : Nat.card G = 2 := by
      have := Nat.mul_le_mul_left (Nat.card G) (show 2 ≤ Nat.card H from h2)
      omega
    have b : Nat.card H = 2 := by rw [a] at h4; omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have cg : IsCyclic G := isCyclic_of_prime_card a
    have ch : IsCyclic H := isCyclic_of_prime_card b
    have e1 : G ≃* C 2 := mulEquivOfCyclicCardEq (by rw [a]; simp)
    have e2 : H ≃* C 2 := mulEquivOfCyclicCardEq (by rw [b]; simp)
    exact ⟨a, b, ⟨MulEquiv.prodCongr e1 e2⟩⟩
  · intro G H _ _ _ _ _ _ h
    by_contra hlt
    exact h (cyclic_le3 (by omega))
  · intro k
    exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨n, hn⟩
    have h1 := congrArg Prod.fst hn
    have h2 := congrArg Prod.snd hn
    simp only [Prod.pow_fst, Prod.pow_snd] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  · intro G H _ _ _ _ c d
    refine ⟨Prod.orderOf_mk, fun h => ?_⟩
    rw [Prod.orderOf_mk]
    have a : 0 < orderOf c := orderOf_pos c
    have b : 0 < orderOf d := orderOf_pos d
    have m := Nat.gcd_mul_lcm (orderOf c) (orderOf d)
    have l0 : 0 < Nat.lcm (orderOf c) (orderOf d) := Nat.lcm_pos a b
    have g2 : 2 ≤ Nat.gcd (orderOf c) (orderOf d) := by
      have g0 : 0 < Nat.gcd (orderOf c) (orderOf d) := Nat.gcd_pos_of_pos_left _ a
      have : Nat.gcd (orderOf c) (orderOf d) ≠ 1 := h
      omega
    have : 2 * Nat.lcm (orderOf c) (orderOf d) ≤ orderOf c * orderOf d := by
      rw [← m]; exact Nat.mul_le_mul_right _ g2
    have le : orderOf c * orderOf d ≤ Nat.card G * Nat.card H :=
      Nat.mul_le_mul (orderOf_le_card) (orderOf_le_card)
    omega

/-! ### Products of fields -/

lemma not_field (R S : Type*) [Ring R] [Ring S] [Nontrivial R] [Nontrivial S] :
    ((1, 0) : R × S) ≠ 0 ∧ ((0, 1) : R × S) ≠ 0 ∧ ((1, 0) : R × S) * (0, 1) = 0 ∧
      (∀ z : R × S, (1, 0) * z ≠ 1) ∧ ¬ IsField (R × S) := by
  have a : ((1, 0) : R × S) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have b : ((0, 1) : R × S) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have c : ∀ z : R × S, (1, 0) * z ≠ 1 := by
    intro z h
    have := congrArg Prod.snd h
    simp at this
  refine ⟨a, b, by ext <;> simp, c, fun h => ?_⟩
  obtain ⟨z, hz⟩ := h.mul_inv_cancel a
  exact c z hz

/-- grp.products.false-product-of-fields-is-a-field.witness -/
theorem productFields :
    (((1, 0) : ZMod 2 × ZMod 2) ≠ 0 ∧ (∀ x y : ZMod 2, ((1, 0) : ZMod 2 × ZMod 2) * (x, y) = (x, 0) ∧
        ((1, 0) : ZMod 2 × ZMod 2) * (x, y) ≠ (1, 1)) ∧
      ((0, 1) : ZMod 2 × ZMod 2) ≠ 0 ∧ ((1, 0) : ZMod 2 × ZMod 2) * (0, 1) = (0, 0) ∧
      ¬ IsField (ZMod 2 × ZMod 2)) ∧
    (¬ ∀ (K L : Type) [Field K] [Field L], IsField (K × L)) ∧
    (∀ (K L : Type*) [Field K] [Field L] [Finite K] [Finite L], 4 ≤ Nat.card (K × L)) ∧
    ¬ IsField (ℝ × ℝ) ∧
    (∀ (R S : Type*) [Ring R] [Ring S] [Nontrivial R] [Nontrivial S],
      ((1, 0) : R × S) ≠ 0 ∧ ((0, 1) : R × S) ≠ 0 ∧ ((1, 0) : R × S) * (0, 1) = 0 ∧
      (∀ z : R × S, (1, 0) * z ≠ 1) ∧ ¬ IsField (R × S)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have g2 := not_field (ZMod 2) (ZMod 2)
  refine ⟨⟨g2.1, fun x y => ⟨by ext <;> simp, g2.2.2.2.1 (x, y)⟩, g2.2.1, by simp,
    g2.2.2.2.2⟩, fun h => g2.2.2.2.2 (h (ZMod 2) (ZMod 2)), ?_, (not_field ℝ ℝ).2.2.2.2, ?_⟩
  · intro K L _ _ _ _
    have a : 1 < Nat.card K := Finite.one_lt_card
    have b : 1 < Nat.card L := Finite.one_lt_card
    rw [Nat.card_prod]
    exact Nat.mul_le_mul a b
  · intro R S _ _ _ _
    exact not_field R S

/-! ### Products of torsion groups -/

/-- grp.products.false-product-of-torsion-is-torsion.witness -/
theorem productTorsion :
    ((∀ n : ℕ+, ∀ x : ZMod n, IsOfFinAddOrder x) ∧
      (∀ m : ℕ, 1 ≤ m → (m • (fun n => 1 : ∀ n : ℕ+, ZMod n)) (⟨m + 1, m.succ_pos⟩ : ℕ+) = (m : ZMod (m + 1)) ∧
        m • (fun n => 1 : ∀ n : ℕ+, ZMod n) ≠ 0) ∧
      ¬ IsOfFinAddOrder (fun n => 1 : ∀ n : ℕ+, ZMod n)) ∧
    (¬ ∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)], (∀ i (g : G i), IsOfFinOrder g) →
      ∀ f : ∀ i, G i, IsOfFinOrder f) ∧
    (∀ (ι : Type*) (G : ι → Type*) [∀ i, Group (G i)] (f : ∀ i, G i),
      (∀ m : ℕ, f ^ m = 1 ↔ ∀ i, f i ^ m = 1) ∧
      (IsOfFinOrder f → (∀ i, orderOf (f i) ∣ orderOf f) ∧ ∃ B, ∀ i, orderOf (f i) ≤ B) ∧
      (Finite ι → (∀ i, IsOfFinOrder (f i)) → IsOfFinOrder f) ∧
      ((∀ B, ∃ i, B < orderOf (f i)) → ¬ IsOfFinOrder f)) := by
  have p1 : ∀ n : ℕ+, ∀ x : ZMod n, IsOfFinAddOrder x := fun n x => by
    haveI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
    exact isOfFinAddOrder_of_finite x
  have val : ∀ m : ℕ, (m • (fun n => 1 : ∀ n : ℕ+, ZMod n)) (⟨m + 1, m.succ_pos⟩ : ℕ+)
      = (m : ZMod (m + 1)) := by
    intro m
    show m • (1 : ZMod (m + 1)) = _
    rw [nsmul_one]
  have p2 : ∀ m : ℕ, 1 ≤ m → m • (fun n => 1 : ∀ n : ℕ+, ZMod n) ≠ 0 := by
    intro m hm h
    have h1 := val m
    rw [h] at h1
    have h2 : (m : ZMod (m + 1)) = 0 := h1.symm
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  have p3 : ¬ IsOfFinAddOrder (fun n => 1 : ∀ n : ℕ+, ZMod n) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨m, hm, h⟩
    exact p2 m hm h
  refine ⟨⟨p1, fun m hm => ⟨val m, p2 m hm⟩, p3⟩, ?_, ?_⟩
  · intro h
    have := h ℕ+ (fun n => Multiplicative (ZMod n))
      (fun n g => by
        haveI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
        exact isOfFinOrder_of_finite g) (fun n => Multiplicative.ofAdd 1)
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp this
    apply p2 m hm
    funext n
    have := congrFun e n
    exact congrArg Multiplicative.toAdd this
  · intro ι G _ f
    have q : IsOfFinOrder f → (∀ i, orderOf (f i) ∣ orderOf f) := fun _ i =>
      orderOf_map_dvd (Pi.evalMonoidHom G i) f
    refine ⟨fun m => funext_iff, fun h => ⟨q h, orderOf f, fun i =>
      Nat.le_of_dvd h.orderOf_pos (q h i)⟩, fun _ h => IsOfFinOrder.pi h, fun h hf => ?_⟩
    obtain ⟨i, hi⟩ := h (orderOf f)
    exact absurd (Nat.le_of_dvd hf.orderOf_pos (q hf i)) (not_le.mpr hi)

/-! ### A normal subgroup without complement -/

abbrev N4 : Subgroup (C 4) := zpowers (Multiplicative.ofAdd 2)

lemma card_N4 : Nat.card N4 = 2 :=
  card_order2 _ (by decide) (by decide)

lemma card_C4 : Nat.card (C 4) = 4 := by simp

lemma card_quot_N4 : Nat.card (C 4 ⧸ N4) = 2 := by
  have := N4.card_eq_card_quotient_mul_card_subgroup
  rw [card_C4, card_N4] at this
  omega

lemma N4_le (H : Subgroup (C 4)) (h : H ≠ ⊥) : N4 ≤ H := by
  obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left h
  rw [zpowers_le]
  have : x = Multiplicative.ofAdd 2 ∨ x ^ 2 = Multiplicative.ofAdd 2 := by
    revert x; intro x hx hx1
    have : ∀ y : C 4, y ≠ 1 → y = Multiplicative.ofAdd 2 ∨ y ^ 2 = Multiplicative.ofAdd 2 := by
      decide
    exact this x hx1
  rcases this with e | e
  · exact e ▸ hx
  · exact e ▸ pow_mem hx 2

lemma only_N4 (H : Subgroup (C 4)) (h : Nat.card H = 2) : H = N4 := by
  have ne : H ≠ ⊥ := by
    intro e
    rw [e, card_bot] at h
    omega
  exact (eq_of_le_of_card_ge (N4_le H ne) (by rw [h, card_N4])).symm

lemma no_complement (H : Subgroup (C 4)) : ¬ IsComplement' N4 H := by
  intro h
  have c := h.card_mul_card
  rw [card_N4, card_C4] at c
  have : H = N4 := only_N4 H (by omega)
  subst this
  have d := h.disjoint
  rw [disjoint_self] at d
  have := card_N4
  rw [d, card_bot] at this
  omega

/-- grp.products.false-quotient-lifts-to-subgroup.witness -/
theorem quotientLifts :
    (N4.Normal ∧ Nat.card (C 4) = 4 ∧ Nat.card (C 4 ⧸ N4) = 2 ∧
      (∀ H : Subgroup (C 4), Nat.card H = 2 → H = N4) ∧
      (∀ H : Subgroup (C 4), ¬ IsComplement' N4 H) ∧
      (∀ H : Subgroup (C 4), H ≠ ⊥ → N4 ≤ H) ∧
      (∀ H : Subgroup (C 4), H = ⊥ ∨ H = N4 ∨ H = ⊤)) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], ∃ H : Subgroup G,
      Nonempty (H ≃* G ⧸ N) ∧ IsComplement' N H) ∧
    (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      4 ≤ Nat.card G) ∧
    (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), Nat.card G ≤ 3 →
      ∃ H : Subgroup G, IsComplement' N H) ∧
    (orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1) : C 4 ⧸ N4) = 2 ∧
      (∀ x : C 4, (QuotientGroup.mk x : C 4 ⧸ N4) = QuotientGroup.mk (Multiplicative.ofAdd 1) →
        (x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3) ∧ orderOf x = 4)) ∧
    (IsComplement (N4 : Set (C 4)) {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} ∧
      (Multiplicative.ofAdd 1 : C 4) * Multiplicative.ofAdd 1 ∉
        ({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} : Set (C 4))) := by
  have le3 : ∀ H : Subgroup (C 4), H = ⊥ ∨ H = N4 ∨ H = ⊤ := by
    intro H
    have d := H.card_subgroup_dvd_card
    rw [card_C4] at d
    have le := Nat.le_of_dvd (by omega) d
    have pos : 0 < Nat.card H := Nat.card_pos
    have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
      generalize Nat.card H = a at d le pos ⊢
      interval_cases a <;> omega
    rcases this with h | h | h
    · exact Or.inl (H.eq_bot_of_card_eq h)
    · exact Or.inr (Or.inl (only_N4 H h))
    · exact Or.inr (Or.inr (H.eq_top_of_card_eq (by rw [h, card_C4])))
  have mem : ∀ y : C 4, y ∈ N4 ↔ y = 1 ∨ y = Multiplicative.ofAdd 2 := by
    intro y
    constructor
    · exact mem_order2 (by decide)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have o4 : ∀ x : C 4, x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3 → orderOf x = 4 := by
    intro x hx
    have : x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
      rcases hx with rfl | rfl <;> decide
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using this.1)
      (by simpa using this.2)
    simpa using this
  refine ⟨⟨inferInstance, card_C4, card_quot_N4, only_N4, no_complement, N4_le, le3⟩, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    obtain ⟨H, _, hc⟩ := h (C 4) N4
    exact no_complement H hc
  · intro G _ _ N _ h1 h2
    by_contra hlt
    rcases small_subgroup (by omega : Nat.card G ≤ 3) N with h | h
    · exact h1 h
    · exact h2 h
  · intro G _ _ N h
    rcases small_subgroup h N with rfl | rfl
    · exact ⟨⊤, isComplement'_bot_top⟩
    · exact ⟨⊥, isComplement'_top_bot⟩
  · apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem]
      right; decide
    · rw [Ne, QuotientGroup.eq_one_iff, mem]
      decide
  · intro x hx
    rw [QuotientGroup.eq, mem] at hx
    have key : ∀ y : C 4, y⁻¹ * Multiplicative.ofAdd 1 = 1 ∨
        y⁻¹ * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 →
        y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 3 := by decide
    exact ⟨key x hx, o4 x (key x hx)⟩
  · rw [isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    have key : ∀ g : C 4,
        (g * (Multiplicative.ofAdd 0 : C 4)⁻¹ = 1 ∨
          g * (Multiplicative.ofAdd 0 : C 4)⁻¹ = Multiplicative.ofAdd 2) ∧
        ¬ (g * (Multiplicative.ofAdd 1 : C 4)⁻¹ = 1 ∨
          g * (Multiplicative.ofAdd 1 : C 4)⁻¹ = Multiplicative.ofAdd 2) ∨
        (g * (Multiplicative.ofAdd 1 : C 4)⁻¹ = 1 ∨
          g * (Multiplicative.ofAdd 1 : C 4)⁻¹ = Multiplicative.ofAdd 2) ∧
        ¬ (g * (Multiplicative.ofAdd 0 : C 4)⁻¹ = 1 ∨
          g * (Multiplicative.ofAdd 0 : C 4)⁻¹ = Multiplicative.ofAdd 2) := by decide
    rcases key g with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨⟨Multiplicative.ofAdd 0, Or.inl rfl⟩, (mem _).mpr a, ?_⟩
      rintro ⟨t, ht⟩ h
      rcases ht with rfl | rfl
      · rfl
      · exact absurd ((mem _).mp h) b
    · refine ⟨⟨Multiplicative.ofAdd 1, Or.inr rfl⟩, (mem _).mpr a, ?_⟩
      rintro ⟨t, ht⟩ h
      rcases ht with rfl | rfl
      · exact absurd ((mem _).mp h) b
      · rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-! ### The quotient does not recover the product -/

abbrev G' := (ℕ → ZMod 4) × (ℕ → ZMod 2)

lemma sq22 : ∀ x : C 2 × C 2, x ^ 2 = 1 := by decide

/-- grp.products.false-quotient-recovers-product.witness -/
theorem quotientRecovers :
    (N4.Normal ∧ Nonempty (N4 ≃* C 2) ∧ Nonempty (C 4 ⧸ N4 ≃* C 2) ∧ IsCyclic (C 4) ∧
      ¬ IsCyclic (C 2 × C 2) ∧ IsEmpty (C 4 ≃* N4 × C 2) ∧
      (∀ H : Subgroup (C 4), Nat.card H = 2 → H = N4)) ∧
    (¬ ∀ (G K : Type) [Group G] [Group K] (H : Subgroup G) [H.Normal],
      Nonempty (G ⧸ H ≃* K) → Nonempty (G ≃* H × K)) ∧
    (∀ (G K : Type) [Group G] [Group K] [Finite G] (H : Subgroup G) [H.Normal],
      Nat.card G ≤ 3 → Nonempty (G ⧸ H ≃* K) → Nonempty (G ≃* H × K)) ∧
    (∀ (G : Type) [Group G] (H M : Subgroup G) [H.Normal] [M.Normal], H ⊔ M = ⊤ → H ⊓ M = ⊥ →
      Nonempty (G ≃* H × M)) := by
  have cycN : IsCyclic N4 := inferInstance
  have eN : N4 ≃* C 2 := mulEquivOfCyclicCardEq (by rw [card_N4]; simp)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cycQ : IsCyclic (C 4 ⧸ N4) := isCyclic_of_prime_card card_quot_N4
  have eQ : C 4 ⧸ N4 ≃* C 2 := mulEquivOfCyclicCardEq (by rw [card_quot_N4]; simp)
  have nc : ¬ IsCyclic (C 2 × C 2) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have := orderOf_dvd_of_pow_eq_one (sq22 g)
    have c : Nat.card (C 2 × C 2) = 4 := by simp
    rw [hg, c] at this
    exact absurd this (by decide)
  have noiso : IsEmpty (C 4 ≃* N4 × C 2) := by
    constructor
    intro e
    have f : C 4 ≃* C 2 × C 2 := e.trans (MulEquiv.prodCongr eN (MulEquiv.refl _))
    exact nc (isCyclic_of_surjective f.toMonoidHom f.surjective)
  refine ⟨⟨inferInstance, ⟨eN⟩, ⟨eQ⟩, inferInstance, nc, noiso, only_N4⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e⟩ := h (C 4) (C 2) N4 ⟨eQ⟩
    exact noiso.false e
  · intro G K _ _ _ H _ h3 ⟨e⟩
    rcases small_subgroup h3 H with h | h
    · have u : Unique H := by subst h; infer_instance
      let f : G ⧸ H ≃* G :=
        (QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot
      exact ⟨(f.symm.trans e).trans MulEquiv.uniqueProd.symm⟩
    · have s : Subsingleton (G ⧸ H) := QuotientGroup.subsingleton_iff.mpr h
      have sK : Subsingleton K := e.symm.toEquiv.subsingleton
      have uK : Unique K := uniqueOfSubsingleton 1
      let f : H ≃* G := (MulEquiv.subgroupCongr h).trans Subgroup.topEquiv
      exact ⟨f.symm.trans MulEquiv.prodUnique.symm⟩
  · intro G _ H M _ _ hs hi
    exact recognise H M hi hs

/-! ### The regular representation is not its own centraliser -/

section Regular

variable (G : Type*) [Group G]

def L : Subgroup (Perm G) := (MulAction.toPermHom G G).range

def Rt : Subgroup (Perm G) where
  carrier := {σ | ∃ a : G, ∀ g, σ g = g * a}
  one_mem' := ⟨1, fun g => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, fun g => by rw [Perm.mul_apply, ha, hb, mul_assoc]⟩
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨a⁻¹, fun g => ?_⟩
    apply σ.injective
    rw [show σ (σ⁻¹ g) = g from σ.apply_symm_apply g, ha, inv_mul_cancel_right]

lemma lam_apply (a g : G) : MulAction.toPermHom G G a g = a * g := rfl

lemma centralizer_L : centralizer (L G : Set (Perm G)) = Rt G := by
  ext σ
  rw [mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨σ 1, fun g => ?_⟩
    have := h (MulAction.toPermHom G G g) ⟨g, rfl⟩
    have := congrArg (fun p : Perm G => p 1) this
    simpa [Perm.mul_apply, lam_apply] using this.symm
  · rintro ⟨a, ha⟩ τ ⟨b, rfl⟩
    ext g
    rw [Perm.mul_apply, Perm.mul_apply, lam_apply, lam_apply, ha, ha, mul_assoc]

lemma R_eq_L : Rt G = L G ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have : MulAction.toPermHom G G a ∈ Rt G := h ▸ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := this
    have h1 := hc 1
    have h2 := hc b
    rw [lam_apply] at h1 h2
    rw [mul_one, one_mul] at h1
    rw [h2, h1]
  · intro h
    ext σ
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Equiv.ext fun g => by rw [lam_apply, ha, h]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, fun g => by rw [lam_apply, h]⟩

lemma L_inf : L G ⊓ centralizer (L G : Set (Perm G)) =
    (center G).map (MulAction.toPermHom G G) := by
  ext σ
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    refine ⟨a, mem_center_iff.mpr fun b => ?_, rfl⟩
    have := mem_centralizer_iff.mp h (MulAction.toPermHom G G b) ⟨b, rfl⟩
    have := congrArg (fun p : Perm G => p 1) this
    simpa [Perm.mul_apply, lam_apply] using this
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, mem_centralizer_iff.mpr ?_⟩
    rintro τ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mem_center_iff.mp ha b]

lemma card_Rt : Nat.card (Rt G) = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : G => (⟨Equiv.mulRight a, a, fun _ => rfl⟩ : Rt G)) ⟨?_, ?_⟩)).symm
  · intro a b h
    have := congrArg (fun p : Rt G => (p : Perm G) 1) h
    simpa using this
  · rintro ⟨σ, a, ha⟩
    exact ⟨a, Subtype.ext (Equiv.ext fun g => (ha g).symm)⟩

lemma card_L : Nat.card (L G) = Nat.card G :=
  (Nat.card_congr (MonoidHom.ofInjective (f := MulAction.toPermHom G G)
    MulAction.toPerm_injective).toEquiv).symm

end Regular

/-- grp.products.false-regular-self-centralising.witness -/
theorem regularSelfCentralising :
    (centralizer (L S3 : Set (Perm S3)) = Rt S3 ∧
      L S3 ⊓ centralizer (L S3 : Set (Perm S3)) = (center S3).map (MulAction.toPermHom S3 S3) ∧
      L S3 ⊓ centralizer (L S3 : Set (Perm S3)) = ⊥ ∧
      t12 * c3 ≠ c3 * t12 ∧
      MulAction.toPermHom S3 S3 t12 * MulAction.toPermHom S3 S3 c3 ≠
        MulAction.toPermHom S3 S3 c3 * MulAction.toPermHom S3 S3 t12 ∧
      centralizer (L S3 : Set (Perm S3)) ≠ L S3) ∧
    (¬ ∀ (G : Type) [Group G], centralizer (L G : Set (Perm G)) = L G) ∧
    (∀ (G : Type*) [Group G], centralizer (L G : Set (Perm G)) = Rt G ∧
      Nat.card (centralizer (L G : Set (Perm G))) = Nat.card (L G) ∧
      (Rt G = L G ↔ ∀ a b : G, a * b = b * a)) := by
  have nc : t12 * c3 ≠ c3 * t12 := by decide
  have ne : centralizer (L S3 : Set (Perm S3)) ≠ L S3 := by
    intro h
    rw [centralizer_L, R_eq_L] at h
    exact nc (h t12 c3)
  have z : center S3 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have key : ∀ x : S3, (∀ g : S3, g * x = x * g) → x = 1 := by decide
    exact mem_bot.mpr (key x (mem_center_iff.mp hx))
  refine ⟨⟨centralizer_L _, L_inf _, by rw [L_inf, z, Subgroup.map_bot], nc, ?_, ne⟩,
    fun h => ne (h S3), fun G _ => ⟨centralizer_L G, by rw [centralizer_L, card_Rt, card_L],
      R_eq_L G⟩⟩
  intro h
  rw [← map_mul, ← map_mul] at h
  exact nc (MulAction.toPerm_injective h)

/-! ### Same image, different semidirect products -/

/-- Two homomorphisms from a finite cyclic group with the same image differ by an automorphism. -/
lemma cyclic_equiv {H A : Type*} [Group H] [Finite H] [IsCyclic H] [Group A] (φ ψ : H →* A)
    (hr : φ.range = ψ.range) : ∃ β : H ≃* H, ∀ h, ψ (β h) = φ h := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  have rng : ∀ χ : H →* A, χ.range = zpowers (χ x) := by
    intro χ
    rw [MonoidHom.range_eq_map, ← (eq_top_iff' (zpowers x)).mpr hx, MonoidHom.map_zpowers]
  set a := φ x with ha
  set b := ψ x with hb
  have e : zpowers a = zpowers b := by rw [ha, hb, ← rng, ← rng, hr]
  have hox : orderOf x = Nat.card H := orderOf_eq_card_of_forall_mem_zpowers hx
  have hbd : orderOf b ∣ Nat.card H := hox ▸ orderOf_map_dvd ψ x
  have hbo : IsOfFinOrder b := ψ.isOfFinOrder (isOfFinOrder_of_finite x)
  have ab : a ∈ zpowers b := e ▸ mem_zpowers a
  obtain ⟨i, hi⟩ := (hbo.mem_powers_iff_mem_zpowers.mpr ab)
  have hi' : b ^ i = a := hi
  have oab : orderOf a = orderOf b := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, e]
  have cop : Nat.Coprime i (orderOf b) := by
    have h1 := hbo.orderOf_pow (n := i)
    rw [hi', oab] at h1
    have d0 : 0 < orderOf b := hbo.orderOf_pos
    have g0 : 0 < Nat.gcd (orderOf b) i := Nat.gcd_pos_of_pos_left _ d0
    have : Nat.gcd (orderOf b) i = 1 := by
      by_contra hne
      have := Nat.div_lt_self d0 (show 1 < Nat.gcd (orderOf b) i by omega)
      omega
    exact Nat.Coprime.symm this
  haveI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hbd (ZMod.unitOfCoprime i cop)
  set m := (u : ZMod (Nat.card H)).val with hm
  have mc : Nat.Coprime (Nat.card H) m := (ZMod.val_coe_unit_coprime u).symm
  have mi : b ^ m = b ^ i := by
    rw [pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
    have := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [hm, ZMod.natCast_val]
    exact this
  letI : CommGroup H := IsCyclic.commGroup
  let β : H ≃* H := { powCoprime mc with map_mul' := fun y z => mul_pow y z m }
  refine ⟨β, fun h => ?_⟩
  have : ψ.comp β.toMonoidHom = φ := by
    apply MonoidHom.eq_of_eqOn_dense (s := {x})
    · rw [eq_top_iff]
      intro y _
      rw [← zpowers_eq_closure]
      exact hx y
    · rintro y rfl
      show ψ (y ^ m) = φ y
      rw [map_pow, ← hb, mi, hi', ha]
  exact DFunLike.congr_fun this h

/-- Two homomorphisms from a group of order less than 8 with the same image differ by an
automorphism. -/
lemma small_equiv {H A : Type*} [Group H] [Finite H] [Group A] (hH : Nat.card H < 8)
    (φ ψ : H →* A) (hr : φ.range = ψ.range) : ∃ β : H ≃* H, ∀ h, ψ (β h) = φ h := by
  by_cases cyc : IsCyclic H
  · exact cyclic_equiv φ ψ hr
  have card_eq : ∀ χ : H →* A, Nat.card χ.ker * Nat.card χ.range = Nat.card H := by
    intro χ
    rw [← index_ker, card_mul_index]
  by_cases inj : Function.Injective φ
  · have inj' : Function.Injective ψ := by
      have h1 := card_eq φ
      have h2 := card_eq ψ
      rw [(MonoidHom.ker_eq_bot_iff φ).mpr inj, card_bot, one_mul, hr] at h1
      rw [h1] at h2
      have h0 : 0 < Nat.card H := Nat.card_pos
      have : Nat.card ψ.ker = 1 := Nat.eq_of_mul_eq_mul_right h0 (by rw [h2, one_mul])
      exact (MonoidHom.ker_eq_bot_iff ψ).mp (eq_bot_of_card_eq _ this)
    let β : H ≃* H := (MonoidHom.ofInjective inj).trans
      ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective inj').symm)
    refine ⟨β, fun h => ?_⟩
    have : (MonoidHom.ofInjective inj') (β h) =
        (MulEquiv.subgroupCongr hr) ((MonoidHom.ofInjective inj) h) :=
      (MonoidHom.ofInjective inj').apply_symm_apply _
    exact congrArg Subtype.val this
  by_cases triv : φ.range = ⊥
  · refine ⟨MulEquiv.refl H, fun h => ?_⟩
    have h1 : φ h ∈ φ.range := ⟨h, rfl⟩
    have h2 : ψ h ∈ ψ.range := ⟨h, rfl⟩
    rw [← hr] at h2
    rw [triv, mem_bot] at h1 h2
    show ψ h = φ h
    rw [h1, h2]
  haveI : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have k1 : 1 < Nat.card φ.ker := φ.ker.one_lt_card_iff_ne_bot.mpr
    (fun h => inj ((MonoidHom.ker_eq_bot_iff φ).mp h))
  have r1 : 1 < Nat.card φ.range := φ.range.one_lt_card_iff_ne_bot.mpr triv
  have kk : Nat.card ψ.ker = Nat.card φ.ker := by
    have h1 := card_eq φ
    have h2 := card_eq ψ
    rw [← hr, ← h1] at h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  have prod := card_eq φ
  have h46 : Nat.card H = 4 ∨ Nat.card H = 6 := by
    have h0 : 0 < Nat.card H := Nat.card_pos
    have np : ∀ p, p.Prime → Nat.card H ≠ p := by
      intro p hp h
      haveI : Fact p.Prime := ⟨hp⟩
      exact cyc (isCyclic_of_prime_card h)
    have n1 : Nat.card H ≠ 1 := by
      intro h
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1
      exact cyc inferInstance
    have := np 2 Nat.prime_two
    have := np 3 Nat.prime_three
    have := np 5 Nat.prime_five
    have := np 7 (by norm_num)
    omega
  rcases h46 with h4 | h6
  · have k2 : Nat.card φ.ker = 2 ∧ Nat.card φ.range = 2 := by
      rw [h4] at prod
      generalize Nat.card φ.ker = k at prod k1 ⊢
      generalize Nat.card φ.range = r at prod r1 ⊢
      have : k ≤ 2 := by
        have := Nat.mul_le_mul_left k (show 2 ≤ r from r1)
        omega
      have : k = 2 := by omega
      subst this
      omega
    have ex : Monoid.exponent H = 2 := by
      have sq : ∀ x : H, x ^ 2 = 1 := by
        intro x
        have d := orderOf_dvd_natCard x
        rw [h4] at d
        have le := Nat.le_of_dvd (by omega) d
        have pos := orderOf_pos x
        have ne4 : orderOf x ≠ 4 := fun h => cyc (isCyclic_of_orderOf_eq_card x (by rw [h, h4]))
        apply orderOf_dvd_iff_pow_eq_one.mp
        generalize orderOf x = o at d le pos ne4 ⊢
        interval_cases o <;> omega
      have d : Monoid.exponent H ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
      rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
      · have : Subsingleton H := Monoid.exp_eq_one_iff.mp h
        exact absurd (inferInstance : IsCyclic H) cyc
      · exact h
    haveI : IsKleinFour H := ⟨h4, ex⟩
    have two : ∀ χ : H →* A, Nat.card χ.ker = 2 → ∃ a : H, a ≠ 1 ∧ ∀ h, χ h = 1 ↔ h = 1 ∨ h = a := by
      intro χ hc
      obtain ⟨y, z, hyz, hu⟩ := Nat.card_eq_two_iff.mp hc
      have : ∃ a : χ.ker, a ≠ 1 ∧ ∀ w : χ.ker, w = 1 ∨ w = a := by
        have all : ∀ w : χ.ker, w = y ∨ w = z := fun w => by
          have : w ∈ ({y, z} : Set χ.ker) := hu ▸ Set.mem_univ w
          simpa using this
        rcases all 1 with h1 | h1
        · exact ⟨z, fun h => hyz (h1.symm.trans h.symm), fun w => h1 ▸ all w⟩
        · refine ⟨y, fun h => hyz (h.trans h1), fun w => ?_⟩
          rcases all w with h | h
          · exact Or.inr h
          · exact Or.inl (h.trans h1.symm)
      obtain ⟨a, a1, ha⟩ := this
      refine ⟨a, fun h => a1 (Subtype.ext h), fun h => ⟨fun hh => ?_, ?_⟩⟩
      · rcases ha ⟨h, hh⟩ with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
      · rintro (rfl | rfl)
        · exact map_one χ
        · exact a.2
    obtain ⟨a, a1, ha⟩ := two φ k2.1
    obtain ⟨b, b1, hb⟩ := two ψ (kk.trans k2.1)
    classical
    have s1 : swap a b 1 = 1 := swap_apply_of_ne_of_ne (Ne.symm a1) (Ne.symm b1)
    let β : H ≃* H := IsKleinFour.mulEquiv' (swap a b) s1 ex
    refine ⟨β, fun h => ?_⟩
    have iff : ψ (β h) = 1 ↔ φ h = 1 := by
      show ψ (swap a b h) = 1 ↔ φ h = 1
      rw [ha, hb]
      constructor
      · rintro (e | e)
        · left; exact (swap a b).injective (e.trans s1.symm)
        · right; exact (swap a b).injective (e.trans (swap_apply_left a b).symm)
      · rintro (e | e)
        · left; rw [e, s1]
        · right; rw [e, swap_apply_left]
    by_cases h1 : φ h = 1
    · rw [iff.mpr h1, h1]
    · have h2 : ψ (β h) ≠ 1 := fun e => h1 (iff.mp e)
      obtain ⟨y, z, hyz, hu⟩ := Nat.card_eq_two_iff.mp k2.2
      have all : ∀ w : φ.range, w = y ∨ w = z := fun w => by
        have : w ∈ ({y, z} : Set φ.range) := hu ▸ Set.mem_univ w
        simpa using this
      have m1 : ψ (β h) ∈ φ.range := by rw [hr]; exact ⟨_, rfl⟩
      let p : φ.range := ⟨ψ (β h), m1⟩
      let q : φ.range := ⟨φ h, h, rfl⟩
      have p1 : p ≠ 1 := fun e => h2 (congrArg Subtype.val e)
      have q1 : q ≠ 1 := fun e => h1 (congrArg Subtype.val e)
      have : p = q := by
        rcases all 1 with o | o <;> rcases all p with x | x <;> rcases all q with w | w <;>
          first
          | exact x.trans w.symm
          | exact absurd (x.trans o.symm) p1
          | exact absurd (w.trans o.symm) q1
      exact congrArg Subtype.val this
  · have cases' : (Nat.card φ.ker = 2 ∧ Nat.card φ.range = 3) ∨
        (Nat.card φ.ker = 3 ∧ Nat.card φ.range = 2) := by
      rw [h6] at prod
      generalize Nat.card φ.ker = k at prod k1 ⊢
      generalize Nat.card φ.range = r at prod r1 ⊢
      have : k ≤ 3 := by
        have := Nat.mul_le_mul_left k (show 2 ≤ r from r1)
        omega
      interval_cases k <;> omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rcases cases' with ⟨ck, cr⟩ | ⟨ck, cr⟩
    · exfalso
      have central : φ.ker ≤ center H := by
        intro x hx
        rw [mem_center_iff]
        intro g
        by_cases x1 : x = 1
        · rw [x1, mul_one, one_mul]
        have c : g * x * g⁻¹ ∈ φ.ker := (MonoidHom.normal_ker φ).conj_mem x hx g
        obtain ⟨y, z, hyz, hu⟩ := Nat.card_eq_two_iff.mp ck
        have all : ∀ w : φ.ker, w = y ∨ w = z := fun w => by
          have : w ∈ ({y, z} : Set φ.ker) := hu ▸ Set.mem_univ w
          simpa using this
        let p : φ.ker := ⟨g * x * g⁻¹, c⟩
        let q : φ.ker := ⟨x, hx⟩
        have p1 : p ≠ 1 := fun e => x1 (conj_eq_one_iff.mp (congrArg Subtype.val e))
        have q1 : q ≠ 1 := fun e => x1 (congrArg Subtype.val e)
        have : p = q := by
          rcases all 1 with o | o <;> rcases all p with a | a <;> rcases all q with b | b <;>
            first
            | exact a.trans b.symm
            | exact absurd (a.trans o.symm) p1
            | exact absurd (b.trans o.symm) q1
        have := congrArg Subtype.val this
        exact mul_inv_eq_iff_eq_mul.mp this
      haveI : IsCyclic φ.range := isCyclic_of_prime_card cr
      have comm : ∀ x y : H, x * y = y * x := by
        have h' : φ.rangeRestrict.ker ≤ center H := by rwa [φ.ker_rangeRestrict]
        letI := commGroupOfCyclicCenterQuotient φ.rangeRestrict h'
        exact fun x y => mul_comm x y
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h6]; norm_num)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [h6]; norm_num)
      have : orderOf (x * y) = 6 := by
        rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (comm x y)
          (by rw [hx, hy]; norm_num), hx, hy]
      exact cyc (isCyclic_of_orderOf_eq_card (x * y) (by rw [this, h6]))
    · have idx : φ.ker.index = 2 := by rw [index_ker, cr]
      have le : ψ.ker ≤ φ.ker := by
        intro x hx
        have o : orderOf (⟨x, hx⟩ : ψ.ker) ∣ 3 := by
          rw [← ck, ← kk]; exact orderOf_dvd_natCard _
        have x3 : x ^ 3 = 1 := by
          have := orderOf_dvd_iff_pow_eq_one.mp o
          exact congrArg Subtype.val this
        have s : x ^ 2 ∈ φ.ker := sq_mem_of_index_two idx x
        have : (x ^ 2) ^ 2 = x := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, x3, one_mul]
        exact this ▸ pow_mem s 2
      have eqk : ψ.ker = φ.ker := eq_of_le_of_card_ge le (by rw [kk])
      refine ⟨MulEquiv.refl H, fun h => ?_⟩
      show ψ h = φ h
      have iff : ψ h = 1 ↔ φ h = 1 := by
        rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, eqk]
      by_cases h1 : φ h = 1
      · rw [iff.mpr h1, h1]
      · have h2 : ψ h ≠ 1 := fun e => h1 (iff.mp e)
        obtain ⟨y, z, hyz, hu⟩ := Nat.card_eq_two_iff.mp cr
        have all : ∀ w : φ.range, w = y ∨ w = z := fun w => by
          have : w ∈ ({y, z} : Set φ.range) := hu ▸ Set.mem_univ w
          simpa using this
        have m1 : ψ h ∈ φ.range := by rw [hr]; exact ⟨_, rfl⟩
        let p : φ.range := ⟨ψ h, m1⟩
        let q : φ.range := ⟨φ h, h, rfl⟩
        have p1 : p ≠ 1 := fun e => h2 (congrArg Subtype.val e)
        have q1 : q ≠ 1 := fun e => h1 (congrArg Subtype.val e)
        have : p = q := by
          rcases all 1 with o | o <;> rcases all p with x | x <;> rcases all q with w | w <;>
            first
            | exact x.trans w.symm
            | exact absurd (x.trans o.symm) p1
            | exact absurd (w.trans o.symm) q1
        exact congrArg Subtype.val this

lemma iso_of_twist {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N) (β : H ≃* H)
    (h : ∀ x, ψ (β x) = φ x) : Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H) :=
  ⟨SemidirectProduct.congr (MulEquiv.refl N) β (fun g => by
    rw [h g]
    ext x
    rfl)⟩

lemma same_image_small {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ ψ : H →* MulAut N) (hr : φ.range = ψ.range)
    (ne : IsEmpty (N ⋊[φ] H ≃* N ⋊[ψ] H)) :
    ¬ IsCyclic H ∧ 3 ≤ Nat.card N ∧ 8 ≤ Nat.card H ∧ 24 ≤ Nat.card N * Nat.card H := by
  have n3 : 3 ≤ Nat.card N := by
    by_contra h
    have sub : ∀ e : MulAut N, ∀ x, e x = x := by
      intro e x
      by_cases x1 : x = 1
      · rw [x1, map_one]
      have e1 : e x ≠ 1 := fun h => x1 (e.injective (h.trans (map_one e).symm))
      by_contra hne
      have : 2 < Nat.card N := by
        haveI := Fintype.ofFinite N
        classical
        rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
        exact ⟨1, x, e x, Ne.symm x1, Ne.symm e1, Ne.symm hne⟩
      omega
    have : φ = ψ := by
      ext h x
      rw [sub (φ h), sub (ψ h)]
    subst this
    exact ne.false (MulEquiv.refl _)
  have h8 : 8 ≤ Nat.card H := by
    by_contra h
    obtain ⟨β, hβ⟩ := small_equiv (by omega) φ ψ hr
    obtain ⟨e⟩ := iso_of_twist φ ψ β hβ
    exact ne.false e
  refine ⟨fun c => ?_, n3, h8, Nat.mul_le_mul n3 h8⟩
  obtain ⟨β, hβ⟩ := cyclic_equiv φ ψ hr
  obtain ⟨e⟩ := iso_of_twist φ ψ β hβ
  exact ne.false e

abbrev N3 := C 3
abbrev H8 := C 4 × C 2

def iv : MulAut N3 := MulEquiv.inv N3

/-- The action in which `u` acts by `(-1)^a` and `v` by `(-1)^b`. -/
def act (a b : ℕ) (ha : iv ^ (a * 4) = 1) (hb : iv ^ (b * 2) = 1) : H8 →* MulAut N3 where
  toFun h := iv ^ (a * h.1.toAdd.val + b * h.2.toAdd.val)
  map_one' := by
    show iv ^ (a * 0 + b * 0) = 1
    simp
  map_mul' x y := by
    have i2 : iv ^ 2 = 1 := by ext z; revert z; decide
    rw [← pow_add]
    apply pow_eq_pow_iff_modEq.mpr
    have o : orderOf iv ∣ 2 := orderOf_dvd_of_pow_eq_one i2
    apply Nat.ModEq.of_dvd o
    have key : ∀ (x y : H8) (a b : ZMod 2),
        a * ((x * y).1.toAdd.val : ZMod 2) + b * ((x * y).2.toAdd.val : ZMod 2) =
        a * (x.1.toAdd.val : ZMod 2) + b * (x.2.toAdd.val : ZMod 2) +
          (a * (y.1.toAdd.val : ZMod 2) + b * (y.2.toAdd.val : ZMod 2)) := by decide
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have := key x y a b
    rw [this]

lemma iv2 : iv ^ 2 = 1 := by ext z; revert z; decide

lemma ivp (a k : ℕ) : iv ^ (a * (2 * k)) = 1 := by
  rw [show a * (2 * k) = 2 * (a * k) by ring, pow_mul, iv2, one_pow]

def φ₀ : H8 →* MulAut N3 := act 1 0 (ivp 1 2) (ivp 0 1)
def ψ₀ : H8 →* MulAut N3 := act 0 1 (ivp 0 2) (ivp 1 1)
def χ₀ : H8 →* MulAut N3 := act 1 1 (ivp 1 2) (ivp 1 1)

def u : H8 := (Multiplicative.ofAdd 1, 1)
def v : H8 := (1, Multiplicative.ofAdd 1)

lemma iv_ne : iv ≠ 1 := by
  intro h
  have := congrArg (fun e : MulAut N3 => e (Multiplicative.ofAdd 1)) h
  exact absurd this (by decide)

instance : DecidableEq (MulAut N3) := fun a b =>
  decidable_of_iff (∀ x, a x = b x) ⟨MulEquiv.ext, fun h x => h ▸ rfl⟩

lemma aut3 (e : MulAut N3) : e = 1 ∨ e = iv := by
  have key : ∀ f : N3 → N3, f 1 = 1 → Function.Injective f →
      (∀ x, f x = x) ∨ (∀ x, f x = x⁻¹) := by decide
  rcases key e (map_one e) e.injective with h | h
  · exact Or.inl (MulEquiv.ext h)
  · exact Or.inr (MulEquiv.ext h)

lemma range_top (f : H8 →* MulAut N3) (x : H8) (h : f x = iv) : f.range = ⊤ := by
  rw [eq_top_iff]
  intro e _
  rcases aut3 e with rfl | rfl
  · exact one_mem _
  · exact ⟨x, h⟩

lemma phi_u : φ₀ u = iv := by decide
lemma phi_v : φ₀ v = 1 := by decide
lemma psi_u : ψ₀ u = 1 := by decide
lemma psi_v : ψ₀ v = iv := by decide
lemma chi_u : χ₀ u = iv := by decide
lemma chi_v : χ₀ v = iv := by decide

abbrev Gp := N3 ⋊[φ₀] H8
abbrev Gq := N3 ⋊[ψ₀] H8

instance (f : H8 →* MulAut N3) : DecidableEq (N3 ⋊[f] H8) :=
  SemidirectProduct.equivProd.decidableEq
instance (f : H8 →* MulAut N3) : Fintype (N3 ⋊[f] H8) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

lemma square_phi (x : N3) (i : C 4) (j : C 2) :
    (⟨x, (i, j)⟩ : Gp) ^ 2 = ⟨x * (iv ^ i.toAdd.val) x, (i ^ 2, 1)⟩ := by
  revert x i j; decide

lemma square_psi (x : N3) (i : C 4) (j : C 2) :
    (⟨x, (i, j)⟩ : Gq) ^ 2 = ⟨x * (iv ^ j.toAdd.val) x, (i ^ 2, 1)⟩ := by
  revert x i j; decide

lemma inv_phi : Fintype.card {g : Gp // g ^ 2 = 1 ∧ g ≠ 1} = 3 := by decide
lemma inv_psi : Fintype.card {g : Gq // g ^ 2 = 1 ∧ g ≠ 1} = 7 := by decide

lemma not_iso : IsEmpty (Gp ≃* Gq) := by
  constructor
  intro e
  have : Fintype.card {g : Gp // g ^ 2 = 1 ∧ g ≠ 1} =
      Fintype.card {g : Gq // g ^ 2 = 1 ∧ g ≠ 1} := by
    refine Fintype.card_congr (e.toEquiv.subtypeEquiv fun g => ?_)
    show _ ↔ (e g) ^ 2 = 1 ∧ e g ≠ 1
    rw [← map_pow, map_eq_one_iff e e.injective, Ne, Ne, map_eq_one_iff e e.injective]
  rw [inv_phi, inv_psi] at this
  omega

lemma ker_phi_elems : ∀ h : H8, φ₀ h = 1 ↔ h.1 ^ 2 = 1 := by decide
lemma ker_psi_elems : ∀ h : H8, ψ₀ h = 1 ↔ h.2 = 1 := by decide
lemma ker_chi_elems : ∀ h : H8, χ₀ h = 1 ↔ h ∈ ({1, u * v, (u * v) ^ 2, (u * v) ^ 3} : Finset H8) := by
  decide

lemma ker_phi : φ₀.ker = Subgroup.closure {u ^ 2, v} := by
  apply le_antisymm
  · intro h hh
    have key : ∀ h : H8, h.1 ^ 2 = 1 → h = 1 ∨ h = u ^ 2 ∨ h = v ∨ h = u ^ 2 * v := by decide
    have m1 : u ^ 2 ∈ Subgroup.closure {u ^ 2, v} := subset_closure (Or.inl rfl)
    have m2 : v ∈ Subgroup.closure {u ^ 2, v} := subset_closure (Or.inr rfl)
    rcases key h ((ker_phi_elems h).mp hh) with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact m1
    · exact m2
    · exact mul_mem m1 m2
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact (ker_phi_elems _).mpr (by decide)
    · exact (ker_phi_elems _).mpr (by decide)

lemma ker_psi : ψ₀.ker = zpowers u := by
  apply le_antisymm
  · intro h hh
    have key : ∀ h : H8, h.2 = 1 → h = u ^ h.1.toAdd.val := by decide
    rw [key h ((ker_psi_elems h).mp hh)]
    exact npow_mem_zpowers _ _
  · rw [zpowers_le]
    exact psi_u

lemma ker_chi : χ₀.ker = zpowers (u * v) := by
  apply le_antisymm
  · intro h hh
    have := (ker_chi_elems h).mp hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · exact npow_mem_zpowers _ _
    · exact npow_mem_zpowers _ _
  · rw [zpowers_le]
    exact (ker_chi_elems _).mpr (by simp)

/-- The automorphism of `C₄ × C₂` with `u ↦ uv`, `v ↦ v`. -/
def shear : H8 ≃* H8 where
  toFun h := (h.1, h.2 * Multiplicative.ofAdd (h.1.toAdd.val : ZMod 2))
  invFun h := (h.1, h.2 * Multiplicative.ofAdd (h.1.toAdd.val : ZMod 2))
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma shear_u : shear u = u * v := by decide
lemma shear_v : shear v = v := by decide
lemma chi_shear : ∀ h : H8, χ₀ (shear h) = ψ₀ h := by decide

lemma homs3 (f : H8 →* MulAut N3) (hf : f ≠ 1) : f = φ₀ ∨ f = ψ₀ ∨ f = χ₀ := by
  have gen : ∀ h : H8, h = u ^ h.1.toAdd.val * v ^ h.2.toAdd.val := by decide
  have ext : ∀ g k : H8 →* MulAut N3, g u = k u → g v = k v → g = k := by
    intro g k h1 h2
    apply MonoidHom.ext
    intro h
    rw [gen h, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]
  rcases aut3 (f u) with a | a <;> rcases aut3 (f v) with b | b
  · exact absurd (ext f 1 a b) hf
  · exact Or.inr (Or.inl (ext f ψ₀ (a.trans psi_u.symm) (b.trans psi_v.symm)))
  · exact Or.inl (ext f φ₀ (a.trans phi_u.symm) (b.trans phi_v.symm))
  · exact Or.inr (Or.inr (ext f χ₀ (a.trans chi_u.symm) (b.trans chi_v.symm)))

/-- The isomorphism from `C₃ ⋊ C₄` (by inversion) times `C₂`. -/
def tw : C 4 →* MulAut N3 := φ₀.comp (MonoidHom.inl (C 4) (C 2))
def tw2 : C 2 →* MulAut N3 := ψ₀.comp (MonoidHom.inr (C 4) (C 2))

lemma phi_fst : ∀ (i : C 4) (j : C 2), φ₀ (i, j) = tw i := by decide
lemma psi_snd : ∀ (i : C 4) (j : C 2), ψ₀ (i, j) = tw2 j := by decide

lemma split_phi : Nonempty (Gp ≃* (N3 ⋊[tw] C 4) × C 2) := by
  refine ⟨{ toFun := fun g => (⟨g.left, g.right.1⟩, g.right.2)
            invFun := fun p => ⟨p.1.left, (p.1.right, p.2)⟩
            left_inv := fun g => rfl
            right_inv := fun p => rfl
            map_mul' := fun a b => ?_ }⟩
  have : φ₀ a.right = tw a.right.1 := phi_fst a.right.1 a.right.2
  refine Prod.ext (SemidirectProduct.ext ?_ rfl) rfl
  simp [SemidirectProduct.mul_left, this]

lemma split_psi : Nonempty (Gq ≃* (N3 ⋊[tw2] C 2) × C 4) := by
  refine ⟨{ toFun := fun g => (⟨g.left, g.right.2⟩, g.right.1)
            invFun := fun p => ⟨p.1.left, (p.2, p.1.right)⟩
            left_inv := fun g => rfl
            right_inv := fun p => rfl
            map_mul' := fun a b => ?_ }⟩
  have : ψ₀ a.right = tw2 a.right.2 := psi_snd a.right.1 a.right.2
  refine Prod.ext (SemidirectProduct.ext ?_ rfl) rfl
  simp [SemidirectProduct.mul_left, this]

/-- `C₃ ⋊ C₂` is the symmetric group on three points. -/
def fN : N3 →* S3 where
  toFun x := c3 ^ x.toAdd.val
  map_one' := by decide
  map_mul' := by decide
def fH : C 2 →* S3 where
  toFun x := t12 ^ x.toAdd.val
  map_one' := by decide
  map_mul' := by decide

lemma s3_iso : Nonempty (N3 ⋊[tw2] C 2 ≃* S3) := by
  have compat : ∀ g : C 2, fN.comp (tw2 g).toMonoidHom = (MulAut.conj (fH g)).toMonoidHom.comp fN := by
    have key : ∀ (g : C 2) (x : N3), fN (tw2 g x) = fH g * fN x * (fH g)⁻¹ := by decide
    exact fun g => MonoidHom.ext fun x => key g x
  let f := SemidirectProduct.lift fN fH compat
  haveI : Fintype (N3 ⋊[tw2] C 2) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  haveI : DecidableEq (N3 ⋊[tw2] C 2) := SemidirectProduct.equivProd.decidableEq
  have val : ∀ g : N3 ⋊[tw2] C 2, f g = fN g.left * fH g.right := fun g => rfl
  have inj : Function.Injective f := by
    have key : ∀ (x y : N3) (i j : C 2), fN x * fH i = fN y * fH j → x = y ∧ i = j := by decide
    intro a b h
    rw [val, val] at h
    obtain ⟨h1, h2⟩ := key _ _ _ _ h
    exact SemidirectProduct.ext h1 h2
  have c : Fintype.card (N3 ⋊[tw2] C 2) = Fintype.card S3 := by
    rw [Fintype.card_congr SemidirectProduct.equivProd]
    decide
  exact ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, c⟩)⟩

/-- `C₃ ⋊ C₄` is the dicyclic group of order 12. -/
def qmap (g : N3 ⋊[tw] C 4) : QuaternionGroup 3 :=
  QuaternionGroup.a (2 * (g.left.toAdd.val : ZMod 6)) *
    (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ g.right.toAdd.val

lemma dic_iso : Nonempty (N3 ⋊[tw] C 4 ≃* QuaternionGroup 3) := by
  haveI : Fintype (N3 ⋊[tw] C 4) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  haveI : DecidableEq (N3 ⋊[tw] C 4) := SemidirectProduct.equivProd.decidableEq
  have hm' : ∀ (x y : N3) (i j : C 4),
      qmap (⟨x, i⟩ * ⟨y, j⟩) = qmap ⟨x, i⟩ * qmap ⟨y, j⟩ := by
    unfold qmap
    decide
  have inj' : ∀ (x y : N3) (i j : C 4), qmap ⟨x, i⟩ = qmap ⟨y, j⟩ → x = y ∧ i = j := by
    unfold qmap
    decide
  have hm : ∀ a b : N3 ⋊[tw] C 4, qmap (a * b) = qmap a * qmap b := fun a b => hm' _ _ _ _
  have inj : Function.Injective qmap := fun a b h => by
    obtain ⟨h1, h2⟩ := inj' _ _ _ _ h
    exact SemidirectProduct.ext h1 h2
  have c : Fintype.card (N3 ⋊[tw] C 4) = Fintype.card (QuaternionGroup 3) := by
    rw [Fintype.card_congr SemidirectProduct.equivProd]
    decide
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' qmap hm)
    ((Fintype.bijective_iff_injective_and_card qmap).mpr ⟨inj, c⟩)⟩

/-- grp.products.false-same-image-same-product.witness -/
theorem sameImage :
    (φ₀ u = iv ∧ φ₀ v = 1 ∧ ψ₀ u = 1 ∧ ψ₀ v = iv ∧
      φ₀.range = ⊤ ∧ ψ₀.range = ⊤ ∧ (∀ e : MulAut N3, e = 1 ∨ e = iv) ∧ iv ≠ 1 ∧
      (∀ (x : N3) (i : C 4) (j : C 2),
        (⟨x, (i, j)⟩ : Gp) ^ 2 = ⟨x * (iv ^ i.toAdd.val) x, (i ^ 2, 1)⟩ ∧
        (⟨x, (i, j)⟩ : Gq) ^ 2 = ⟨x * (iv ^ j.toAdd.val) x, (i ^ 2, 1)⟩) ∧
      Nat.card {g : Gp // g ^ 2 = 1 ∧ g ≠ 1} = 3 ∧
      Nat.card {g : Gq // g ^ 2 = 1 ∧ g ≠ 1} = 7 ∧
      IsEmpty (Gp ≃* Gq) ∧ Nat.card N3 * Nat.card H8 = 24) ∧
    Nonempty (Gp ≃* QuaternionGroup 3 × C 2) ∧
    Nonempty (Gq ≃* Equiv.Perm (Fin 3) × C 4) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] (f g : H →* MulAut N), f.range = g.range →
      Nonempty (N ⋊[f] H ≃* N ⋊[g] H)) ∧
    (∀ (N H : Type*) [Group N] [Group H] [Finite N] [Finite H] (f g : H →* MulAut N),
      f.range = g.range → IsEmpty (N ⋊[f] H ≃* N ⋊[g] H) →
      ¬ IsCyclic H ∧ 3 ≤ Nat.card N ∧ 8 ≤ Nat.card H ∧ 24 ≤ Nat.card N * Nat.card H) ∧
    (φ₀.ker = Subgroup.closure {u ^ 2, v} ∧ ψ₀.ker = zpowers u ∧
      (∀ x : φ₀.ker, x ^ 2 = 1) ∧ Nat.card φ₀.ker = 4 ∧ IsCyclic ψ₀.ker ∧ Nat.card ψ₀.ker = 4 ∧
      IsEmpty (φ₀.ker ≃* ψ₀.ker) ∧
      (¬ ∃ (α : MulAut N3) (β : MulAut H8), ∀ h, ψ₀ (β h) = α * φ₀ h * α⁻¹)) ∧
    (χ₀ u = iv ∧ χ₀ v = iv ∧ χ₀.ker = zpowers (u * v) ∧ IsCyclic χ₀.ker ∧ Nat.card χ₀.ker = 4 ∧
      shear u = u * v ∧ shear v = v ∧ (∀ h, χ₀ (shear h) = ψ₀ h) ∧
      (∀ f : H8 →* MulAut N3, f ≠ 1 ↔ f = φ₀ ∨ f = ψ₀ ∨ f = χ₀) ∧
      φ₀ ≠ ψ₀ ∧ φ₀ ≠ χ₀ ∧ ψ₀ ≠ χ₀ ∧
      (∀ f : H8 →* MulAut N3, f ≠ 1 →
        (Nonempty (N3 ⋊[f] H8 ≃* Gp) ∨ Nonempty (N3 ⋊[f] H8 ≃* Gq))) ∧
      (¬ ∀ a b : Gp, a * b = b * a) ∧ (¬ ∀ a b : Gq, a * b = b * a)) := by
  have r1 := range_top φ₀ u phi_u
  have r2 := range_top ψ₀ v psi_v
  have cardN : Nat.card N3 * Nat.card H8 = 24 := by simp
  have c1 : Nat.card {g : Gp // g ^ 2 = 1 ∧ g ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; exact inv_phi
  have c2 : Nat.card {g : Gq // g ^ 2 = 1 ∧ g ≠ 1} = 7 := by
    rw [Nat.card_eq_fintype_card]; exact inv_psi
  have kc : ∀ f : H8 →* MulAut N3, f.range = ⊤ → Nat.card f.ker = 4 := by
    intro f hf
    have h2 : Nat.card (MulAut N3) = 2 := by
      rw [Nat.card_eq_two_iff]
      refine ⟨1, iv, Ne.symm iv_ne, ?_⟩
      ext e
      simpa using aut3 e
    have := f.ker.card_mul_index
    rw [index_ker, hf, card_top, h2] at this
    have c8 : Nat.card H8 = 8 := by simp
    omega
  have cyc_psi : IsCyclic ψ₀.ker := by rw [ker_psi]; infer_instance
  have cyc_chi : IsCyclic χ₀.ker := by rw [ker_chi]; infer_instance
  have sq : ∀ x : φ₀.ker, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have key : ∀ h : H8, h.1 ^ 2 = 1 → h ^ 2 = 1 := by decide
    exact Subtype.ext (key x ((ker_phi_elems x).mp hx))
  have nk : IsEmpty (φ₀.ker ≃* ψ₀.ker) := by
    constructor
    intro e
    obtain ⟨g, hg⟩ := cyc_psi.exists_ofOrder_eq_natCard
    have : g ^ 2 = 1 := by
      have := congrArg e (sq (e.symm g))
      rwa [map_pow, e.apply_symm_apply, map_one] at this
    have d := orderOf_dvd_of_pow_eq_one this
    rw [hg, kc ψ₀ r2] at d
    exact absurd d (by decide)
  have neq : ¬ ∃ (α : MulAut N3) (β : MulAut H8), ∀ h, ψ₀ (β h) = α * φ₀ h * α⁻¹ := by
    rintro ⟨α, β, h⟩
    have iff : ∀ x, ψ₀ (β x) = 1 ↔ φ₀ x = 1 := fun x => by rw [h x, conj_eq_one_iff]
    have m : φ₀.ker.map β.toMonoidHom = ψ₀.ker := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (iff x).mpr hx
      · intro hy
        refine ⟨β.symm y, (iff _).mp ?_, β.apply_symm_apply y⟩
        rw [β.apply_symm_apply]; exact hy
    exact nk.false ((β.subgroupMap φ₀.ker).trans (MulEquiv.subgroupCongr m))
  have pq : φ₀ ≠ ψ₀ := fun h => iv_ne (by rw [← phi_u, h, psi_u])
  have pc : φ₀ ≠ χ₀ := fun h => iv_ne (by rw [← chi_v, ← h, phi_v])
  have qc : ψ₀ ≠ χ₀ := fun h => iv_ne (by rw [← chi_u, ← h, psi_u])
  have n1 : ∀ f : H8 →* MulAut N3, f u = iv ∨ f v = iv → f ≠ 1 := by
    intro f h e
    subst e
    rcases h with h | h <;> exact iv_ne h.symm
  have forms : ∀ f : H8 →* MulAut N3, f ≠ 1 →
      (Nonempty (N3 ⋊[f] H8 ≃* Gp) ∨ Nonempty (N3 ⋊[f] H8 ≃* Gq)) := by
    intro f hf
    rcases homs3 f hf with rfl | rfl | rfl
    · exact Or.inl ⟨MulEquiv.refl _⟩
    · exact Or.inr ⟨MulEquiv.refl _⟩
    · obtain ⟨e⟩ := iso_of_twist ψ₀ χ₀ shear chi_shear
      exact Or.inr ⟨e.symm⟩
  have nab1 : ¬ ∀ a b : Gp, a * b = b * a := by
    intro h
    have := h ⟨Multiplicative.ofAdd 1, 1⟩ ⟨1, u⟩
    exact absurd this (by decide)
  have nab2 : ¬ ∀ a b : Gq, a * b = b * a := by
    intro h
    have := h ⟨Multiplicative.ofAdd 1, 1⟩ ⟨1, v⟩
    exact absurd this (by decide)
  have iso1 : Nonempty (Gp ≃* QuaternionGroup 3 × C 2) := by
    obtain ⟨e⟩ := split_phi
    obtain ⟨f⟩ := dic_iso
    exact ⟨e.trans (MulEquiv.prodCongr f (MulEquiv.refl _))⟩
  have iso2 : Nonempty (Gq ≃* Equiv.Perm (Fin 3) × C 4) := by
    obtain ⟨e⟩ := split_psi
    obtain ⟨f⟩ := s3_iso
    exact ⟨e.trans (MulEquiv.prodCongr f (MulEquiv.refl _))⟩
  refine ⟨⟨phi_u, phi_v, psi_u, psi_v, r1, r2, aut3, iv_ne,
      fun x i j => ⟨square_phi x i j, square_psi x i j⟩, c1, c2, not_iso, cardN⟩, iso1, iso2,
    ?_, fun N H _ _ _ _ f g hr ne => same_image_small f g hr ne,
    ⟨ker_phi, ker_psi, sq, kc φ₀ r1, cyc_psi, kc ψ₀ r2, nk, neq⟩,
    chi_u, chi_v, ker_chi, cyc_chi, kc χ₀ (range_top χ₀ u chi_u), shear_u, shear_v, chi_shear,
    ?_, pq, pc, qc, forms, nab1, nab2⟩
  · intro h
    obtain ⟨e⟩ := h N3 H8 φ₀ ψ₀ (r1.trans r2.symm)
    exact not_iso.false e
  · intro f
    refine ⟨homs3 f, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact n1 _ (Or.inl phi_u)
    · exact n1 _ (Or.inr psi_v)
    · exact n1 _ (Or.inl chi_u)

/-- Part of grp.products.false-quotient-recovers-product.witness: an infinite group in which `G ≅ H × G/H` although `H` has no
direct complement. -/
theorem quotientInfinite :
    Infinite (Multiplicative G') ∧ ∃ H : Subgroup (Multiplicative G'),
      Nonempty (Multiplicative G' ≃* H × (Multiplicative G' ⧸ H)) ∧
      ¬ ∃ M : Subgroup (Multiplicative G'), H ⊔ M = ⊤ ∧ H ⊓ M = ⊥ := by
  let z : G' := ((Pi.single 0 2 : ℕ → ZMod 4), 0)
  let h : Multiplicative G' := Multiplicative.ofAdd z
  have z2 : z + z = 0 := by
    refine Prod.ext ?_ (by simp [z])
    show (Pi.single 0 2 : ℕ → ZMod 4) + (Pi.single 0 2 : ℕ → ZMod 4) = 0
    rw [← Pi.single_add, show (2 : ZMod 4) + 2 = 0 by decide, Pi.single_zero]
  have z0 : z ≠ 0 := by
    intro e
    have := congrFun (congrArg Prod.fst e) 0
    simp [z] at this
    exact absurd this (by decide)
  have h2 : h ^ 2 = 1 := by
    rw [pow_two]; exact congrArg Multiplicative.ofAdd z2
  have h1 : h ≠ 1 := fun e => z0 (congrArg Multiplicative.toAdd e)
  refine ⟨inferInstanceAs (Infinite G'), zpowers h, ?_, ?_⟩
  swap
  · rintro ⟨M, hs, hi⟩
    let y : Multiplicative G' := Multiplicative.ofAdd ((Pi.single 0 1 : ℕ → ZMod 4), 0)
    have y2 : y ^ 2 = h := by
      rw [pow_two]
      refine congrArg Multiplicative.ofAdd (Prod.ext ?_ (add_zero _))
      show (Pi.single 0 1 : ℕ → ZMod 4) + (Pi.single 0 1 : ℕ → ZMod 4) = (Pi.single 0 2 : ℕ → ZMod 4)
      rw [← Pi.single_add, show (1 : ZMod 4) + 1 = 2 by decide]
    have hy : y ∈ zpowers h ⊔ M := hs ▸ mem_top y
    obtain ⟨a, ha, m, hm, e⟩ := mem_sup.mp hy
    have a2 : a ^ 2 = 1 := by
      rcases mem_order2 h2 ha with rfl | rfl
      · exact one_pow 2
      · exact h2
    have : h ∈ M := by
      rw [← y2, ← e, mul_pow, a2, one_mul]
      exact pow_mem hm 2
    have : h ∈ zpowers h ⊓ M := ⟨mem_zpowers h, this⟩
    rw [hi, mem_bot] at this
    exact h1 this
  · -- the quotient is isomorphic to the group itself
    let red : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    have red2 : red 2 = 0 := by decide
    let f : G' →+ G' :=
      { toFun := fun p => (fun n => p.1 (n + 1), fun n => Nat.casesOn n (red (p.1 0)) p.2)
        map_zero' := by
          refine Prod.ext rfl (funext fun n => ?_)
          cases n
          · exact map_zero red
          · rfl
        map_add' := fun a b => by
          refine Prod.ext rfl (funext fun n => ?_)
          cases n
          · exact map_add red _ _
          · rfl }
    let F : Multiplicative G' →* Multiplicative G' := AddMonoidHom.toMultiplicative f
    have surj : Function.Surjective F := by
      intro q
      obtain ⟨a, b⟩ := Multiplicative.toAdd q, Multiplicative.toAdd q
      have lift : ∃ c : ZMod 4, red c = (Multiplicative.toAdd q).2 0 := by
        have : ∀ d : ZMod 2, ∃ c : ZMod 4, (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) c = d := by
          decide
        exact this _
      obtain ⟨c, hc⟩ := lift
      refine ⟨Multiplicative.ofAdd ((fun n => Nat.casesOn n c (Multiplicative.toAdd q).1),
        fun n => (Multiplicative.toAdd q).2 (n + 1)), ?_⟩
      apply Multiplicative.toAdd.injective
      refine Prod.ext rfl (funext fun n => ?_)
      cases n
      · exact hc
      · rfl
    have ker : F.ker = zpowers h := by
      apply le_antisymm
      · intro q hq
        have e : f (Multiplicative.toAdd q) = 0 := congrArg Multiplicative.toAdd hq
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        have a0 : red ((Multiplicative.toAdd q).1 0) = 0 := congrFun e2 0
        have bb : (Multiplicative.toAdd q).2 = 0 := funext fun n => congrFun e2 (n + 1)
        have aa : ∀ n, (Multiplicative.toAdd q).1 (n + 1) = 0 := fun n => congrFun e1 n
        have c : ∀ d : ZMod 4, (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) d = 0 →
            d = 0 ∨ d = 2 := by decide
        rcases c _ a0 with d | d
        · have : q = 1 := by
            apply Multiplicative.toAdd.injective
            refine Prod.ext (funext fun n => ?_) bb
            cases n
            · exact d
            · exact aa _
          rw [this]; exact one_mem _
        · have : q = h := by
            apply Multiplicative.toAdd.injective
            refine Prod.ext (funext fun n => ?_) bb
            cases n
            · rw [d]; simp [h, z]
            · rw [aa]; simp [h, z]
          rw [this]; exact mem_zpowers h
      · rw [zpowers_le]
        apply Multiplicative.toAdd.injective
        refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
        · show z.1 (n + 1) = 0
          simp [z]
        · cases n
          · show red (z.1 0) = 0
            simp [z, red2]
          · rfl
    have eQ : Multiplicative G' ⧸ zpowers h ≃* Multiplicative G' :=
      (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective F surj)
    -- the group absorbs one more factor of order two
    let e2 : zpowers h ≃* C 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : IsCyclic (zpowers h) := inferInstance
      exact mulEquivOfCyclicCardEq (by rw [card_order2 h h2 h1]; simp)
    let g : C 2 × Multiplicative G' ≃* Multiplicative G' :=
      { toFun := fun p => Multiplicative.ofAdd
          ((Multiplicative.toAdd p.2).1,
            fun n => Nat.casesOn n (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2).2)
        invFun := fun q => (Multiplicative.ofAdd ((Multiplicative.toAdd q).2 0),
          Multiplicative.ofAdd ((Multiplicative.toAdd q).1,
            fun n => (Multiplicative.toAdd q).2 (n + 1)))
        left_inv := fun p => rfl
        right_inv := fun q => by
          apply Multiplicative.toAdd.injective
          refine Prod.ext rfl (funext fun n => ?_)
          cases n <;> rfl
        map_mul' := fun a b => by
          apply Multiplicative.toAdd.injective
          refine Prod.ext rfl (funext fun n => ?_)
          cases n <;> rfl }
    exact ⟨(MulEquiv.prodCongr e2 eQ |>.trans g).symm⟩

/-- grp.products.false-quotient-recovers-product.witness, with the remark on infinite groups. -/
theorem quotientRecovers_all :
    type_of% @quotientRecovers ∧ type_of% @quotientInfinite :=
  ⟨@quotientRecovers, @quotientInfinite⟩

end Arche.Lessons.Sol.L4.B44
