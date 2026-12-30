import Mathlib

/-!
Worked solutions of exercises on Cauchy's theorem (batch B03).
-/

namespace Arche.Lessons.Sol.L3.B03

open Equiv

/-- x.grp.actions.cauchy.08.solution -/
theorem cauchy08 :
    -- the steps other than (5) are correct
    (∀ (G : Type*) [CommGroup G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G → ∀ x : G, x ≠ 1 →
      (p ∣ orderOf x → orderOf (x ^ (orderOf x / p)) = p) ∧
      (Subgroup.zpowers x).Normal ∧
      (¬ p ∣ orderOf x →
        Nat.card (G ⧸ Subgroup.zpowers x) = Nat.card G / orderOf x ∧
        p ∣ Nat.card G / orderOf x) ∧
      (∀ a b : G ⧸ Subgroup.zpowers x, a * b = b * a) ∧
      Nat.card (G ⧸ Subgroup.zpowers x) < Nat.card G ∧
      (∀ y : G, orderOf (y : G ⧸ Subgroup.zpowers x) = p →
        y ^ p ∈ Subgroup.zpowers x ∧ y ≠ 1 ∧ (y ^ p = 1 → orderOf y = p) ∧
        (y ^ p ≠ 1 → orderOf y ≠ p) ∧
        -- the repair
        p ∣ orderOf y ∧ orderOf (y ^ (orderOf y / p)) = p)) ∧
    -- the example in which step (5) fails
    (∃ g : Multiplicative (ZMod 6),
      Subgroup.zpowers g = ⊤ ∧ Nat.card (Multiplicative (ZMod 6)) = 6 ∧
      g ^ 2 ≠ 1 ∧ orderOf (g ^ 2) = 3 ∧ Nat.Coprime 3 2 ∧
      (Subgroup.zpowers (g ^ 2) : Set (Multiplicative (ZMod 6))) = {1, g ^ 2, g ^ 4} ∧
      Nat.card (Multiplicative (ZMod 6) ⧸ Subgroup.zpowers (g ^ 2)) = 2 ∧
      orderOf (g : Multiplicative (ZMod 6) ⧸ Subgroup.zpowers (g ^ 2)) = 2 ∧
      g ^ 2 ≠ 1 ∧ orderOf g = 6 ∧ orderOf (g ^ (6 / 2)) = 2) := by
  constructor
  · intro G _ _ p hp hdvd x hx
    have : Fact p.Prime := ⟨hp⟩
    have hx0 : 0 < orderOf x := orderOf_pos x
    have key : ∀ z : G, p ∣ orderOf z → orderOf (z ^ (orderOf z / p)) = p := by
      intro z hz
      exact orderOf_pow_orderOf_div (orderOf_pos z).ne' hz
    have hcard : Nat.card (G ⧸ Subgroup.zpowers x) * orderOf x = Nat.card G := by
      rw [← Nat.card_zpowers x]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers x)).symm
    have hq : Nat.card (G ⧸ Subgroup.zpowers x) = Nat.card G / orderOf x := by
      rw [← hcard, Nat.mul_div_cancel _ hx0]
    refine ⟨key x, inferInstance, ?_, mul_comm, ?_, ?_⟩
    · intro hn
      refine ⟨hq, ?_⟩
      rw [← hq]
      rw [← hcard] at hdvd
      exact (hp.dvd_mul.1 hdvd).resolve_right hn
    · have h1 : 1 < orderOf x := by
        have : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.1 h)
        omega
      have h2 : 0 < Nat.card (G ⧸ Subgroup.zpowers x) := Nat.card_pos
      rw [← hcard]
      exact lt_mul_of_one_lt_right h2 h1
    · intro y hy
      have hmem : y ^ p ∈ Subgroup.zpowers x := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hy]
        exact pow_orderOf_eq_one _
      have hy1 : y ≠ 1 := by
        rintro rfl
        rw [QuotientGroup.mk_one, orderOf_one] at hy
        exact hp.ne_one hy.symm
      have hpd : p ∣ orderOf y := by
        rw [← hy]
        exact orderOf_map_dvd (QuotientGroup.mk' (Subgroup.zpowers x)) y
      refine ⟨hmem, hy1, fun h => orderOf_eq_prime h hy1, fun h h' => h ?_, hpd, key y hpd⟩
      rw [← h']
      exact pow_orderOf_eq_one y
  · set g : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1 with hg
    have hog : orderOf g = 6 := by
      rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have ho2 : orderOf (g ^ 2) = 3 := by
      rw [orderOf_pow, hog]
      decide
    have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hog, hcard]
    have hne : g ^ 2 ≠ 1 := by decide
    have hq : Nat.card (Multiplicative (ZMod 6) ⧸ Subgroup.zpowers (g ^ 2)) = 2 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (g ^ 2))
      rw [Nat.card_zpowers, ho2, hcard] at this
      omega
    have hgn : (g : Multiplicative (ZMod 6) ⧸ Subgroup.zpowers (g ^ 2)) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff]
      intro h
      have h3 : orderOf g ∣ Nat.card (Subgroup.zpowers (g ^ 2)) :=
        Subgroup.orderOf_dvd_natCard _ h
      rw [Nat.card_zpowers, ho2, hog] at h3
      omega
    have hgo : orderOf (g : Multiplicative (ZMod 6) ⧸ Subgroup.zpowers (g ^ 2)) = 2 := by
      apply orderOf_eq_prime _ hgn
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    refine ⟨g, htop, hcard, hne, ho2, by decide, ?_, hq, hgo, hne, hog, ?_⟩
    · ext z
      constructor
      · intro hz
        have hz3 : z ^ 3 = 1 := by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
          have h1 : (g ^ 2) ^ 3 = 1 := by
            have := pow_orderOf_eq_one (g ^ 2)
            rwa [ho2] at this
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
        have : ∀ w : Multiplicative (ZMod 6), w ^ 3 = 1 → w = 1 ∨ w = g ^ 2 ∨ w = g ^ 4 := by
          rw [hg]; decide
        simpa using this z hz3
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
        · rw [show g ^ 4 = (g ^ 2) ^ 2 by rw [← pow_mul]]
          exact pow_mem (Subgroup.mem_zpowers _) 2
    · rw [show 6 / 2 = 3 from rfl, orderOf_pow, hog]
      decide

/-- x.grp.actions.cauchy.09.solution -/
theorem cauchy09 :
    -- (a) and (b) are false
    (∃ (N : Subgroup (Multiplicative (ZMod 4))) (_ : N.Normal) (x : Multiplicative (ZMod 4)),
      Nat.Prime 2 ∧ orderOf (x : Multiplicative (ZMod 4) ⧸ N) = 2 ∧ orderOf x ≠ 2 ∧
      ∀ y : Multiplicative (ZMod 4),
        (y : Multiplicative (ZMod 4) ⧸ N) = (x : Multiplicative (ZMod 4) ⧸ N) → orderOf y = 4) ∧
    -- (c) and (d) are true
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G) (p : ℕ), p.Prime →
      orderOf (x : G ⧸ N) = p →
      p ∣ orderOf x ∧ orderOf (x ^ (orderOf x / p)) = p ∧ ∃ z : G, orderOf z = p) := by
  constructor
  · set g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1 with hg
    have hog : orderOf g = 4 := by
      rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have ho2 : orderOf (g ^ 2) = 2 := by
      rw [orderOf_pow, hog]
      decide
    have hN : ∀ z ∈ Subgroup.zpowers (g ^ 2), z = 1 ∨ z = g ^ 2 := by
      intro z hz
      have hz2 : z ^ 2 = 1 := by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
        have h1 : (g ^ 2) ^ 2 = 1 := by
          have := pow_orderOf_eq_one (g ^ 2)
          rwa [ho2] at this
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
      have : ∀ w : Multiplicative (ZMod 4), w ^ 2 = 1 → w = 1 ∨ w = g ^ 2 := by
        rw [hg]; decide
      exact this z hz2
    have hgn : (g : Multiplicative (ZMod 4) ⧸ Subgroup.zpowers (g ^ 2)) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff]
      intro h
      have : g ≠ 1 ∧ g ≠ g ^ 2 := by rw [hg]; decide
      rcases hN g h with h | h
      · exact this.1 h
      · exact this.2 h
    refine ⟨Subgroup.zpowers (g ^ 2), inferInstance, g, Nat.prime_two, ?_, by omega, ?_⟩
    · apply orderOf_eq_prime _ hgn
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    · intro y hy
      have h := QuotientGroup.eq.1 hy.symm
      have hy' : y = g ∨ y = g * g ^ 2 := by
        rcases hN _ h with h | h
        · left; exact (inv_mul_eq_one.1 h).symm
        · right; rw [← h, mul_inv_cancel_left]
      rcases hy' with rfl | rfl
      · exact hog
      · rw [← pow_succ', orderOf_pow, hog]
        decide
  · intro G _ _ N _ x p hp hx
    have : Fact p.Prime := ⟨hp⟩
    have hpd : p ∣ orderOf x := by
      rw [← hx]
      exact orderOf_map_dvd (QuotientGroup.mk' N) x
    have h := orderOf_pow_orderOf_div (orderOf_pos x).ne' hpd
    exact ⟨hpd, h, _, h⟩

/-- x.grp.actions.cauchy.10.solution -/
theorem cauchy10 (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hd : p ∣ n.factorial) :
    Nat.card (Perm (Fin n)) = n.factorial ∧ p ≤ n ∧
    (∃ σ : Perm (Fin n), σ.IsCycle ∧ σ.supportFinset.card = p ∧ orderOf σ = p) ∧
    (∀ σ : Perm (Fin n), orderOf σ = p ↔ σ.cycleType ≠ 0 ∧ ∀ c ∈ σ.cycleType, c = p) := by
  have hpn : p ≤ n := hp.dvd_factorial.1 hd
  have h2 := hp.two_le
  refine ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin], hpn, ?_, ?_⟩
  · have : NeZero n := ⟨by omega⟩
    set i : Fin n := ⟨p - 1, by omega⟩ with hi
    have hi0 : i ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [hi] at this
      omega
    have hc : i.cycleRange.IsCycle := Fin.isCycle_cycleRange hi0
    have ht : i.cycleRange.cycleType = {p} := by
      rw [Fin.cycleType_cycleRange hi0]
      congr 1
      simp [hi]
      omega
    have ho : orderOf i.cycleRange = p := by
      rw [← Perm.lcm_cycleType, ht]
      simp
    exact ⟨i.cycleRange, hc, hc.orderOf ▸ ho, ho⟩
  · intro σ
    rw [← Perm.lcm_cycleType]
    constructor
    · intro h
      constructor
      · intro h0
        rw [h0] at h
        simp at h
        omega
      · intro c hc
        have hcd : c ∣ p := h ▸ Multiset.dvd_lcm hc
        have := Perm.two_le_of_mem_cycleType hc
        rcases (Nat.dvd_prime hp).1 hcd with h1 | h1
        · omega
        · exact h1
    · rintro ⟨h0, h⟩
      apply Nat.dvd_antisymm
      · exact Multiset.lcm_dvd.2 fun c hc => (h c hc) ▸ dvd_rfl
      · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
        have := Multiset.dvd_lcm hc
        rwa [h c hc] at this

/-- x.grp.actions.cauchy.11.solution -/
theorem cauchy11 :
    -- (a) and the parity part of (b)
    (∀ (G : Type*) [Group G] [Finite G] (t : G), orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) →
      (∀ g : G, g * t = t * g) ∧ Even (Nat.card G)) ∧
    -- (b) the two groups of order 8
    (Nat.card (Multiplicative (ZMod 8)) = 8 ∧ Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ s : Multiplicative (ZMod 8), orderOf s = 2 ↔ s = Multiplicative.ofAdd 4) ∧
      (∀ s : QuaternionGroup 2, orderOf s = 2 ↔ s = QuaternionGroup.a 2) ∧
      IsEmpty (Multiplicative (ZMod 8) ≃* QuaternionGroup 2)) ∧
    -- (c) is false
    (Nat.card (Perm (Fin 3)) = 6 ∧ Even (Nat.card (Perm (Fin 3))) ∧
      Subgroup.center (Perm (Fin 3)) = ⊥ ∧
      {s : Perm (Fin 3) | orderOf s = 2}.ncard = 3 ∧
      ∀ s : Perm (Fin 3), orderOf s = 2 → s ∉ Subgroup.center (Perm (Fin 3))) := by
  have ord2 : ∀ {H : Type} [Group H] (s : H), orderOf s = 2 ↔ s ^ 2 = 1 ∧ s ≠ 1 := by
    intro H _ s
    exact orderOf_eq_prime_iff
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G _ _ t ht huniq
    constructor
    · intro g
      have h : orderOf (g * t * g⁻¹) = 2 := by
        rw [← ht]
        exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t
      exact mul_inv_eq_iff_eq_mul.1 (huniq _ h)
    · rw [even_iff_two_dvd, ← ht]
      exact orderOf_dvd_natCard t
  · rw [Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · intro s
    rw [ord2]
    revert s
    decide
  · intro s
    rw [ord2]
    revert s
    decide
  · refine ⟨fun e => ?_⟩
    have h : ∀ a b : QuaternionGroup 2, a * b = b * a := by
      intro a b
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      rw [← map_mul, ← map_mul, mul_comm]
    have := h (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
    revert this
    decide
  · have hc : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have hz : Subgroup.center (Perm (Fin 3)) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      rw [Subgroup.mem_center_iff] at hz
      revert hz
      revert z
      decide
    refine ⟨hc, by rw [hc]; decide, hz, ?_, ?_⟩
    · have : {s : Perm (Fin 3) | orderOf s = 2} =
          ((Finset.univ.filter fun s : Perm (Fin 3) => s ^ 2 = 1 ∧ s ≠ 1) : Set (Perm (Fin 3))) := by
        ext s
        simp [ord2]
      rw [this, Set.ncard_coe_finset]
      decide
    · intro s hs h
      rw [hz, Subgroup.mem_bot] at h
      rw [h, orderOf_one] at hs
      omega

/-- x.grp.actions.cauchy.13.solution -/
theorem cauchy13 :
    (∀ (G : Type*) [Group G] [Fintype G],
      (Finset.univ.lcm fun g : G => orderOf g) ∣ Nat.card G ∧
      ∀ p : ℕ, p.Prime → (p ∣ (Finset.univ.lcm fun g : G => orderOf g) ↔ p ∣ Nat.card G)) ∧
    -- the Klein four-group
    (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
      (Finset.univ.lcm fun g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) => orderOf g) = 2) ∧
    -- the alternating group on four letters
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
      (∃ g : alternatingGroup (Fin 4), orderOf g = 2) ∧
      (∃ g : alternatingGroup (Fin 4), orderOf g = 3) ∧
      (Finset.univ.lcm fun g : alternatingGroup (Fin 4) => orderOf g) = 6) := by
  have main : ∀ (G : Type) [Group G] [Fintype G],
      (Finset.univ.lcm fun g : G => orderOf g) ∣ Nat.card G := by
    intro G _ _
    exact Finset.lcm_dvd fun g _ => orderOf_dvd_natCard g
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _
    have h : (Finset.univ.lcm fun g : G => orderOf g) ∣ Nat.card G :=
      Finset.lcm_dvd fun g _ => orderOf_dvd_natCard g
    refine ⟨h, fun p hp => ⟨fun hd => hd.trans h, fun hd => ?_⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    rw [← hx]
    exact Finset.dvd_lcm (f := fun g : G => orderOf g) (Finset.mem_univ x)
  · refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_⟩
    apply Nat.dvd_antisymm
    · refine Finset.lcm_dvd fun g _ => orderOf_dvd_of_pow_eq_one ?_
      revert g
      decide
    · have h : orderOf ((Multiplicative.ofAdd 1, 1) :
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      calc 2 = _ := h.symm
        _ ∣ _ := Finset.dvd_lcm (f := fun g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
          orderOf g) (Finset.mem_univ _)
  · have hall : ∀ g : alternatingGroup (Fin 4), g = 1 ∨ (g ^ 2 = 1 ∧ g ≠ 1) ∨
        (g ^ 3 = 1 ∧ g ≠ 1) := by decide
    have ho : ∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
      intro g
      rcases hall g with h | ⟨h, h1⟩ | ⟨h, h1⟩
      · left; rw [h, orderOf_one]
      · right; left; exact orderOf_eq_prime h h1
      · right; right; exact orderOf_eq_prime h h1
    have e2 : ∃ g : alternatingGroup (Fin 4), orderOf g = 2 := by
      have : ∃ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∧ g ≠ 1 := by decide
      obtain ⟨g, h, h1⟩ := this
      exact ⟨g, orderOf_eq_prime h h1⟩
    have e3 : ∃ g : alternatingGroup (Fin 4), orderOf g = 3 := by
      have : ∃ g : alternatingGroup (Fin 4), g ^ 3 = 1 ∧ g ≠ 1 := by decide
      obtain ⟨g, h, h1⟩ := this
      exact ⟨g, orderOf_eq_prime h h1⟩
    refine ⟨?_, ho, e2, e3, ?_⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · apply Nat.dvd_antisymm
      · refine Finset.lcm_dvd fun g _ => ?_
        rcases ho g with h | h | h <;> rw [h] <;> decide
      · obtain ⟨a, ha⟩ := e2
        obtain ⟨b, hb⟩ := e3
        have h2 := Finset.dvd_lcm (f := fun g : alternatingGroup (Fin 4) => orderOf g)
          (Finset.mem_univ a)
        have h3 := Finset.dvd_lcm (f := fun g : alternatingGroup (Fin 4) => orderOf g)
          (Finset.mem_univ b)
        rw [ha] at h2
        rw [hb] at h3
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3

/-- x.grp.actions.cauchy.14.solution -/
theorem cauchy14 (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    (Function.Bijective (fun x : G => x ^ p) ↔ ¬ p ∣ Nat.card G) ∧
    (¬ p ∣ Nat.card G → ∃ u v : ℤ, u * p + v * Nat.card G = 1) ∧
    (∀ u v : ℤ, u * p + v * Nat.card G = 1 → ∀ x : G, (x ^ u) ^ p = x ∧ (x ^ p) ^ u = x) := by
  have bez : ¬ p ∣ Nat.card G → ∃ u v : ℤ, u * p + v * Nat.card G = 1 := by
    intro h
    have hc : Nat.Coprime p (Nat.card G) := (Nat.Prime.coprime_iff_not_dvd hp).2 h
    obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 hc)
    exact ⟨u, v, huv⟩
  have inv : ∀ u v : ℤ, u * p + v * Nat.card G = 1 →
      ∀ x : G, (x ^ u) ^ p = x ∧ (x ^ p) ^ u = x := by
    intro u v h x
    have key : x ^ (u * p) = x := by
      conv_rhs => rw [← zpow_one x, ← h]
      rw [zpow_add, mul_comm v, zpow_mul x (Nat.card G : ℤ), zpow_natCast, pow_card_eq_one',
        one_zpow, mul_one]
    constructor
    · rw [← zpow_natCast, ← zpow_mul]; exact key
    · rw [← zpow_natCast, ← zpow_mul, mul_comm]; exact key
  refine ⟨⟨fun hb hd => ?_, fun h => ?_⟩, bez, inv⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 : a ^ p = 1 ^ p := by
      rw [one_pow, ← ha]; exact pow_orderOf_eq_one a
    have h2 : a = 1 := hb.1 h1
    rw [h2, orderOf_one] at ha
    exact hp.ne_one ha.symm
  · obtain ⟨u, v, huv⟩ := bez h
    exact Function.bijective_iff_has_inverse.2
      ⟨fun x => x ^ u, fun x => (inv u v huv x).2, fun x => (inv u v huv x).1⟩

/-- x.grp.actions.cauchy.15.solution -/
theorem cauchy15 :
    (Nat.card (Perm (Fin 3)) = 6 ∧ Nat.card (Perm (Fin 3)) = 2 * 3 ∧
      (∀ g : Perm (Fin 3), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
      (∀ g : Perm (Fin 3), orderOf g ≠ 2 * 3) ∧
      (∃ a : Perm (Fin 3), orderOf a = 2) ∧ (∃ b : Perm (Fin 3), orderOf b = 3) ∧
      (∀ a b : Perm (Fin 3), orderOf a = 2 → orderOf b = 3 → a * b ≠ b * a)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p q : ℕ), p.Prime → q.Prime → p ≠ q →
      p ∣ Nat.card G → q ∣ Nat.card G → p * q ∣ Nat.card G ∧ 6 ≤ p * q ∧ 6 ≤ Nat.card G) := by
  have hall : ∀ g : Perm (Fin 3), g = 1 ∨ (g ^ 2 = 1 ∧ g ≠ 1) ∨ (g ^ 3 = 1 ∧ g ≠ 1) := by decide
  have ho : ∀ g : Perm (Fin 3), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
    intro g
    rcases hall g with h | ⟨h, h1⟩ | ⟨h, h1⟩
    · left; rw [h, orderOf_one]
    · right; left; exact orderOf_eq_prime h h1
    · right; right; exact orderOf_eq_prime h h1
  have hc : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨hc, hc, ho, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g
    rcases ho g with h | h | h <;> omega
  · have : ∃ g : Perm (Fin 3), g ^ 2 = 1 ∧ g ≠ 1 := by decide
    obtain ⟨g, h, h1⟩ := this
    exact ⟨g, orderOf_eq_prime h h1⟩
  · have : ∃ g : Perm (Fin 3), g ^ 3 = 1 ∧ g ≠ 1 := by decide
    obtain ⟨g, h, h1⟩ := this
    exact ⟨g, orderOf_eq_prime h h1⟩
  · intro a b ha hb
    have h : ∀ a b : Perm (Fin 3), a ^ 2 = 1 → a ≠ 1 → b ^ 3 = 1 → b ≠ 1 → a * b ≠ b * a := by
      decide
    obtain ⟨a2, a1⟩ := orderOf_eq_prime_iff.1 ha
    obtain ⟨b3, b1⟩ := orderOf_eq_prime_iff.1 hb
    exact h a b a2 a1 b3 b1
  · intro G _ _ p q hp hq hpq hpd hqd
    have hd : p * q ∣ Nat.card G :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpd hqd
    have h6 : 6 ≤ p * q := by
      have h1 := hp.two_le
      have h2 := hq.two_le
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · exact Nat.mul_le_mul h1 (show 3 ≤ q by omega)
      · exact Nat.mul_le_mul (show 3 ≤ p by omega) h2
    exact ⟨hd, h6, h6.trans (Nat.le_of_dvd Nat.card_pos hd)⟩

/-- x.grp.actions.cauchy.17.solution -/
theorem cauchy17 (G : Type*) [Group G] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hG : Nat.card G = 2 * p) :
    (∃! H : Subgroup G, Nat.card H = p) ∧ {g : G | orderOf g = p}.ncard = p - 1 ∧
    (IsCyclic G ∨ {g : G | orderOf g = 2}.ncard = p) ∧
    (IsCyclic G → {g : G | orderOf g = 2}.ncard = 1) ∧
    Odd {g : G | orderOf g = 2}.ncard := by
  have h2 := hp.two_le
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG]; exact dvd_mul_left _ _)
  set H := Subgroup.zpowers a with hH
  have hHc : Nat.card H = p := by rw [hH, Nat.card_zpowers, ha]
  have hind : H.index = 2 := by
    have := H.card_mul_index
    rw [hHc, hG, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hmem : ∀ y : G, orderOf y = p → y ∈ H := by
    intro y hy
    have hsq : y ^ 2 ∈ H := Subgroup.sq_mem_of_index_two hind y
    obtain ⟨k, hk⟩ := hodd
    have : y = (y ^ 2) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = p + 1 by omega, pow_succ, ← hy, pow_orderOf_eq_one,
        one_mul]
    rw [this]
    exact pow_mem hsq _
  have hordH : ∀ y ∈ H, y = 1 ∨ orderOf y = p := by
    intro y hy
    have hd : orderOf y ∣ p := hHc ▸ Subgroup.orderOf_dvd_natCard H hy
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact Or.inl (orderOf_eq_one_iff.1 h)
    · exact Or.inr h
  have hsetp : {g : G | orderOf g = p} = (H : Set G) \ {1} := by
    ext y
    constructor
    · intro hy
      refine ⟨hmem y hy, ?_⟩
      intro h1
      rw [Set.mem_singleton_iff] at h1
      rw [Set.mem_ofPred_eq, h1, orderOf_one] at hy
      omega
    · rintro ⟨hy, h1⟩
      exact (hordH y hy).resolve_left h1
  have hHn : (H : Set G).ncard = p := by
    rw [← Nat.card_coe_set_eq]; exact hHc
  have hcountp : {g : G | orderOf g = p}.ncard = p - 1 := by
    rw [hsetp, Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (H : Set G) from one_mem H), hHn]
  have huniq : ∃! K : Subgroup G, Nat.card K = p := by
    refine ⟨H, hHc, fun K hK => ?_⟩
    refine Subgroup.eq_of_le_of_card_ge (fun y hy => ?_) (by rw [hHc, hK])
    have hd : orderOf y ∣ p := hK ▸ Subgroup.orderOf_dvd_natCard K hy
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · rw [orderOf_eq_one_iff.1 h]; exact one_mem _
    · exact hmem y h
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hnc : ¬ IsCyclic G → {g : G | orderOf g = 2}.ncard = p := by
    intro hnc
    have hset : {g : G | orderOf g = 2} = (H : Set G)ᶜ := by
      ext y
      constructor
      · intro hy h
        rcases hordH y h with h1 | h1
        · rw [Set.mem_ofPred_eq, h1, orderOf_one] at hy
          omega
        · exact hp2 (h1.symm.trans hy)
      · intro hy
        have hd : orderOf y ∣ 2 * p := hG ▸ orderOf_dvd_natCard y
        have hnp : orderOf y ≠ p := fun h => hy (hmem y h)
        have hn1 : orderOf y ≠ 1 := fun h =>
          hy (by rw [orderOf_eq_one_iff.1 h]; exact one_mem H)
        have hn2p : orderOf y ≠ 2 * p := fun h =>
          hnc (isCyclic_of_orderOf_eq_card y (h.trans hG.symm))
        obtain ⟨d1, d2, h1, h2', h⟩ := Nat.dvd_mul.1 hd
        rcases (Nat.dvd_prime Nat.prime_two).1 h1 with rfl | rfl <;>
          rcases (Nat.dvd_prime hp).1 h2' with e | e <;> subst e
        · exact absurd h.symm (by simpa using hn1)
        · exact absurd (h.symm.trans (one_mul _)) hnp
        · exact h.symm.trans (mul_one 2)
        · exact absurd h.symm hn2p
    have := Set.ncard_add_ncard_compl (H : Set G)
    rw [hHn, hG, ← hset] at this
    omega
  have hcyc : IsCyclic G → {g : G | orderOf g = 2}.ncard = 1 := by
    intro _
    have : Fintype G := Fintype.ofFinite G
    classical
    have h := IsCyclic.card_orderOf_eq_totient (α := G) (d := 2)
      (by rw [← Nat.card_eq_fintype_card, hG]; exact dvd_mul_right _ _)
    rw [Nat.totient_two] at h
    rw [← h, ← Set.ncard_coe_finset]
    simp
  refine ⟨huniq, hcountp, ?_, hcyc, ?_⟩
  · by_cases hc : IsCyclic G
    · exact Or.inl hc
    · exact Or.inr (hnc hc)
  · by_cases hc : IsCyclic G
    · rw [hcyc hc]; exact odd_one
    · rw [hnc hc]; exact hodd

end Arche.Lessons.Sol.L3.B03
