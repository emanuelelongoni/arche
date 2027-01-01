import Mathlib

/-!
# Worked solutions: subgroups, and subgroups of cyclic groups (foundations)
-/

namespace Arche.Lessons.Sol.L1.B28

open Subgroup
open scoped Pointwise

/-! ## Subgroups of cyclic groups -/

/-- Atom `x.grp.foundations.subgroups-of-cyclic.10.solution`. -/
theorem iso_fixes_subgroups {G : Type*} [Group G] [IsCyclic G] (f : G ≃* G) (H : Subgroup G) :
    H.map f.toMonoidHom = H := by
  have key : ∀ (e : G ≃* G), ∀ x ∈ H, e x ∈ H := by
    intro e x hx
    obtain ⟨k, hk⟩ := MonoidHom.map_cyclic e.toMonoidHom
    have h : e x = x ^ k := hk x
    rw [h]; exact H.zpow_mem hx k
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact key f x hx
  · intro hy
    exact ⟨f.symm y, key f.symm y hy, by simp⟩

/-- Atom `x.grp.foundations.subgroups-of-cyclic.11.solution`. -/
theorem coprime_subgroups_of_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (A B : Subgroup G) (r s : ℕ) (hr : Nat.card A = r) (hs : Nat.card B = s)
    (h : Nat.Coprime r s) :
    A ⊓ B = ⊥ ∧ Nat.card (A ⊔ B : Subgroup G) = r * s ∧
      ∀ x ∈ A ⊔ B, ∃! p : A × B, x = (p.1 : G) * (p.2 : G) := by
  let _ : CommGroup G := IsCyclic.commGroup
  have hbot : A ⊓ B = ⊥ := by
    have h1 : Nat.card (A ⊓ B : Subgroup G) ∣ r := hr ▸ card_dvd_of_le inf_le_left
    have h2 : Nat.card (A ⊓ B : Subgroup G) ∣ s := hs ▸ card_dvd_of_le inf_le_right
    exact eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes h h1 h2)
  have inj : ∀ p q : A × B, (p.1 : G) * p.2 = (q.1 : G) * q.2 → p = q := by
    intro p q hpq
    have e : (q.1 : G)⁻¹ * p.1 = q.2 * (p.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hpq, mul_inv_cancel_right]
    have m : (q.1 : G)⁻¹ * p.1 ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem q.1.2) p.1.2, ?_⟩
      rw [e]; exact B.mul_mem q.2.2 (B.inv_mem p.2.2)
    rw [hbot, mem_bot] at m
    have h1 : p.1 = q.1 := Subtype.ext (inv_mul_eq_one.mp m).symm
    rw [m] at e
    have h2 : p.2 = q.2 := Subtype.ext (mul_inv_eq_one.mp e.symm).symm
    exact Prod.ext h1 h2
  let φ : A × B → (A ⊔ B : Subgroup G) := fun p =>
    ⟨(p.1 : G) * p.2, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
  have bij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      exact inj p q (congrArg Subtype.val hpq)
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  refine ⟨hbot, ?_, ?_⟩
  · rw [← Nat.card_eq_of_bijective φ bij, Nat.card_prod, hr, hs]
  · intro x hx
    obtain ⟨p, hp⟩ := bij.2 ⟨x, hx⟩
    have hp' : (p.1 : G) * p.2 = x := congrArg Subtype.val hp
    exact ⟨p, hp'.symm, fun q hq => inj q p (hq.symm.trans hp'.symm)⟩

/-- Atom `x.grp.foundations.subgroups-of-cyclic.16.solution`. -/
theorem fg_chain_is_cyclic_prime_power {G : Type*} [Group G] [Group.FG G]
    (h : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have big : ∀ T : Finset G, ∃ x : G, ∀ y ∈ T, y ∈ zpowers x := by
    classical
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert a T _ ih =>
      obtain ⟨x, hx⟩ := ih
      rcases h (zpowers a) (zpowers x) with hle | hle
      · refine ⟨x, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hle (mem_zpowers y)
        · exact hx y hy
      · refine ⟨a, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact mem_zpowers y
        · exact hle (hx y hy)
  obtain ⟨x, hx⟩ := big hSf.toFinset
  have htop : zpowers x = ⊤ := by
    rw [eq_top_iff, ← hS, closure_le]
    exact fun y hy => hx y (hSf.mem_toFinset.mpr hy)
  have hcyc : IsCyclic G := ⟨⟨x, fun y => by
    have : y ∈ zpowers x := htop ▸ mem_top y
    exact this⟩⟩
  have hfin : orderOf x ≠ 0 := by
    intro h0
    have hinj : Function.Injective fun n : ℤ => x ^ n :=
      injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp h0)
    have no : ∀ a b : ℤ, zpowers (x ^ a) ≤ zpowers (x ^ b) → b ∣ a := by
      intro a b hab
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hab (mem_zpowers (x ^ a)))
      rw [← zpow_mul] at hm
      exact ⟨m, (hinj hm).symm⟩
    rcases h (zpowers (x ^ (2 : ℤ))) (zpowers (x ^ (3 : ℤ))) with hle | hle
    · have := no _ _ hle; omega
    · have := no _ _ hle; omega
  have hcard : Nat.card G = orderOf x := by
    rw [← Nat.card_zpowers, htop, card_top]
  refine ⟨hcyc, ?_⟩
  have hn : Nat.card G ≠ 0 := hcard ▸ hfin
  by_cases h1 : Nat.card G = 1
  · exact ⟨2, 0, Nat.prime_two, by simpa using h1⟩
  have hp := Nat.minFac_prime h1
  refine ⟨_, _, hp, Nat.eq_prime_pow_of_unique_prime_dvd hn (p := (Nat.card G).minFac) ?_⟩
  intro q hq hqd
  have ord : ∀ d : ℕ, d ∣ Nat.card G → d ≠ 0 → orderOf (x ^ (Nat.card G / d)) = d := by
    intro d hd _
    rw [hcard] at hd ⊢
    exact orderOf_pow_orderOf_div hfin hd
  have e1 := ord q hqd hq.ne_zero
  have e2 := ord _ (Nat.minFac_dvd (Nat.card G)) hp.ne_zero
  have dv : ∀ a b : G, zpowers a ≤ zpowers b → orderOf a ∣ orderOf b := by
    intro a b hab
    have := card_dvd_of_le hab
    rwa [Nat.card_zpowers, Nat.card_zpowers] at this
  rcases h (zpowers (x ^ (Nat.card G / q))) (zpowers (x ^ (Nat.card G / (Nat.card G).minFac)))
    with hle | hle
  · have := dv _ _ hle
    rw [e1, e2] at this
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp this
  · have := dv _ _ hle
    rw [e1, e2] at this
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp this).symm

/-! ### At most four subgroups -/

theorem cyclic_of_le_four {G : Type*} [Group G] (h : ENat.card (Subgroup G) ≤ 4) :
    IsCyclic G := by
  classical
  by_contra hc
  have np : ∀ g : G, zpowers g ≠ ⊤ := by
    intro g hg
    exact hc ⟨⟨g, fun y => by
      have : y ∈ zpowers g := hg ▸ mem_top y
      exact this⟩⟩
  have hfin : Finite (Subgroup G) := by
    by_contra hh
    rw [not_finite_iff_infinite] at hh
    rw [ENat.card_eq_top_of_infinite] at h
    exact absurd h (by decide)
  have := Fintype.ofFinite (Subgroup G)
  rw [ENat.card_eq_coe_fintype_card] at h
  have h4 : Fintype.card (Subgroup G) ≤ 4 := by exact_mod_cast h
  have ex : ∀ H : Subgroup G, H ≠ ⊤ → ∃ g, g ∉ H := by
    intro H hH
    by_contra hh
    push Not at hh
    exact hH (eq_top_iff.mpr fun g _ => hh g)
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := by
    have := np 1
    rwa [zpowers_one_eq_bot] at this
  obtain ⟨g1, hg1⟩ := ex ⊥ hbt
  obtain ⟨g2, hg2⟩ := ex _ (np g1)
  have two : ∃ g3, g3 ∉ zpowers g1 ∧ g3 ∉ zpowers g2 := by
    obtain ⟨a, ha⟩ := ex _ (np g2)
    by_cases ha1 : a ∈ zpowers g1
    · by_cases hb : g2 ∈ zpowers g1
      · exact absurd hb hg2
      by_cases hb2 : g2 ∈ zpowers g2
      · refine ⟨a * g2, fun hm => ?_, fun hm => ?_⟩
        · exact hb ((mul_mem_cancel_left ha1).mp hm)
        · exact ha ((mul_mem_cancel_right hb2).mp hm)
      · exact absurd (mem_zpowers g2) hb2
    · exact ⟨a, ha1, ha⟩
  obtain ⟨g3, h31, h32⟩ := two
  have nb : ∀ g : G, g ≠ 1 → (⊥ : Subgroup G) ≠ zpowers g := by
    intro g hg e
    exact hg (zpowers_eq_bot.mp e.symm)
  have n1 : g1 ≠ 1 := fun e => hg1 (e ▸ one_mem _)
  have n2 : g2 ≠ 1 := fun e => hg2 (e ▸ one_mem _)
  have n3 : g3 ≠ 1 := fun e => h31 (e ▸ one_mem _)
  have d12 : zpowers g1 ≠ zpowers g2 := fun e => hg2 (e ▸ mem_zpowers g2)
  have d13 : zpowers g1 ≠ zpowers g3 := fun e => h31 (e ▸ mem_zpowers g3)
  have d23 : zpowers g2 ≠ zpowers g3 := fun e => h32 (e ▸ mem_zpowers g3)
  have nd : [⊥, zpowers g1, zpowers g2, zpowers g3, (⊤ : Subgroup G)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨nb _ n1, nb _ n2, nb _ n3, hbt⟩, ⟨d12, d13, np _⟩, ⟨d23, np _⟩, np _⟩
  have := nd.length_le_card
  simp at this
  omega

theorem card_subgroups_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    ENat.card (Subgroup G) = ((Nat.card G).divisors.card : ℕ) := by
  let _ : CommGroup G := IsCyclic.commGroup
  have ker : ∀ d, d ∣ Nat.card G → Nat.card (powMonoidHom d : G →* G).ker = d := by
    intro d hd
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]
  have eqk : ∀ H : Subgroup G, H = (powMonoidHom (Nat.card H) : G →* G).ker := by
    intro H
    refine eq_of_le_of_card_ge (fun x hx => ?_) (ker _ (card_subgroup_dvd_card H)).le
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    have : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    exact congrArg Subtype.val this
  let φ : Subgroup G → (Nat.card G).divisors := fun H =>
    ⟨Nat.card H, Nat.mem_divisors.mpr ⟨card_subgroup_dvd_card H, Nat.card_pos.ne'⟩⟩
  have bij : Function.Bijective φ := by
    constructor
    · intro H K hHK
      have e : Nat.card H = Nat.card K := congrArg Subtype.val hHK
      rw [eqk H, eqk K, e]
    · rintro ⟨d, hd⟩
      exact ⟨_, Subtype.ext (ker d (Nat.mem_divisors.mp hd).1)⟩
  rw [ENat.card_congr (Equiv.ofBijective φ bij), ENat.card_eq_coe_fintype_card,
    Fintype.card_coe]

theorem infinite_cyclic_subgroups {G : Type*} [Group G] [Infinite G] [IsCyclic G] :
    Infinite (Subgroup G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h0 : ¬ IsOfFinOrder g := by
    intro hf
    have : (zpowers g : Set G).Finite := hf.finite_zpowers
    have e : (zpowers g : Set G) = Set.univ := Set.eq_univ_of_forall hg
    rw [e] at this
    exact Set.infinite_univ this
  have hinj : Function.Injective fun n : ℤ => g ^ n :=
    injective_zpow_iff_not_isOfFinOrder.mpr h0
  refine Infinite.of_injective (fun n : ℕ => zpowers (g ^ (n : ℤ))) fun a b hab => ?_
  have no : ∀ a b : ℤ, zpowers (g ^ a) ≤ zpowers (g ^ b) → b ∣ a := by
    intro a b hab
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hab (mem_zpowers (g ^ a)))
    rw [← zpow_mul] at hm
    exact ⟨m, (hinj hm).symm⟩
  have h1 := no _ _ (le_of_eq hab)
  have h2 := no _ _ (ge_of_eq hab)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h2) (Int.natCast_dvd_natCast.mp h1)

theorem divisor_count (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.card = 1 ↔ n = 1) ∧
    (n.divisors.card = 2 ↔ n.Prime) ∧
    (n.divisors.card = 3 ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) ∧
    (n.divisors.card = 4 ↔
      (∃ p : ℕ, p.Prime ∧ n = p ^ 3) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) := by
  have hc := Nat.card_divisors hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  have pos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    have := Nat.mem_primeFactors.mp hp
    exact this.1.factorization_pos_of_dvd hn this.2.1
  have pow1 : ∀ p k : ℕ, p.Prime → (p ^ k).divisors.card = k + 1 := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have shape : n.divisors.card ≤ 4 → n = 1 ∨
      (∃ p k, p.Prime ∧ n = p ^ k ∧ n.divisors.card = k + 1) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q ∧ n.divisors.card = 4) := by
    intro h4
    have two : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
      rw [hc]
      exact Finset.pow_card_le_prod _ _ _ fun p hp => by have := pos p hp; omega
    have le2 : n.primeFactors.card ≤ 2 := by
      by_contra hh
      have : 2 ^ 3 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h0
    · have e : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [e] at hprod
      exact Or.inl (by simpa using hprod.symm)
    rcases Nat.lt_or_ge n.primeFactors.card 2 with h1 | h1
    · obtain ⟨p, e⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (e ▸ Finset.mem_singleton_self p)
      refine Or.inr (Or.inl ⟨p, n.factorization p, hp, ?_, ?_⟩)
      · rw [e, Finset.prod_singleton] at hprod; exact hprod.symm
      · rw [hc, e, Finset.prod_singleton]
    · obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.mp (by omega : n.primeFactors.card = 2)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (e ▸ by simp : p ∈ n.primeFactors)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (e ▸ by simp : q ∈ n.primeFactors)
      have a := pos p (e ▸ by simp)
      have b := pos q (e ▸ by simp)
      rw [e, Finset.prod_pair hpq] at hc hprod
      have ha : n.factorization p = 1 := by
        by_contra hh
        have : 3 * 2 ≤ (n.factorization p + 1) * (n.factorization q + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hb : n.factorization q = 1 := by
        by_contra hh
        have : 2 * 3 ≤ (n.factorization p + 1) * (n.factorization q + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [ha, hb] at hc hprod
      exact Or.inr (Or.inr ⟨p, q, hp, hq, hpq, by simpa using hprod.symm, by omega⟩)
  have semi : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (p * q).divisors.card = 4 := by
    intro p q hp hq hpq
    have cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have a := pow1 p 1 hp
    have b := pow1 q 1 hq
    rw [pow_one] at a b
    rw [Nat.Coprime.card_divisors_mul cop, a, b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      rcases shape (by omega) with h1 | ⟨p, k, _, e, hk⟩ | ⟨_, _, _, _, _, _, hk⟩
      · exact h1
      · have : k = 0 := by omega
        rw [e, this, pow_zero]
      · omega
    · rintro rfl; rfl
  · constructor
    · intro h
      rcases shape (by omega) with h1 | ⟨p, k, hp, e, hk⟩ | ⟨_, _, _, _, _, _, hk⟩
      · subst h1; simp at h
      · have : k = 1 := by omega
        rw [e, this, pow_one]; exact hp
      · omega
    · intro hp
      have := pow1 n 1 hp
      rwa [pow_one] at this
  · constructor
    · intro h
      rcases shape (by omega) with h1 | ⟨p, k, hp, e, hk⟩ | ⟨_, _, _, _, _, _, hk⟩
      · subst h1; simp at h
      · have : k = 2 := by omega
        exact ⟨p, hp, this ▸ e⟩
      · omega
    · rintro ⟨p, hp, rfl⟩
      exact pow1 p 2 hp
  · constructor
    · intro h
      rcases shape (by omega) with h1 | ⟨p, k, hp, e, hk⟩ | ⟨p, q, hp, hq, hpq, e, _⟩
      · subst h1; simp at h
      · have : k = 3 := by omega
        exact Or.inl ⟨p, hp, this ▸ e⟩
      · exact Or.inr ⟨p, q, hp, hq, hpq, e⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩)
      · exact pow1 p 3 hp
      · exact semi p q hp hq hpq

theorem count_iff (G : Type*) [Group G] (k : ℕ) (hk : k ≤ 4) :
    ENat.card (Subgroup G) = k ↔
      IsCyclic G ∧ Finite G ∧ (Nat.card G).divisors.card = k := by
  constructor
  · intro h
    have hc : IsCyclic G := cyclic_of_le_four (h ▸ by exact_mod_cast hk)
    have hf : Finite G := by
      by_contra hh
      rw [not_finite_iff_infinite] at hh
      have := infinite_cyclic_subgroups (G := G)
      rw [ENat.card_eq_top_of_infinite] at h
      exact ENat.natCast_ne_top k h.symm
    rw [card_subgroups_cyclic] at h
    exact ⟨hc, hf, by exact_mod_cast h⟩
  · rintro ⟨_, _, h⟩
    rw [card_subgroups_cyclic, h]

/-! ### Subgroups of a small group as closed finite sets -/

def Closed {G : Type*} [Mul G] [One G] (s : Finset G) : Prop :=
  1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

instance {G : Type*} [Mul G] [One G] [DecidableEq G] (s : Finset G) : Decidable (Closed s) := by
  unfold Closed; infer_instance

theorem exists_iff_closed {G : Type*} [Group G] [Finite G] (s : Finset G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ Closed s := by
  constructor
  · rintro ⟨H, hH⟩
    have m : ∀ x, x ∈ H ↔ x ∈ s := fun x => by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]
    exact ⟨(m _).mp H.one_mem, fun a ha b hb => (m _).mp (H.mul_mem ((m a).mpr ha) ((m b).mpr hb))⟩
  · rintro ⟨h1, hm⟩
    let M : Submonoid G := ⟨⟨(s : Set G), fun ha hb => hm _ ha _ hb⟩, h1⟩
    refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, rfl⟩
    have hp : x⁻¹ ∈ Submonoid.powers x :=
      (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr (inv_mem (mem_zpowers x))
    exact (Submonoid.powers_le.mpr (show x ∈ M from hx)) hp

theorem enat_card_subgroup {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ENat.card (Subgroup G) =
      ((Finset.univ.filter fun s : Finset G => Closed s).card : ℕ) := by
  classical
  let φ : Subgroup G → (Finset.univ.filter fun s : Finset G => Closed s) := fun H =>
    ⟨(H : Set G).toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (exists_iff_closed _).mp ⟨H, by simp⟩⟩⟩
  have bij : Function.Bijective φ := by
    constructor
    · intro H K h
      have := congrArg (fun t => ((t.1 : Finset G) : Set G)) h
      simp only [φ, Set.coe_toFinset] at this
      exact SetLike.coe_injective this
    · rintro ⟨s, hs⟩
      obtain ⟨H, hH⟩ := (exists_iff_closed s).mpr (Finset.mem_filter.mp hs).2
      refine ⟨H, Subtype.ext ?_⟩
      apply Finset.coe_injective
      simpa [φ] using hH
  rw [ENat.card_congr (Equiv.ofBijective φ bij), ENat.card_eq_coe_fintype_card,
    Fintype.card_coe]

/-- Atom `x.grp.foundations.subgroups-of-cyclic.17.solution`. -/
theorem few_subgroups :
    (∀ (G : Type*) [Group G], ENat.card (Subgroup G) ≤ 4 → IsCyclic G) ∧
    (∀ (G : Type*) [Group G],
      (ENat.card (Subgroup G) = 1 ↔ Nat.card G = 1) ∧
      (ENat.card (Subgroup G) = 2 ↔ (Nat.card G).Prime) ∧
      (ENat.card (Subgroup G) = 3 ↔
        IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 2) ∧
      (ENat.card (Subgroup G) = 4 ↔ IsCyclic G ∧
        ((∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 3) ∨
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q))) ∧
    (∀ (G H : Type*) [Group G] [Group H] [IsCyclic G] [IsCyclic H],
      Nat.card G = Nat.card H → Nonempty (G ≃* H)) ∧
    (∀ n : ℕ, 0 < n → ∃ (G : Type) (_ : Group G), IsCyclic G ∧ Nat.card G = n) ∧
    (ENat.card (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) = 5 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨fun G _ h => cyclic_of_le_four h, fun G _ => ?_,
    fun G H _ _ _ _ h => ⟨mulEquivOfCyclicCardEq h⟩, fun n hn => ?_, ?_, ?_⟩
  · have fin : Nat.card G ≠ 0 → Finite G := Nat.finite_of_card_ne_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, count_iff G 1 (by norm_num)]
      constructor
      · rintro ⟨_, _, h⟩
        exact (divisor_count _ Nat.card_pos.ne').1.mp h
      · intro h
        have := fin (by omega)
        have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
        exact ⟨inferInstance, ‹Finite G›, (divisor_count _ (by omega)).1.mpr h⟩
    · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, count_iff G 2 (by norm_num)]
      constructor
      · rintro ⟨_, _, h⟩
        exact (divisor_count _ Nat.card_pos.ne').2.1.mp h
      · intro h
        have hf := fin h.ne_zero
        have : Fact (Nat.card G).Prime := ⟨h⟩
        exact ⟨isCyclic_of_prime_card rfl, hf, (divisor_count _ h.ne_zero).2.1.mpr h⟩
    · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, count_iff G 3 (by norm_num)]
      constructor
      · rintro ⟨hc, _, h⟩
        exact ⟨hc, (divisor_count _ Nat.card_pos.ne').2.2.1.mp h⟩
      · rintro ⟨hc, p, hp, h⟩
        have h0 : Nat.card G ≠ 0 := h ▸ pow_ne_zero _ hp.ne_zero
        exact ⟨hc, fin h0, (divisor_count _ h0).2.2.1.mpr ⟨p, hp, h⟩⟩
    · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, count_iff G 4 (by norm_num)]
      constructor
      · rintro ⟨hc, _, h⟩
        exact ⟨hc, (divisor_count _ Nat.card_pos.ne').2.2.2.mp h⟩
      · rintro ⟨hc, h⟩
        have h0 : Nat.card G ≠ 0 := by
          rcases h with ⟨p, hp, h⟩ | ⟨p, q, hp, hq, _, h⟩
          · exact h ▸ pow_ne_zero _ hp.ne_zero
          · exact h ▸ mul_ne_zero hp.ne_zero hq.ne_zero
        exact ⟨hc, fin h0, (divisor_count _ h0).2.2.2.mpr h⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨Multiplicative (ZMod n), inferInstance, inferInstance, by simp⟩
  · rw [enat_card_subgroup]
    congr 1
  · rw [isCyclic_iff_exists_orderOf_eq_natCard]
    rintro ⟨g, hg⟩
    have all : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have h2 := all g
    have := orderOf_le_of_pow_eq_one (by norm_num) h2
    simp [hg] at this

/-! ## Subgroups -/

/-- Atom `x.grp.foundations.subgroups.01.solution`. -/
theorem which_are_subgroups :
    (∃ H : AddSubgroup ℤ, (H : Set ℤ) = {x | (4 : ℤ) ∣ x}) ∧
    (¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {x | Odd x}) ∧
    (∃ H : Subgroup ℚˣ, (H : Set ℚˣ) = {u : ℚˣ | 0 < (u : ℚ)}) ∧
    (∃ H : Subgroup ℚˣ, (H : Set ℚˣ) = {u : ℚˣ | ∃ k : ℤ, (u : ℚ) = 2 ^ k}) ∧
    (¬ ∃ H : Subgroup ℚˣ, (H : Set ℚˣ) = {u : ℚˣ | ∃ k : ℕ, (u : ℚ) = 2 ^ k}) ∧
    (¬ ∃ H : Subgroup ℂˣ, (H : Set ℂˣ) = {u : ℂˣ | ‖(u : ℂ)‖ = 2}) ∧
    (¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2}) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, finRotate 3, (finRotate 3)⁻¹}) ∧
    (∃ H : Subgroup (GL (Fin 2) ℝ), (H : Set (GL (Fin 2) ℝ)) =
      {M : GL (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℝ).det = -1}) ∧
    (¬ ∃ H : Subgroup (GL (Fin 2) ℝ), (H : Set (GL (Fin 2) ℝ)) =
      {M : GL (Fin 2) ℝ | ∃ n : ℤ, (M : Matrix (Fin 2) (Fin 2) ℝ).det = n}) ∧
    (∃ H : AddSubgroup (ℝ → ℝ), (H : Set (ℝ → ℝ)) = {f | Continuous f ∧ f 0 = 0}) ∧
    (¬ ∃ H : AddSubgroup (ℝ → ℝ), (H : Set (ℝ → ℝ)) = {f | f 0 = 1}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨AddSubgroup.zmultiples 4, ?_⟩
    ext x
    simp [AddSubgroup.mem_zmultiples_iff, dvd_iff_exists_eq_mul_left, eq_comm]
  · rintro ⟨H, hH⟩
    have h1 : (1 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact odd_one
    have h2 : (1 : ℤ) + 1 ∈ (H : Set ℤ) := H.add_mem h1 h1
    rw [hH] at h2
    exact absurd (show Odd (2 : ℤ) from h2) (by decide)
  · refine ⟨{ carrier := {u : ℚˣ | 0 < (u : ℚ)}, one_mem' := by simp,
              mul_mem' := fun ha hb => by simpa using mul_pos ha hb,
              inv_mem' := fun ha => by simpa using ha }, rfl⟩
  · refine ⟨{ carrier := {u : ℚˣ | ∃ k : ℤ, (u : ℚ) = 2 ^ k}, one_mem' := ⟨0, by simp⟩,
              mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
    · rintro a b ⟨k, hk⟩ ⟨l, hl⟩
      exact ⟨k + l, by rw [Units.val_mul, hk, hl, zpow_add₀ two_ne_zero]⟩
    · rintro a ⟨k, hk⟩
      exact ⟨-k, by rw [Units.val_inv_eq_inv_val, hk, zpow_neg]⟩
  · rintro ⟨H, hH⟩
    have h1 : Units.mk0 (2 : ℚ) two_ne_zero ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact ⟨1, by simp⟩
    have h2 := H.inv_mem h1
    rw [← SetLike.mem_coe, hH] at h2
    obtain ⟨k, hk⟩ := h2
    have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [← hk] at this
    norm_num at this
  · rintro ⟨H, hH⟩
    have h1 : (1 : ℂˣ) ∈ (H : Set ℂˣ) := H.one_mem
    rw [hH] at h1
    simp at h1
  · rintro ⟨H, hH⟩
    have h := (exists_iff_closed (G := Equiv.Perm (Fin 3))
      {1, Equiv.swap 0 1, Equiv.swap 0 2}).mp ⟨H, by simpa using hH⟩
    exact absurd h (by decide)
  · obtain ⟨H, hH⟩ := (exists_iff_closed (G := Equiv.Perm (Fin 3))
      {1, finRotate 3, (finRotate 3)⁻¹}).mpr (by decide)
    exact ⟨H, by simpa using hH⟩
  · refine ⟨{ carrier := {M : GL (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
        (M : Matrix (Fin 2) (Fin 2) ℝ).det = -1},
              one_mem' := by simp, mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
    · rintro a b (ha | ha) (hb | hb) <;>
        simp [ha, hb]
    · rintro a (ha | ha) <;>
        simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv, ha]
  · rintro ⟨H, hH⟩
    have d : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
      rw [Matrix.det_fin_two_of]; norm_num
    let M : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2]
      (by rw [d]; norm_num)
    have hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 2] := rfl
    have h1 : M ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨4, by rw [hM, d]; norm_num⟩
    have h2 := H.inv_mem h1
    rw [← SetLike.mem_coe, hH] at h2
    obtain ⟨n, hn⟩ := h2
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hM, d, Ring.inverse_eq_inv'] at hn
    have : ((4 * n : ℤ) : ℝ) = 1 := by push_cast; rw [← hn]; norm_num
    have : 4 * n = 1 := by exact_mod_cast this
    omega
  · refine ⟨{ carrier := {f : ℝ → ℝ | Continuous f ∧ f 0 = 0},
              zero_mem' := ⟨continuous_const, rfl⟩,
              add_mem' := fun ha hb => ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩,
              neg_mem' := fun ha => ⟨ha.1.neg, by simp [ha.2]⟩ }, rfl⟩
  · rintro ⟨H, hH⟩
    have h1 : (0 : ℝ → ℝ) ∈ (H : Set (ℝ → ℝ)) := H.zero_mem
    rw [hH] at h1
    simp at h1

def zsub (s : Finset (ZMod 8)) : Prop := 0 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s

instance : DecidablePred zsub := fun s => by unfold zsub; infer_instance

theorem zsub_iff (s : Finset (ZMod 8)) :
    (∃ H : AddSubgroup (ZMod 8), (H : Set (ZMod 8)) = s) ↔ zsub s := by
  constructor
  · rintro ⟨H, hH⟩
    have m : ∀ x, x ∈ H ↔ x ∈ s := fun x => by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]
    exact ⟨(m _).mp H.zero_mem, fun a ha b hb => (m _).mp (H.add_mem ((m a).mpr ha) ((m b).mpr hb))⟩
  · rintro ⟨h0, ha⟩
    let M : AddSubmonoid (ZMod 8) := ⟨⟨(s : Set (ZMod 8)), fun x y => ha _ x _ y⟩, h0⟩
    refine ⟨{ M with neg_mem' := fun {x} hx => ?_ }, rfl⟩
    have e : ∀ y : ZMod 8, -y = 7 • y := by decide
    rw [e]
    exact M.nsmul_mem hx 7

/-- Atom `x.grp.foundations.subgroups.02.solution`. -/
theorem list_subgroups :
    (let L : Finset (Finset (ZMod 8)) := {{0}, {0, 4}, {0, 2, 4, 6}, Finset.univ};
      (∀ s : Finset (ZMod 8),
        (∃ H : AddSubgroup (ZMod 8), (H : Set (ZMod 8)) = s) ↔ s ∈ L) ∧ L.card = 4) ∧
    (let m1 : QuaternionGroup 2 := .a 2;
     let i : QuaternionGroup 2 := .a 1;
     let j : QuaternionGroup 2 := .xa 0;
     let k : QuaternionGroup 2 := i * j;
     let L : Finset (Finset (QuaternionGroup 2)) :=
       {{1}, {1, m1}, {1, m1, i, m1 * i}, {1, m1, j, m1 * j}, {1, m1, k, m1 * k}, Finset.univ};
     (i * i = m1 ∧ j * j = m1 ∧ k * k = m1 ∧ m1 * m1 = 1 ∧ m1 ≠ 1 ∧
        j * i = m1 * k ∧ j * k = i ∧ k * j = m1 * i ∧ k * i = j ∧ i * k = m1 * j ∧
        ({1, m1, i, m1 * i, j, m1 * j, k, m1 * k} : Finset (QuaternionGroup 2)) = Finset.univ ∧
        Fintype.card (QuaternionGroup 2) = 8) ∧
      (∀ s : Finset (QuaternionGroup 2),
        (∃ H : Subgroup (QuaternionGroup 2), (H : Set (QuaternionGroup 2)) = s) ↔ s ∈ L) ∧
      L.card = 6) ∧
    (let r : DihedralGroup 4 := .r 1;
     let s0 : DihedralGroup 4 := .sr 0;
     let L : Finset (Finset (DihedralGroup 4)) :=
       {{1}, {1, r ^ 2},
        {1, s0}, {1, r * s0}, {1, r ^ 2 * s0}, {1, r ^ 3 * s0},
        {1, r, r ^ 2, r ^ 3}, {1, r ^ 2, s0, r ^ 2 * s0}, {1, r ^ 2, r * s0, r ^ 3 * s0},
        Finset.univ};
     (r ^ 4 = 1 ∧ s0 * s0 = 1 ∧ s0 * r = r⁻¹ * s0 ∧
        ({1, r, r ^ 2, r ^ 3, s0, r * s0, r ^ 2 * s0, r ^ 3 * s0} : Finset (DihedralGroup 4))
          = Finset.univ ∧ Fintype.card (DihedralGroup 4) = 8) ∧
      (∀ s : Finset (DihedralGroup 4),
        (∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = s) ↔ s ∈ L) ∧
      L.card = 10) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    have key : ∀ s : Finset (ZMod 8), zsub s ↔ s ∈ L := by
      simp only [L]; decide +kernel
    exact ⟨fun s => (zsub_iff s).trans (key s), by simp only [L]; decide⟩
  · intro m1 i j k L
    have key : ∀ s : Finset (QuaternionGroup 2), Closed s ↔ s ∈ L := by
      simp only [L, m1, i, j, k]; decide +kernel
    refine ⟨?_, fun s => (exists_iff_closed s).trans (key s), ?_⟩
    · simp only [m1, i, j, k]; decide
    · simp only [L, m1, i, j, k]; decide
  · intro r s0 L
    have key : ∀ s : Finset (DihedralGroup 4), Closed s ↔ s ∈ L := by
      simp only [L, r, s0]; decide +kernel
    refine ⟨?_, fun s => (exists_iff_closed s).trans (key s), ?_⟩
    · simp only [r, s0]; decide
    · simp only [L, r, s0]; decide

/-- Atom `x.grp.foundations.subgroups.03.solution`. -/
theorem true_or_false :
    (¬ ∀ (G : Type) [AddGroup G] (H : Set G), H.Nonempty → (∀ a ∈ H, -a ∈ H) →
      ∃ K : AddSubgroup G, (K : Set G) = H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), ¬ ∃ K : Subgroup G, (K : Set G) = (H : Set G)ᶜ) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G), g ∉ H →
      ¬ ∃ K : Subgroup G, (K : Set G) = (fun h => g * h) '' (H : Set G)) ∧
    (∀ (G : Type*) [Group G] [Nontrivial G], ∃ H K : Subgroup G, H ≠ K) ∧
    (¬ ∀ (G : Type) [Group G], 2 < ENat.card G → ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤) ∧
    (∀ (G : Type*) [Group G], (Nat.card G).Prime → Odd (Nat.card G) →
      2 < Nat.card G ∧ ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 2 → ¬ 2 < ENat.card G) ∧
    ((∀ a ∈ ({1, -1} : Set ℤ), -a ∈ ({1, -1} : Set ℤ)) ∧ ({1, -1} : Set ℤ).Nonempty ∧
      (1 : ℤ) + 1 = 2 ∧ (2 : ℤ) ∉ ({1, -1} : Set ℤ) ∧
      ¬ ∃ K : AddSubgroup ℤ, (K : Set ℤ) = {1, -1}) ∧
    (Nat.card (ZMod 3) = 3 ∧ (∀ H : AddSubgroup (ZMod 3), H = ⊥ ∨ H = ⊤) ∧
      (⊥ : AddSubgroup (ZMod 3)) ≠ ⊤ ∧
      AddSubgroup.zmultiples (1 : ZMod 3) = ⊤ ∧ AddSubgroup.zmultiples (2 : ZMod 3) = ⊤) := by
  have wit : ¬ ∃ K : AddSubgroup ℤ, (K : Set ℤ) = {1, -1} := by
    rintro ⟨K, hK⟩
    have h1 : (1 : ℤ) ∈ K := by rw [← SetLike.mem_coe, hK]; simp
    have h2 : (1 : ℤ) + 1 ∈ (K : Set ℤ) := K.add_mem h1 h1
    rw [hK] at h2
    simp at h2
  have p3 : Fact (Nat.card (ZMod 3)).Prime := ⟨by simp [Nat.prime_three]⟩
  have sub3 : ∀ H : AddSubgroup (ZMod 3), H = ⊥ ∨ H = ⊤ :=
    fun H => H.eq_bot_or_eq_top_of_prime_card
  have gen : ∀ x : ZMod 3, x ≠ 0 → AddSubgroup.zmultiples x = ⊤ := fun x hx =>
    (sub3 _).resolve_left (fun c => hx (AddSubgroup.zmultiples_eq_bot.1 c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by simp, ⟨1, by simp⟩, by decide, by simp, wit⟩,
    Nat.card_zmod 3, sub3, bot_ne_top, gen 1 (by decide), gen 2 (by decide)⟩
  · intro h
    obtain ⟨K, hK⟩ := h ℤ {1, -1} ⟨1, by simp⟩ (by simp)
    have h1 : (1 : ℤ) ∈ K := by rw [← SetLike.mem_coe, hK]; simp
    have h2 : (1 : ℤ) + 1 ∈ (K : Set ℤ) := K.add_mem h1 h1
    rw [hK] at h2
    simp at h2
  · rintro G _ H ⟨K, hK⟩
    have h1 : (1 : G) ∈ (K : Set G) := K.one_mem
    rw [hK] at h1
    exact h1 H.one_mem
  · rintro G _ H g hg ⟨K, hK⟩
    have h1 : (1 : G) ∈ (K : Set G) := K.one_mem
    rw [hK] at h1
    obtain ⟨x, hx, e⟩ := h1
    have : g = x⁻¹ := eq_inv_of_mul_eq_one_left e
    exact hg (this ▸ H.inv_mem hx)
  · intro G _ _
    exact ⟨⊥, ⊤, bot_ne_top⟩
  · intro h
    have : Fact (Nat.card (Multiplicative (ZMod 3))).Prime := ⟨by simp [Nat.prime_three]⟩
    obtain ⟨H, h1, h2⟩ := h (Multiplicative (ZMod 3))
      (by rw [ENat.card_eq_coe_fintype_card]; decide)
    rcases H.eq_bot_or_eq_top_of_prime_card with h | h
    exacts [h1 h, h2 h]
  · intro G _ hp ho
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    refine ⟨?_, fun H => H.eq_bot_or_eq_top_of_prime_card⟩
    have := hp.two_le
    rcases ho with ⟨m, hm⟩
    omega
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    rw [ENat.card_eq_coe_natCard, h]
    exact lt_irrefl _

/-- Atom `x.grp.foundations.subgroups.04.solution`. -/
theorem multiples_subgroups :
    (∀ n : ℤ, ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {x | ∃ k, x = n * k}) ∧
    (∀ m n : ℤ, {x : ℤ | ∃ k, x = m * k} ⊆ {x | ∃ k, x = n * k} ↔ n ∣ m) ∧
    {x : ℤ | ∃ k, x = 2 * k} ∩ {x | ∃ k, x = 3 * k} = {x | ∃ k, x = 6 * k} := by
  refine ⟨fun n => ⟨AddSubgroup.zmultiples n, ?_⟩, fun m n => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · ext x
    simp [AddSubgroup.mem_zmultiples_iff, eq_comm, mul_comm]
  · exact h (⟨1, (mul_one m).symm⟩ : m ∈ {x : ℤ | ∃ k, x = m * k})
  · rintro x ⟨k, rfl⟩
    exact dvd_mul_of_dvd_left h k
  · ext x
    show (2 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ↔ (6 : ℤ) ∣ x
    omega

/-- Atom `x.grp.foundations.subgroups.05.solution`. -/
theorem sum_and_meet :
    let S : ℤ → Set ℤ := fun n => {x | ∃ k, x = n * k};
    (S 12 + S 18 = S 6 ∧ S 12 ∩ S 18 = S 36) ∧
    (∀ m n : ℤ, 0 < m → 0 < n →
      S m + S n = S (Int.gcd m n) ∧ S m ∩ S n = S (Int.lcm m n)) := by
  intro S
  have main : ∀ m n : ℤ, S m + S n = S (Int.gcd m n) ∧ S m ∩ S n = S (Int.lcm m n) := by
    intro m n
    constructor
    · ext x
      constructor
      · rintro ⟨a, ⟨k, rfl⟩, b, ⟨l, rfl⟩, rfl⟩
        exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left m n) k)
          (dvd_mul_of_dvd_left (Int.gcd_dvd_right m n) l)
      · rintro ⟨k, rfl⟩
        refine ⟨m * (Int.gcdA m n * k), ⟨_, rfl⟩, n * (Int.gcdB m n * k), ⟨_, rfl⟩, ?_⟩
        show m * (Int.gcdA m n * k) + n * (Int.gcdB m n * k) = _
        rw [Int.gcd_eq_gcd_ab]; ring
    · ext x
      show m ∣ x ∧ n ∣ x ↔ (Int.lcm m n : ℤ) ∣ x
      exact ⟨fun h => Int.coe_lcm_dvd h.1 h.2,
        fun h => ⟨(Int.dvd_lcm_left m n).trans h, (Int.dvd_lcm_right m n).trans h⟩⟩
  refine ⟨?_, fun m n _ _ => main m n⟩
  have h := main 12 18
  rwa [show Int.gcd 12 18 = 6 by decide, show Int.lcm 12 18 = 36 by decide] at h

/-- Atom `x.grp.foundations.subgroups.06.solution`. -/
theorem subgroup_examples :
    (∀ (G : Type*) [CommGroup G] (n : ℤ),
      (∃ H : Subgroup G, (H : Set G) = {g | g ^ n = 1}) ∧
      (∃ H : Subgroup G, (H : Set G) = Set.range fun g : G => g ^ n)) ∧
    (∀ (G : Type*) [Group G] (a : G), ∃ H : Subgroup G, (H : Set G) = {g | g * a = a * g}) ∧
    (∃ H : Subgroup (GL (Fin 2) ℝ),
      (H : Set (GL (Fin 2) ℝ)) = {M : GL (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}) ∧
    ((¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
        (H : Set (Equiv.Perm (Fin 3))) = {g | g ^ 2 = 1}) ∧
      (¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)),
        (H : Set (Equiv.Perm (Fin 3))) = Set.range fun g : Equiv.Perm (Fin 3) => g ^ 3)) := by
  refine ⟨fun G _ n => ⟨?_, ?_⟩, fun G _ a => ?_, ?_, ?_, ?_⟩
  · exact ⟨(zpowGroupHom n : G →* G).ker, by ext g; simp [MonoidHom.mem_ker]⟩
  · exact ⟨(zpowGroupHom n : G →* G).range, by ext g; simp⟩
  · refine ⟨centralizer {a}, ?_⟩
    ext g
    simp [mem_centralizer_iff, eq_comm]
  · have up : ∀ M N : Matrix (Fin 2) (Fin 2) ℝ, M 1 0 = 0 → N 1 0 = 0 → (M * N) 1 0 = 0 := by
      intro M N h1 h2
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
    refine ⟨{ carrier := {M : GL (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0},
              one_mem' := by simp, mul_mem' := fun ha hb => up _ _ ha hb,
              inv_mem' := ?_ }, rfl⟩
    intro M hM
    show ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    have h : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hM
    simp [h]
  · rintro ⟨H, hH⟩
    have m : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 → g ∈ H := fun g hg => by
      rw [← SetLike.mem_coe, hH]; exact hg
    have h := H.mul_mem (m (Equiv.swap 0 1) (by decide)) (m (Equiv.swap 0 2) (by decide))
    rw [← SetLike.mem_coe, hH] at h
    exact absurd (show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ^ 2 = 1 from h) (by decide)
  · rintro ⟨H, hH⟩
    have m : ∀ g : Equiv.Perm (Fin 3), (∃ x : Equiv.Perm (Fin 3), x ^ 3 = g) → g ∈ H :=
      fun g hg => by rw [← SetLike.mem_coe, hH]; exact hg
    have h := H.mul_mem (m (Equiv.swap 0 1) (by decide)) (m (Equiv.swap 0 2) (by decide))
    rw [← SetLike.mem_coe, hH] at h
    exact absurd (show ∃ x : Equiv.Perm (Fin 3), x ^ 3 = Equiv.swap 0 1 * Equiv.swap 0 2 from h)
      (by decide)

theorem mem_of_coprime_zpow {G : Type*} [Group G] (H : Subgroup G) (a : G) (j k : ℤ)
    (hj : a ^ j ∈ H) (hk : a ^ k ∈ H) (h : Int.gcd j k = 1) : a ∈ H := by
  have e : j * Int.gcdA j k + k * Int.gcdB j k = 1 := by
    rw [← Int.gcd_eq_gcd_ab, h, Nat.cast_one]
  have := H.mul_mem (H.zpow_mem hj (Int.gcdA j k)) (H.zpow_mem hk (Int.gcdB j k))
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, e, zpow_one] at this

/-- Atom `x.grp.foundations.subgroups.07.solution`. -/
theorem coprime_powers :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a : G), IsOfFinOrder a → ∀ k : ℤ,
      a ^ k ∈ H → Int.gcd k (orderOf a) = 1 → a ∈ H) ∧
    (∃ (G : Type) (_ : Group G) (a : G), orderOf a = 2 ∧ Subgroup.zpowers a = ⊤ ∧
      a ^ (2 : ℤ) ∈ (⊥ : Subgroup G) ∧ a ∉ (⊥ : Subgroup G) ∧ Int.gcd 2 (orderOf a) = 2) ∧
    (let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1;
      let H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers (Multiplicative.ofAdd 2);
      (H : Set (Multiplicative (ZMod 4))) = {1, Multiplicative.ofAdd 2} ∧
        a ^ (2 : ℤ) ∈ H ∧ a ∉ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a : G) (j k : ℤ),
      a ^ j ∈ H → a ^ k ∈ H → Int.gcd j k = 1 → a ∈ H) := by
  refine ⟨?_, ?_, ?_, fun G _ H a j k => ?_⟩
  · intro G _ H a _ k hk h
    have hn : a ^ (orderOf a : ℤ) ∈ H := by
      rw [zpow_natCast, pow_orderOf_eq_one]; exact H.one_mem
    have e : Int.gcd (orderOf a : ℤ) k = 1 := by rwa [Int.gcd_comm]
    have key : (orderOf a : ℤ) * Int.gcdA (orderOf a) k + k * Int.gcdB (orderOf a) k = 1 := by
      rw [← Int.gcd_eq_gcd_ab, e, Nat.cast_one]
    have := H.mul_mem (H.zpow_mem hn (Int.gcdA (orderOf a) k))
      (H.zpow_mem hk (Int.gcdB (orderOf a) k))
    rwa [← zpow_mul, ← zpow_mul, ← zpow_add, key, zpow_one] at this
  · have o : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    refine ⟨Multiplicative (ZMod 2), inferInstance, Multiplicative.ofAdd 1, o, ?_, ?_, ?_, ?_⟩
    · rw [Subgroup.eq_top_iff']
      intro x
      have key : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
      rcases key x with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    · rw [mem_bot]; decide
    · rw [mem_bot]; decide
    · rw [o]; decide
  · intro a H
    have mem : ∀ x, x ∈ H ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := by
      intro x
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by
          rw [zpow_two]; decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · exact Or.inl (by rw [zpow_mul, h2, one_zpow])
        · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    refine ⟨?_, ?_, ?_⟩
    · ext x
      rw [SetLike.mem_coe, mem]; rfl
    · rw [mem, zpow_two]; right; decide
    · rw [mem]; decide
  · exact mem_of_coprime_zpow H a j k

/-- Atom `x.grp.foundations.subgroups.08.solution`. -/
theorem wrong_step :
    (∀ (G : Type*) [Group G], (∀ a ∈ (∅ : Set G), ∀ b ∈ (∅ : Set G), a * b⁻¹ ∈ (∅ : Set G)) ∧
      ¬ ∃ H : Subgroup G, (H : Set G) = ∅) ∧
    (∀ (G : Type*) [Group G] (S : Set G), (∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S) → S.Nonempty →
      ∃ H : Subgroup G, (H : Set G) = S) := by
  constructor
  · intro G _
    refine ⟨by simp, ?_⟩
    rintro ⟨H, hH⟩
    have h1 : (1 : G) ∈ (H : Set G) := H.one_mem
    rw [hH] at h1
    exact h1
  · intro G _ S h ⟨a, ha⟩
    have one : (1 : G) ∈ S := by simpa using h a ha a ha
    have inv : ∀ b ∈ S, b⁻¹ ∈ S := fun b hb => by simpa using h 1 one b hb
    have mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb => by
      simpa using h a ha b⁻¹ (inv b hb)
    exact ⟨{ carrier := S, one_mem' := one, mul_mem' := fun x y => mul _ x _ y,
             inv_mem' := fun x => inv _ x }, rfl⟩

/-- Atom `x.grp.foundations.subgroups.09.solution`. -/
theorem finite_closed_set {G : Type*} [Group G] (H : Set G) (hf : H.Finite) (hne : H.Nonempty)
    (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) :
    (∀ a ∈ H, Set.MapsTo (fun x => a * x) H H ∧ Set.InjOn (fun x => a * x) H ∧
      Set.SurjOn (fun x => a * x) H H ∧ (1 : G) ∈ H ∧ a⁻¹ ∈ H) ∧
    ∃ K : Subgroup G, (K : Set G) = H := by
  have main : ∀ a ∈ H, Set.MapsTo (fun x => a * x) H H ∧ Set.InjOn (fun x => a * x) H ∧
      Set.SurjOn (fun x => a * x) H H ∧ (1 : G) ∈ H ∧ a⁻¹ ∈ H := by
    intro a ha
    have mt : Set.MapsTo (fun x => a * x) H H := fun x hx => hm a ha x hx
    have inj : Set.InjOn (fun x => a * x) H := fun x _ y _ h => mul_left_cancel h
    have sur : Set.SurjOn (fun x => a * x) H H := (hf.injOn_iff_bijOn_of_mapsTo mt).mp inj |>.surjOn
    obtain ⟨x, hx, e⟩ := sur ha
    have x1 : x = 1 := mul_left_cancel (a := a) (by rw [mul_one]; exact e)
    have one : (1 : G) ∈ H := x1 ▸ hx
    obtain ⟨y, hy, e'⟩ := sur one
    have : y = a⁻¹ := eq_inv_of_mul_eq_one_right e'
    exact ⟨mt, inj, sur, one, this ▸ hy⟩
  refine ⟨main, ?_⟩
  obtain ⟨a, ha⟩ := hne
  exact ⟨{ carrier := H, one_mem' := (main a ha).2.2.2.1,
           mul_mem' := fun x y => hm _ x _ y,
           inv_mem' := fun x => (main _ x).2.2.2.2 }, rfl⟩

/-- Atom `x.grp.foundations.subgroups.12.solution`. -/
theorem smallest_non_subgroup :
    (let S : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1, Equiv.swap 0 2};
      S.card = 3 ∧ 1 ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
        ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = S) ∧
    (let S : Finset ℤ := {0, 1, -1};
      S.card = 3 ∧ 0 ∈ S ∧ (∀ s ∈ S, -s ∈ S) ∧
        ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = S) ∧
    (∀ (G : Type*) [Group G] (S : Finset G), 1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S.card < 3 →
      ∃ H : Subgroup G, (H : Set G) = S) ∧
    (∀ (G : Type*) [Group G] (s t : G), orderOf s = 2 → orderOf t = 2 → s ≠ t →
      ¬ ∃ H : Subgroup G, (H : Set G) = {1, s, t}) ∧
    (∀ (G : Type*) [Group G] (a : G), a ≠ a⁻¹ →
      ((∃ H : Subgroup G, (H : Set G) = {1, a, a⁻¹}) ↔ a ^ 3 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [exists_iff_closed]
    decide
  · intro S
    refine ⟨by decide, by decide, by decide, ?_⟩
    rintro ⟨H, hH⟩
    have h1 : (1 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]; decide
    have h2 : (1 : ℤ) + 1 ∈ (H : Set ℤ) := H.add_mem h1 h1
    rw [hH, Finset.mem_coe] at h2
    exact absurd h2 (by decide)
  · intro G _ S h1 hi hc
    classical
    have le : (S.erase 1).card ≤ 1 := by
      rw [Finset.card_erase_of_mem h1]; omega
    have sq : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
      intro a ha b hb
      by_cases a1 : a = 1
      · rwa [a1, one_mul]
      by_cases b1 : b = 1
      · rwa [b1, mul_one]
      have u : ∀ x ∈ S, x ≠ 1 → x = a := fun x hx x1 =>
        Finset.card_le_one.mp le x (Finset.mem_erase.mpr ⟨x1, hx⟩) a
          (Finset.mem_erase.mpr ⟨a1, ha⟩)
      have ai : a⁻¹ = a := u _ (hi a ha) (by simpa using a1)
      have : a * b = 1 := by
        rw [u b hb b1]
        nth_rewrite 2 [← ai]
        exact mul_inv_cancel a
      rwa [this]
    exact ⟨{ carrier := (S : Set G), one_mem' := h1,
             mul_mem' := fun x y => sq _ x _ y, inv_mem' := fun x => hi _ x }, rfl⟩
  · rintro G _ s t hs ht hst ⟨H, hH⟩
    have m : ∀ x, x ∈ H ↔ x = 1 ∨ x = s ∨ x = t := fun x => by
      rw [← SetLike.mem_coe, hH]; simp
    have s1 : s ≠ 1 := fun e => by rw [e, orderOf_one] at hs; omega
    have t1 : t ≠ 1 := fun e => by rw [e, orderOf_one] at ht; omega
    have ss : s * s = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
    rcases (m _).mp (H.mul_mem ((m s).mpr (by simp)) ((m t).mpr (by simp))) with h | h | h
    · exact hst (mul_left_cancel (a := s) (ss.trans h.symm))
    · exact t1 (mul_eq_left.mp h)
    · exact s1 (mul_eq_right.mp h)
  · intro G _ a ha
    have a1 : a ≠ 1 := fun e => ha (by rw [e, inv_one])
    have p3 : a ^ 3 = a * a * a := by rw [pow_succ, pow_two]
    constructor
    · rintro ⟨H, hH⟩
      have m : ∀ x, x ∈ H ↔ x = 1 ∨ x = a ∨ x = a⁻¹ := fun x => by
        rw [← SetLike.mem_coe, hH]; simp
      have am : a ∈ H := (m a).mpr (by simp)
      rcases (m _).mp (H.mul_mem am am) with h | h | h
      · exact absurd (eq_inv_of_mul_eq_one_left h) ha
      · exact absurd (mul_eq_left.mp h) a1
      · rw [p3, h, inv_mul_cancel]
    · intro h
      rw [p3] at h
      have h2 : a * a = a⁻¹ := eq_inv_of_mul_eq_one_left h
      have h4 : a⁻¹ * a⁻¹ = a := by
        rw [← mul_inv_rev, h2, inv_inv]
      refine ⟨{ carrier := {1, a, a⁻¹}, one_mem' := by simp, mul_mem' := ?_,
                inv_mem' := ?_ }, rfl⟩
      · intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp [h2, h4]
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp

end Arche.Lessons.Sol.L1.B28
