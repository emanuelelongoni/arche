import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic

/-! Lemmas on Sylow counts, elements of prime order and least prime divisors, shared by the
certificates for groups of order `p * q ^ k`, `p ^ 2 * q` and `p * q`. -/

namespace Arche.Lessons.Catalogue.Sylow.SharedS05

variable {G : Type*} [Group G]

/-- The order and the index of a Sylow subgroup, read off from the order of the group. -/
theorem order_index {q k m : ℕ} [hq : Fact q.Prime] [Finite G]
    (hG : Nat.card G = m * q ^ k) (hm : ¬ q ∣ m) (Q : Sylow q G) :
    Nat.card Q = q ^ k ∧ (Q : Subgroup G).index = m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have h1 : Nat.card Q = q ^ k := by
    rw [Q.card_eq_multiplicity, hG, Nat.factorization_mul hm0 (pow_ne_zero _ hq.out.ne_zero)]
    simp [Nat.factorization_eq_zero_of_not_dvd hm, hq.out.factorization_self]
  refine ⟨h1, ?_⟩
  have h2 := (Q : Subgroup G).card_mul_index
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.out.pos k)
  calc q ^ k * (Q : Subgroup G).index = Nat.card G := by rw [← h2]; exact congrArg (· * _) h1.symm
    _ = q ^ k * m := by rw [hG, mul_comm]

/-- The two counting conditions. -/
theorem counting {q k m : ℕ} [hq : Fact q.Prime] [Finite G]
    (hG : Nat.card G = m * q ^ k) (hm : ¬ q ∣ m) :
    Nat.card (Sylow q G) ∣ m ∧ Nat.card (Sylow q G) ≡ 1 [MOD q] := by
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  exact ⟨(order_index hG hm Q).2 ▸ Q.card_dvd_index, card_sylow_modEq_one q G⟩

/-- A Sylow subgroup is normal exactly when it is the only one. -/
theorem normal_iff_count {q : ℕ} [Fact q.Prime] [Finite G] (Q : Sylow q G) :
    (Q : Subgroup G).Normal ↔ Nat.card (Sylow q G) = 1 := by
  constructor
  · intro h
    have := Q.unique_of_normal h
    exact Nat.card_unique
  · intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact Q.normal_of_subsingleton

/-- A number between `1` and `q`, not `1`, is not `1` modulo `q`. -/
theorem not_one_mod {p q : ℕ} (h1 : 1 < p) (h2 : p < q) : ¬ p ≡ 1 [MOD q] := by
  intro h
  have := Nat.ModEq.eq_of_lt_of_lt h h2 (h1.trans h2)
  omega

/-- The smallest prime dividing `p * q ^ k` with `p < q`. -/
theorem least_prime {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    (p * q ^ k).minFac = p := by
  have hne : p * q ^ k ≠ 1 := fun e => hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right e)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
  have h1 := Nat.minFac_prime hne
  rcases h1.dvd_mul.mp (Nat.minFac_dvd (p * q ^ k)) with h2 | h2
  · exact ((Nat.prime_dvd_prime_iff_eq h1 hp).mp h2).ge
  · exact h.le.trans ((Nat.prime_dvd_prime_iff_eq h1 hq).mp (h1.dvd_of_dvd_pow h2)).ge

/-- An element other than `1` of a subgroup of prime order has that order and generates it. -/
theorem generates {r : ℕ} (hr : r.Prime) {H : Subgroup G} (hH : Nat.card H = r) {x : G}
    (hx : x ∈ H) (h1 : x ≠ 1) : orderOf x = r ∧ Subgroup.zpowers x = H := by
  have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hr.ne_zero)
  have h2 : orderOf x = r :=
    ((Nat.dvd_prime hr).mp (hH ▸ H.orderOf_dvd_natCard hx)).resolve_left
      (fun h => h1 (orderOf_eq_one_iff.mp h))
  refine ⟨h2, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) ?_⟩
  rw [Nat.card_zpowers, h2, hH]

/-- Each element of prime order `r` lies in exactly one subgroup of order `r`, and such a subgroup
contains `r - 1` of them. -/
theorem count_prime_order [Finite G] {r : ℕ} (hr : r.Prime) :
    Nat.card {g : G // orderOf g = r} = Nat.card {H : Subgroup G // Nat.card H = r} * (r - 1) := by
  classical
  let β : {H : Subgroup G // Nat.card H = r} → Type _ := fun H => {x : H.1 // x ≠ 1}
  let f : Sigma β → {g : G // orderOf g = r} := fun x =>
    ⟨x.2.1.1, (generates hr x.1.2 x.2.1.2 (fun h => x.2.2 (Subtype.ext h))).1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨H, hH⟩, ⟨⟨x, hx⟩, h1⟩⟩ ⟨⟨K, hK⟩, ⟨⟨y, hy⟩, h2⟩⟩ h
      have e : x = y := congrArg Subtype.val h
      subst e
      have h1' : x ≠ 1 := fun h => h1 (Subtype.ext h)
      have e : H = K := (generates hr hH hx h1').2.symm.trans (generates hr hK hy h1').2
      subst e
      rfl
    · rintro ⟨g, hg⟩
      refine ⟨⟨⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg]⟩,
        ⟨⟨g, Subgroup.mem_zpowers g⟩, fun h => ?_⟩⟩, rfl⟩
      have : g = 1 := congrArg Subtype.val h
      rw [this, orderOf_one] at hg
      exact hr.one_lt.ne hg
  have := Fintype.ofFinite {H : Subgroup G // Nat.card H = r}
  have hβ : ∀ H, Nat.card (β H) = r - 1 := by
    intro H
    have := Fintype.ofFinite H.1
    have e := H.2
    rw [Nat.card_eq_fintype_card] at e
    change Nat.card {x : H.1 // ¬ x = 1} = r - 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, e]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma, Finset.sum_congr rfl
    (fun H _ => hβ H), Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

/-- If the prime `q` divides the order exactly once, the Sylow `q`-subgroups are the subgroups of
order `q`. -/
theorem sylow_count_eq {q m : ℕ} [hq : Fact q.Prime] [Finite G]
    (hG : Nat.card G = m * q) (hm : ¬ q ∣ m) :
    Nat.card (Sylow q G) = Nat.card {H : Subgroup G // Nat.card H = q} := by
  have hG' : Nat.card G = m * q ^ 1 := by rw [hG, pow_one]
  have hc (Q : Sylow q G) : Nat.card (Q : Subgroup G) = q :=
    (order_index hG' hm Q).1.trans (pow_one q)
  refine Nat.card_congr (Equiv.ofBijective (fun Q => ⟨Q, hc Q⟩) ⟨?_, ?_⟩)
  · intro P Q h
    exact Sylow.ext (congrArg Subtype.val h)
  · rintro ⟨H, hH⟩
    obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have h1 : Nat.card H = q ^ (Nat.card G).factorization q := by
      rw [← Q.card_eq_multiplicity, hH]
      exact (hc Q).symm
    exact ⟨Sylow.ofCard H h1, Subtype.ext (Sylow.coe_ofCard H h1)⟩

end Arche.Lessons.Catalogue.Sylow.SharedS05
