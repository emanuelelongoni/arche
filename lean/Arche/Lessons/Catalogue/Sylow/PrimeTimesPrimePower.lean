import Arche.Lessons.Catalogue.Sylow.SharedS05

/-! Groups of order `p * q ^ k` with `p < q`: the Sylow `q`-subgroup is unique and normal. -/

namespace Arche.Lessons.Catalogue.Sylow.PrimeTimesPrimePower

open SharedS05

variable {G : Type*} [Group G] {p q k : ℕ}

private theorem not_dvd (hp : p.Prime) (hpq : p < q) : ¬ q ∣ p :=
  fun h => absurd (Nat.le_of_dvd hp.pos h) (by omega)

/-- Proof A: the index `p` is smaller than `q`, so the count, which divides `p` and is `1`
modulo `q`, is `1`.
Atom: `grp.sylow.order-p-times-q-power.proof-special-case`. -/
theorem by_counting (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (_hk : 1 ≤ k)
    (hG : Nat.card G = p * q ^ k) :
    Nat.card (Sylow q G) = 1 ∧ ∀ Q : Sylow q G, (Q : Subgroup G).Normal := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero))
  obtain ⟨h1, h2⟩ := counting hG (not_dvd hp hpq)
  have h3 : Nat.card (Sylow q G) = 1 := by
    rcases (Nat.dvd_prime hp).mp h1 with h | h
    · exact h
    · exact absurd (h ▸ h2) (not_one_mod hp.one_lt hpq)
  exact ⟨h3, fun Q => (normal_iff_count Q).mpr h3⟩

/-- Proof B: a Sylow `q`-subgroup has index `p`, the smallest prime dividing the order, so it is
normal, and a normal Sylow subgroup is the only one.
Atom: `grp.sylow.order-p-times-q-power.proof-smallest-prime-index`. -/
theorem by_smallest_prime (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (_hk : 1 ≤ k)
    (hG : Nat.card G = p * q ^ k) :
    Nat.card (Sylow q G) = 1 ∧ ∀ Q : Sylow q G, (Q : Subgroup G).Normal := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero))
  have h1 (Q : Sylow q G) : (Q : Subgroup G).Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [(order_index hG (not_dvd hp hpq) Q).2, hG, least_prime hp hq hpq]
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  exact ⟨(normal_iff_count Q).mp (h1 Q), h1⟩

end Arche.Lessons.Catalogue.Sylow.PrimeTimesPrimePower
