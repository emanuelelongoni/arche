import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # The normal subgroup of order `q` in a group of order `p q` -/

namespace Arche.Lessons.Catalogue.Actions.OrderPQ

open Subgroup

variable {G : Type*} [Group G] {p q : ℕ}

/-- Cauchy's theorem gives a subgroup of order `q`. -/
lemma existence (hp : p.Prime) (hq : q.Prime) (card : Nat.card G = p * q) :
    ∃ Q : Subgroup G, Nat.card Q = q := by
  have := Fact.mk hq
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q (card ▸ dvd_mul_left q p)
  exact ⟨zpowers y, by rw [Nat.card_zpowers, hy]⟩

/-- Two different subgroups of order `q` would meet trivially and have a product set of `q * q`
elements, more than `p * q`. -/
lemma uniqueness (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (card : Nat.card G = p * q)
    {Q Q' : Subgroup G} (hQ : Nat.card Q = q) (hQ' : Nat.card Q' = q) : Q = Q' := by
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  by_contra ne
  have meet : Nat.card (Q ⊓ Q' : Subgroup G) = 1 := by
    refine ((Nat.dvd_prime hq).mp (hQ ▸ card_dvd_of_le inf_le_left)).resolve_right fun h => ne ?_
    have e : Q ⊓ Q' = Q := eq_of_le_of_card_ge inf_le_left (by rw [h, hQ])
    exact eq_of_le_of_card_ge (inf_eq_left.mp e) (by rw [hQ, hQ'])
  have disj : Disjoint Q Q' := disjoint_iff.mpr (card_eq_one.mp meet)
  have le := Nat.card_le_card_of_injective _ (mul_injective_of_disjoint disj)
  rw [Nat.card_prod, hQ, hQ', card] at le
  exact absurd (Nat.le_of_mul_le_mul_right le hq.pos) (not_le.mpr hpq)

/-- Atom: `grp.actions.order-pq-normal-subgroup.proof-cauchy-then-smallest-prime-index`.
For primes `p < q`, a group of order `p q` has exactly one subgroup of order `q`, and it is normal.
Normality comes first, from the index `p`, the smallest prime dividing the order. -/
theorem bySmallestPrimeIndex (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (card : Nat.card G = p * q) :
    ∃ Q : Subgroup G, Nat.card Q = q ∧ Q.Normal ∧ ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q := by
  obtain ⟨Q, hQ⟩ := existence hp hq card
  have index : Q.index = p := by
    have h := Q.card_mul_index
    rw [hQ, card, mul_comm p q] at h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h
  have smallest : (p * q).minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) ?_
    have prime := Nat.minFac_prime (n := p * q) (fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right h))
    rcases (Nat.Prime.dvd_mul prime).mp (Nat.minFac_dvd _) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq prime hp).mp h).ge
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).symm ▸ hpq.le
  have normal : Q.Normal := normal_of_index_eq_minFac_card (by rw [index, card, smallest])
  exact ⟨Q, hQ, normal, fun Q' hQ' => uniqueness hp hq hpq card hQ' hQ⟩

/-- Atom: `grp.actions.order-pq-normal-subgroup.proof-uniqueness-gives-normality`.
The same theorem, with uniqueness first: every conjugate of the subgroup has order `q`, so it is the
subgroup itself. -/
theorem byUniqueness (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (card : Nat.card G = p * q) :
    ∃ Q : Subgroup G, Nat.card Q = q ∧ Q.Normal ∧ ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q := by
  obtain ⟨Q, hQ⟩ := existence hp hq card
  have unique (Q' : Subgroup G) (hQ' : Nat.card Q' = q) : Q' = Q :=
    uniqueness hp hq hpq card hQ' hQ
  refine ⟨Q, hQ, ⟨fun n hn g => ?_⟩, unique⟩
  let c : G →* G := (MulAut.conj g).toMonoidHom
  have conj : Q.map c = Q := unique _ <| by
    rw [← hQ]
    exact (Nat.card_congr (Q.equivMapOfInjective c (MulAut.conj g).injective).toEquiv).symm
  rw [← conj]
  exact ⟨n, hn, rfl⟩

end Arche.Lessons.Catalogue.Actions.OrderPQ
