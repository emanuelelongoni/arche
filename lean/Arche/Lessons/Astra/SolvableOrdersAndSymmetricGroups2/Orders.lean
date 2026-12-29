import Arche.Lessons.Catalogue.Sylow.SharedS03
import Mathlib.GroupTheory.Nilpotent

namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Orders
open Arche.Lessons.Catalogue.Sylow.SharedS03

variable {G : Type*} [Group G] [Finite G] {p q r : ℕ}

omit [Finite G] in
private lemma primeOrder (hp : p.Prime) (card : Nat.card G = p) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic G := isCyclic_of_prime_card card
  infer_instance

private lemma power (hp : p.Prime) (n : ℕ) (card : Nat.card G = p ^ n) :
    Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have h : IsPGroup p G := IsPGroup.iff_card.mpr ⟨n,card⟩
  have := h.isNilpotent
  infer_instance

/-- The larger prime gives a unique Sylow subgroup by the count modulo q. -/
private lemma pq_lt (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (card : Nat.card G = p * q) : Group.IsSolvable G := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  obtain ⟨cQ,iQ,d,m⟩ := sylow_data (n := 1) (m := p) (by rw [card]; ring)
    (Nat.not_dvd_of_pos_of_lt hp.pos lt) Q
  have unique := eq_one_of_lt hq m ((Nat.le_of_dvd hp.pos d).trans_lt lt)
  let H : Subgroup G := Q
  have : H.Normal := normal_of_count unique Q
  have cp : Nat.card (G ⧸ H) = p := by rw [← Subgroup.index_eq_card]; exact iQ
  exact (Group.isSolvable_iff_subgroup_quotient H).mpr
    ⟨primeOrder hq (by simpa using cQ), primeOrder hp cp⟩

lemma pq (hp : p.Prime) (hq : q.Prime) (card : Nat.card G = p*q) : Group.IsSolvable G := by
  rcases lt_trichotomy p q with h|rfl|h
  · exact pq_lt hp hq h card
  · exact power hp 2 (by rw [card,sq])
  · exact pq_lt hq hp h (card.trans (mul_comm _ _))

lemma p2q (hp : p.Prime) (hq : q.Prime) (card : Nat.card G = p^2*q) : Group.IsSolvable G := by
  by_cases h : p = q
  · subst q
    exact power hp 3 (by rw [card]; ring)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rcases order_p2q hp hq h card with u|u
  · obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have nd : ¬p ∣ q := fun e => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp e)
    obtain ⟨cP,iP,_⟩ := sylow_data card nd P
    let H : Subgroup G := P
    have : H.Normal := normal_of_count u P
    have cq : Nat.card (G ⧸ H) = q := by rw [← Subgroup.index_eq_card]; exact iP
    exact (Group.isSolvable_iff_subgroup_quotient H).mpr ⟨power hp 2 cP,primeOrder hq cq⟩
  · obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have nd : ¬q ∣ p ^ 2 := fun e =>
      Ne.symm h ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow e))
    obtain ⟨cQ,iQ,_⟩ := sylow_data (n := 1) (m := p^2) (by rw [card]; ring) nd Q
    let H : Subgroup G := Q
    have : H.Normal := normal_of_count u Q
    have cp : Nat.card (G ⧸ H) = p^2 := by rw [← Subgroup.index_eq_card]; exact iQ
    exact (Group.isSolvable_iff_subgroup_quotient H).mpr ⟨power hq 1 cQ,power hp 2 cp⟩

private lemma ordered (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (l : p ≤ q) (m : q ≤ r)
    (card : Nat.card G = p*q*r) : Group.IsSolvable G := by
  rcases l.eq_or_lt with e|l
  · subst q
    exact p2q hp hr (by rw [card,sq])
  rcases m.eq_or_lt with e|m
  · subst r
    exact p2q hq hp (by rw [card]; ring)
  obtain ⟨R,nR,cR⟩ := order_pqr hp hq hr l m card
  have co : Nat.card (G ⧸ R) = p*q := by
    rw [← Subgroup.index_eq_card]
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [← cR,R.card_mul_index,card,cR,mul_comm]
  exact (Group.isSolvable_iff_subgroup_quotient R).mpr ⟨primeOrder hr cR,pq hp hq co⟩

lemma pqr (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (card : Nat.card G = p*q*r) : Group.IsSolvable G := by
  rcases le_total p q with l|l
  · rcases le_total q r with m|m
    · exact ordered hp hq hr l m card
    rcases le_total p r with n|n
    · exact ordered hp hr hq n m (by rw [card]; ring)
    · exact ordered hr hp hq n l (by rw [card]; ring)
  · rcases le_total p r with m|m
    · exact ordered hq hp hr l m (by rw [card]; ring)
    rcases le_total q r with n|n
    · exact ordered hq hr hp n m (by rw [card]; ring)
    · exact ordered hr hq hp n l (by rw [card]; ring)

omit [Finite G] in
theorem certificate (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (card : Nat.card G = p*q ∨ Nat.card G = p^2*q ∨ Nat.card G = p*q*r) :
    Group.IsSolvable G := by
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rcases card with h|h|h <;> rw [h] <;> positivity)
  rcases card with h|h|h
  · exact pq hp hq h
  · exact p2q hp hq h
  · exact pqr hp hq hr h

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Orders
