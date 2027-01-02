import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! # Elements and subgroups of prime order -/

namespace Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- Two different subgroups of order `p` meet in `e`. -/
lemma meet (hp : p.Prime) {H K : Subgroup G} (hH : Nat.card H = p) (hK : Nat.card K = p)
    (ne : H ≠ K) : H ⊓ K = ⊥ := by
  have d : Nat.card (H ⊓ K : Subgroup G) ∣ p := hH ▸ card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp d with h | h
  · exact card_eq_one.mp h
  · have e : H ⊓ K = H := eq_of_le_of_card_ge inf_le_left (by rw [hH, h])
    exact absurd (eq_of_le_of_card_ge (inf_eq_left.mp e) (by rw [hH, hK])) ne

/-- An element of order `p` in a subgroup `H` of order `p` generates it. -/
lemma generates {H : Subgroup G} (hH : Nat.card H = p) {x : G} (hx : orderOf x = p)
    (h : x ∈ H) : H = zpowers x :=
  (eq_of_le_of_card_ge (zpowers_le.mpr h) (by rw [hH, Nat.card_zpowers, hx])).symm

omit [Finite G] in
/-- In a subgroup of order `p` the elements of order `p` are those other than `e`. -/
lemma order_iff (hp : p.Prime) {H : Subgroup G} (hH : Nat.card H = p) {x : G} (h : x ∈ H) :
    orderOf x = p ↔ x ≠ 1 := by
  constructor
  · rintro hx rfl
    exact hp.one_lt.ne (by rwa [orderOf_one] at hx)
  · intro ne
    have d : orderOf x ∣ p := hH ▸ orderOf_dvd_natCard H h
    exact ((Nat.dvd_prime hp).mp d).resolve_left (by rwa [orderOf_eq_one_iff])

omit [Finite G] in
/-- Each subgroup of order `p` contains `p - 1` elements of order `p`. -/
lemma pile (hp : p.Prime) {H : Subgroup G} (hH : Nat.card H = p) :
    {x : G | x ∈ H ∧ orderOf x = p}.ncard = p - 1 := by
  have e : {x : G | x ∈ H ∧ orderOf x = p} = (H : Set G) \ {1} := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨h, (order_iff hp hH h).mp hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨h, (order_iff hp hH h).mpr hx⟩
  have c : (H : Set G).ncard = p := by rw [← Nat.card_coe_set_eq]; exact hH
  rw [e, Set.ncard_sdiff_singleton_of_mem H.one_mem, c]

/-- The elements of order `p` are sorted into piles by the subgroups they generate. -/
lemma count (hp : p.Prime) :
    {x : G | orderOf x = p}.ncard = (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  have := Fintype.ofFinite {H : Subgroup G // Nat.card H = p}
  let f : (Σ H : {H : Subgroup G // Nat.card H = p}, {x : G | x ∈ H.1 ∧ orderOf x = p}) →
      {x : G | orderOf x = p} := fun s => ⟨s.2.1, s.2.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨H, hH⟩, ⟨x, hx⟩⟩ ⟨⟨K, hK⟩, ⟨y, hy⟩⟩ h
      have e : x = y := congrArg Subtype.val h
      subst e
      have HK : H = K := (generates hH hx.2 hx.1).trans (generates hK hy.2 hy.1).symm
      subst HK
      rfl
    · rintro ⟨x, hx⟩
      exact ⟨⟨⟨zpowers x, (Nat.card_zpowers x).trans hx⟩, ⟨x, mem_zpowers x, hx⟩⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma,
    Finset.sum_congr rfl fun H _ => (Nat.card_coe_set_eq _).trans (pile hp H.2),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- If `p` divides the order exactly once, the Sylow `p`-subgroups are the subgroups of
order `p`. -/
lemma sylow_iff (hp : p.Prime) (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G)
    (H : Subgroup G) : (∃ S : Sylow p G, (S : Subgroup G) = H) ↔ Nat.card H = p := by
  have := Fact.mk hp
  have full : (Nat.card G).factorization p = 1 := by
    have a := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h1
    have b : ¬ 2 ≤ (Nat.card G).factorization p := fun h =>
      h2 ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
    omega
  constructor
  · rintro ⟨S, rfl⟩
    have := S.card_eq_multiplicity
    rwa [full, pow_one] at this
  · intro hH
    exact ⟨Sylow.ofCard H (by rw [full, pow_one, hH]), rfl⟩

/-- **Elements of prime order.** (1) Two different subgroups of order `p` meet in `e`. (2) Each
element of order `p` lies in exactly one subgroup of order `p`, the one it generates; each subgroup
of order `p` contains exactly `p - 1` elements of order `p`; so there are `p - 1` times as many
elements as subgroups of order `p`. (3) If `p` divides `|G|` exactly once, the subgroups of order
`p` are the Sylow `p`-subgroups, and there are `n_p (p - 1)` elements of order `p`. Last, elements of
two different prime orders are different.
Atom: `grp.sylow.elements-of-order-p.proof-partition-by-generated-subgroup`. -/
theorem certificate (hp : p.Prime) :
    (∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H ≠ K → H ⊓ K = ⊥) ∧
    ((∀ x : G, orderOf x = p → Nat.card (zpowers x) = p ∧ x ∈ zpowers x ∧
        ∀ H : Subgroup G, Nat.card H = p → x ∈ H → H = zpowers x) ∧
      (∀ H : Subgroup G, Nat.card H = p → {x : G | x ∈ H ∧ orderOf x = p}.ncard = p - 1) ∧
      {x : G | orderOf x = p}.ncard = (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p}) ∧
    (p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
      (∀ H : Subgroup G, (∃ S : Sylow p G, (S : Subgroup G) = H) ↔ Nat.card H = p) ∧
      {x : G | orderOf x = p}.ncard = Nat.card (Sylow p G) * (p - 1)) ∧
    ∀ q : ℕ, q.Prime → p ≠ q → Disjoint {x : G | orderOf x = p} {x : G | orderOf x = q} := by
  refine ⟨fun H K hH hK ne => meet hp hH hK ne, ⟨fun x hx => ⟨(Nat.card_zpowers x).trans hx,
    mem_zpowers x, fun H hH h => generates hH hx h⟩, fun H hH => pile hp hH, count hp⟩,
    fun h1 h2 => ⟨sylow_iff hp h1 h2, ?_⟩, fun q _ ne => ?_⟩
  · have e : Nat.card (Sylow p G) = Nat.card {H : Subgroup G // Nat.card H = p} :=
      Nat.card_congr (Equiv.ofBijective
        (fun S : Sylow p G => ⟨(S : Subgroup G), (sylow_iff hp h1 h2 _).mp ⟨S, rfl⟩⟩)
        ⟨fun S T h => Sylow.ext (congrArg Subtype.val h), fun H => by
          obtain ⟨S, hS⟩ := (sylow_iff hp h1 h2 H.1).mpr H.2
          exact ⟨S, Subtype.ext hS⟩⟩)
    rw [count hp, e, mul_comm]
  · rw [Set.disjoint_left]
    intro x hx hy
    exact ne (hx.symm.trans hy)

end Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder
