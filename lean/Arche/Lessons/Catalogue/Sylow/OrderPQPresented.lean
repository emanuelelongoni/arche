import Arche.Lessons.Catalogue.Sylow.SharedS06

/-! The classification of the groups of order `p * q` by generators and relations. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.OrderPQPresented

open Subgroup
open Arche.Lessons.Catalogue.Sylow.SharedS06

variable {p q : ℕ}

/-- The residues of order `p` modulo the prime `q` are powers of each other, with exponents prime
to `p`. -/
lemma rootPower (hp : p.Prime) (hq : q.Prime) {s t : ℤ} (hs : orderOf (s : ZMod q) = p)
    (ht : orderOf (t : ZMod q) = p) : ∃ k : ℕ, k.Coprime p ∧ (s : ZMod q) = (t : ZMod q) ^ k := by
  have := Fact.mk hq
  have : NeZero p := ⟨hp.ne_zero⟩
  have hprim : IsPrimitiveRoot (t : ZMod q) p := ht ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one
    (show (s : ZMod q) ^ p = 1 by rw [← hs]; exact pow_orderOf_eq_one _)
  refine ⟨k, ?_, hk.symm⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨c, rfl⟩
  rw [pow_mul, hprim.pow_eq_one, one_pow] at hk
  rw [← hk, orderOf_one] at hs
  exact hp.one_lt.ne hs

/-- `G_s` is isomorphic to `G_t` if `s` and `t` have order `p` modulo `q`: with `s = t ^ k`, the
elements `a` and `b ^ k` of `G_t` obey the relations of `G_s`. -/
lemma sameness (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {s t : ℤ}
    (hs : orderOf (s : ZMod q) = p) (ht : orderOf (t : ZMod q) = p) :
    Nonempty (Pres p q s ≃* Pres p q t) := by
  obtain ⟨k, hk, hst⟩ := rootPower hp hq hs ht
  obtain ⟨hcard, -, ha, hb⟩ := presented hp hq hpq ht
  have hrel : (.of 1 : Pres p q t) * .of 0 * (.of 1)⁻¹ = .of 0 ^ t :=
    mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := relations p q t) (.inr (.inr rfl)))
  obtain ⟨e, -⟩ := recognise (t := s) hp hq hpq.ne hcard ha
    (b := (.of 1 : Pres p q t) ^ k) (by rw [Nat.Coprime.orderOf_pow (by rw [hb]; exact hk.symm), hb])
    (by rw [conjTimes hrel, power_eq ha, hst]; push_cast; rfl)
  exact ⟨e⟩

/-- Completeness: a group of order `p * q` is cyclic, or some `s` of order `p` modulo `q` makes it
isomorphic to `G_s`. -/
lemma completeness (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (G : Type*) [Group G]
    (hG : Nat.card G = p * q) :
    IsCyclic G ∨ ∃ s : ℤ, orderOf (s : ZMod q) = p ∧ Nonempty (G ≃* Pres p q s) := by
  by_cases hc : IsCyclic G
  · exact .inl hc
  · obtain ⟨a, b, s, ha, hb, hab, hs⟩ := relation hp hq hpq hG
    obtain ⟨e, -⟩ := recognise hp hq hpq.ne hG ha hb hab
    exact .inr ⟨s, hs hc, ⟨e.symm⟩⟩

/-- Atom: `grp.sylow.order-pq.proof-presentation-and-order-bound`. The classification of the groups
of order `p * q`, for primes `p < q`. -/
theorem classification.{u} [Fact q.Prime] (hp : p.Prime) (hpq : p < q) :
    Classification.{u} p q := by
  have hq : q.Prime := Fact.out
  have := Fact.mk hp
  refine assemble hp hq hpq (fun hd G _ hG => ?_) fun hd => ⟨action hd, ?_⟩
  · exact (completeness hp hq hpq G hG).resolve_right fun ⟨s, hs, _⟩ => hd (rootDvd hp hq hs)
  · obtain ⟨t, ht⟩ := existsRoot hp hq hd
    exact ⟨Pres p q t, inferInstance, (presented hp hq hpq ht).1, (presented hp hq hpq ht).2.1,
      fun G _ hG => (completeness hp hq hpq G hG).imp_right fun ⟨s, hs, ⟨e⟩⟩ =>
        (sameness hp hq hpq hs ht).map e.trans,
      fun G _ hG => (completeness hp hq hpq G hG).imp_right fun ⟨s, hs, ⟨e⟩⟩ =>
        (sameness hp hq hpq hs ht).map e.trans⟩

end Arche.Lessons.Catalogue.Sylow.OrderPQPresented
