import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Direct

open Subgroup

abbrev C (n : ℕ) := Multiplicative (ZMod n)

private noncomputable def crt {m n : ℕ} (h : m.Coprime n) : C m × C n ≃* C (m*n) :=
  (MulEquiv.prodMultiplicative _ _).symm.trans
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder h).symm.toAddEquiv)

private lemma four {H : Type*} [Group H] (h : Nat.card H = 4) :
    Nonempty (H ≃* C 4) ∨ Nonempty (H ≃* C 2 × C 2) := by
  by_cases hc : IsCyclic H
  · exact .inl ⟨mulEquivOfCyclicCardEq (h.trans (Nat.card_zmod 4).symm)⟩
  · have : IsKleinFour H := ⟨h,(not_isCyclic_iff_exponent_eq_prime Nat.prime_two h).mp hc⟩
    have : IsKleinFour (C 2 × C 2) :=
      ⟨by rw [Nat.card_eq_fintype_card]; decide,
       (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
         (fun x hx => orderOf_eq_prime (by revert hx x; decide) hx)⟩
    exact .inr IsKleinFour.nonempty_mulEquiv

theorem classify {p : ℕ} [pp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : 5 ≤ p) (hc : Nat.card G = 4*p) (a : G) (ha : orderOf a = p)
    (Q : Subgroup G) (hq : Nat.card Q = 4) (comm : ∀ q : Q, Commute q.val a)
    (gen : ∀ g : G, ∃ (i : ℕ) (q : Q), g = a^i * q.val) :
    Nonempty (G ≃* C (4*p)) ∨ Nonempty (G ≃* C (2*p) × C 2) := by
  have cross (x : zpowers a) (q : Q) : Commute x.val q.val := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp x.property
    rw [← hi]
    exact (comm q).symm.zpow_left i
  let f : zpowers a × Q →* G := MonoidHom.noncommCoprod (zpowers a).subtype Q.subtype cross
  have onto : Function.Surjective f := by
    intro g
    obtain ⟨i,q,e⟩ := gen g
    exact ⟨(⟨a^i,pow_mem (mem_zpowers a) i⟩,q),e.symm⟩
  have bij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨onto, by rw [Nat.card_prod,Nat.card_zpowers,ha,hq,hc,Nat.mul_comm]⟩
  let φ : zpowers a ≃* C p := mulEquivOfCyclicCardEq
    ((Nat.card_zpowers a).trans (ha.trans (Nat.card_zmod p).symm))
  let e : G ≃* Q × C p := ((MulEquiv.ofBijective f bij).symm.trans
    (MulEquiv.prodCongr φ (MulEquiv.refl Q))).trans MulEquiv.prodComm
  have cop := (Nat.coprime_primes Nat.prime_two pp.out).mpr (by omega)
  rcases four hq with ψ | ψ
  · exact .inl ⟨(e.trans (ψ.some.prodCongr (MulEquiv.refl _))).trans (crt (cop.pow_left 2))⟩
  · let d : G ≃* C 2 × (C 2 × C p) :=
      (e.trans (ψ.some.prodCongr (MulEquiv.refl _))).trans MulEquiv.prodAssoc
    exact .inr ⟨(d.trans MulEquiv.prodComm).trans ((crt cop).prodCongr (MulEquiv.refl _))⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Direct
