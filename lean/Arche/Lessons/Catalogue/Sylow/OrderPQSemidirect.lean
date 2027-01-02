import Arche.Lessons.Catalogue.Sylow.SharedS06

/-! The classification of the groups of order `p * q` by semidirect products. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect

open Subgroup
open Arche.Lessons.Catalogue.Sylow.SharedS06
open scoped SemidirectProduct

variable {p q : ℕ}

/-- The automorphisms of `C_q` form a cyclic group: they are the multiplications by the units
modulo `q`. -/
lemma autCyclic [Fact q.Prime] : IsCyclic (MulAut (C q)) := by
  let e : (ZMod q)ˣ ≃* MulAut (C q) :=
    ((MulAutMultiplicative (ZMod q)).trans (ZMod.AddAutEquivUnits q).toMultiplicative).symm
  exact isCyclic_of_surjective e e.surjective

/-- The kernel of an action of `C_p` is everything or trivial. -/
lemma injective [Fact p.Prime] (φ : C p →* MulAut (C q)) (h : φ ≠ 1) : Function.Injective φ := by
  have : Fact (Nat.card (C p)).Prime := ⟨by rw [cardC]; exact Fact.out⟩
  rcases φ.ker.eq_bot_or_eq_top_of_prime_card with h1 | h1
  · exact (MonoidHom.ker_eq_bot_iff φ).mp h1
  · exact absurd (MonoidHom.ker_eq_top_iff.mp h1) h

/-- Two non-trivial actions have the same image, the one subgroup of order `p` of the cyclic group
`Aut(C_q)`. So they differ by an automorphism `σ` of `C_p`, and `(x, y) ↦ (x, σ(y))` is an
isomorphism of the semidirect products. -/
lemma compare [Fact p.Prime] [Fact q.Prime] (φ θ : C p →* MulAut (C q)) (hφ : φ ≠ 1)
    (hθ : θ ≠ 1) : Nonempty (C q ⋊[φ] C p ≃* C q ⋊[θ] C p) := by
  have := autCyclic (q := q)
  have iφ := injective φ hφ
  have iθ := injective θ hθ
  have hr : φ.range = θ.range := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
    rw [← Nat.card_congr (MonoidHom.ofInjective iφ).toEquiv,
      ← Nat.card_congr (MonoidHom.ofInjective iθ).toEquiv])
  let σ : C p ≃* C p := ((MonoidHom.ofInjective iφ).trans (MulEquiv.subgroupCongr hr)).trans
    (MonoidHom.ofInjective iθ).symm
  have hσ (y : C p) : θ (σ y) = φ y :=
    MonoidHom.apply_ofInjective_symm iθ (MulEquiv.subgroupCongr hr (MonoidHom.ofInjective iφ y))
  exact ⟨SemidirectProduct.congr (MulEquiv.refl _) σ fun y => by rw [hσ]; rfl⟩

/-- A group of order `p * q` is the internal semidirect product of its normal subgroup of order `q`
by a subgroup of order `p`; carry the action over to `C_q` and `C_p`. -/
lemma internal [Fact p.Prime] [Fact q.Prime] (hpq : p < q) (G : Type*) [Group G]
    (hG : Nat.card G = p * q) : ∃ θ : C p →* MulAut (C q), Nonempty (G ≃* C q ⋊[θ] C p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  have hG' : Nat.card G = q * p := by rw [hG, mul_comm]
  obtain ⟨a, b, -, ha, hb, -⟩ := relation hp hq hpq hG
  have ca : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
  have cb : Nat.card (zpowers b) = p := by rw [Nat.card_zpowers, hb]
  have hn : (zpowers a).Normal := normalOfOne hq hG' (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
    (oneOfLt hq hp.pos hpq hG') _ ca
  have hc : IsComplement' (zpowers a) (zpowers b) := isComplement'_of_coprime
    (by rw [ca, cb, hG']) (by rw [ca, cb]; exact (Nat.coprime_primes hq hp).mpr hpq.ne')
  let e₁ : zpowers a ≃* C q := mulEquivOfPrimeCardEq ca (cardC q)
  let e₂ : zpowers b ≃* C p := mulEquivOfPrimeCardEq cb (cardC p)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hc).symm.trans (SemidirectProduct.congr' e₁ e₂)⟩⟩

/-- For the trivial action the product is `C_q × C_p`, which is cyclic. -/
lemma trivialAction [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    IsCyclic (C q ⋊[(1 : C p →* MulAut (C q))] C p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have h : IsCyclic (C q × C p) := by
    refine cyclicOfCommute (a := (Multiplicative.ofAdd (1 : ZMod q), (1 : C p)))
      (b := ((1 : C q), Multiplicative.ofAdd (1 : ZMod p))) hp hq hne ?_ ?_ ?_ ?_
    · rw [Nat.card_prod, cardC, cardC, mul_comm]
    · rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]; exact ZMod.addOrderOf_one q
    · rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left]; exact ZMod.addOrderOf_one p
    · exact Prod.ext (by simp) (by simp)
  exact isCyclic_of_surjective SemidirectProduct.mulEquivProd.symm
    SemidirectProduct.mulEquivProd.symm.surjective

/-- Atom: `grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic`. The classification of the groups
of order `p * q`, for primes `p < q`. -/
theorem classification.{u} [Fact q.Prime] (hp : p.Prime) (hpq : p < q) :
    Classification.{u} p q := by
  have hq : q.Prime := Fact.out
  have := Fact.mk hp
  refine assemble hp hq hpq (fun hd G _ hG => ?_) fun hd => ⟨action hd, ?_⟩
  · obtain ⟨θ, ⟨e⟩⟩ := internal hpq G hG
    have h1 : θ = 1 := by
      by_contra h
      refine hd ?_
      have := card_dvd_of_injective θ (injective θ h)
      rwa [autCard, cardC] at this
    subst h1
    have := trivialAction (p := p) (q := q) hpq.ne
    exact isCyclic_of_surjective e.symm e.symm.surjective
  · obtain ⟨φ, hφ⟩ := action (p := p) (q := q) hd
    refine ⟨C q ⋊[φ] C p, inferInstance, ?_, semidirect φ hφ, ?_, ?_⟩
    · rw [SemidirectProduct.card, cardC, cardC, mul_comm]
    all_goals
      intro G _ hG
      obtain ⟨θ, ⟨e⟩⟩ := internal hpq G hG
      by_cases h : θ = 1
      · subst h
        have := trivialAction (p := p) (q := q) hpq.ne
        exact .inl (isCyclic_of_surjective e.symm e.symm.surjective)
      · exact .inr ((compare θ φ h hφ).map e.trans)

end Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect
