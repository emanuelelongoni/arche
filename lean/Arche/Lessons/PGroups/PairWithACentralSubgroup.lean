import Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP
import Arche.Lessons.PGroups.ElementaryAbelianClassification
import Mathlib.Tactic

/-!
# Four ways to say that every abelian subgroup is cyclic

A subgroup of order `p` in the centre and any other subgroup of order `p` multiply to a copy of
`C_p × C_p`. So a finite `p`-group without such a subgroup has only one subgroup of order `p`.
-/

namespace Arche.Lessons.PGroups.PairWithACentralSubgroup

open Subgroup

variable {p : ℕ} {G : Type*} [Group G]

/-- The group `C_p × C_p`. -/
abbrev Square (p : ℕ) : Type := Multiplicative (ZMod p) × Multiplicative (ZMod p)

theorem not_isCyclic_square (hp : p.Prime) : ¬ IsCyclic (Square p) := by
  have := Fact.mk hp
  intro h
  obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
  have card : Nat.card (Square p) = p * p := by simp [Square]
  have one : g ^ p = 1 := by
    refine Prod.ext ?_ ?_
    · have := pow_card_eq_one' (x := g.1); simpa using this
    · have := pow_card_eq_one' (x := g.2); simpa using this
  have le := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one one)
  rw [hg, card] at le
  nlinarith [hp.two_le]

/-- A group of order `p ^ 2` that is not cyclic is `C_p × C_p`. -/
theorem square_of_not_isCyclic (hp : p.Prime) {H : Type*} [Group H] (hH : Nat.card H = p ^ 2)
    (h : ¬ IsCyclic H) : Nonempty (H ≃* Square p) := by
  have := Fact.mk hp
  have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ pow_ne_zero _ hp.ne_zero)
  have ex : Monoid.exponent H = p := (not_isCyclic_iff_exponent_eq_prime hp hH).1 h
  let _ : CommGroup H := IsPGroup.commGroupOfCardEqPrimeSq hH
  obtain ⟨n, ⟨e⟩⟩ := ElementaryAbelianClassification.exists_equiv_of_basis (p := p) (E := H)
    fun x => ex ▸ Monoid.pow_exponent_eq_one x
  have : p ^ n = p ^ 2 := by
    rw [← ElementaryAbelianClassification.card_power (p := p) n, ← hH]
    exact (Nat.card_congr e.toEquiv).symm
  obtain rfl := Nat.pow_right_injective hp.two_le this
  exact ⟨e.trans
    { piFinTwoEquiv fun _ => Multiplicative (ZMod p) with map_mul' := fun _ _ => rfl }⟩

/-- Two different subgroups of order `p` meet trivially. -/
theorem inf_eq_bot (hp : p.Prime) {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = p)
    (ne : P ≠ Q) : P ⊓ Q = ⊥ := by
  have : Finite P := Nat.finite_of_card_ne_zero (hP ▸ hp.ne_zero)
  have : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ hp.ne_zero)
  rcases (Nat.dvd_prime hp).1 (hP ▸ card_dvd_of_le (inf_le_left : P ⊓ Q ≤ P)) with h | h
  · exact card_eq_one.1 h
  · exact absurd ((eq_of_le_of_card_ge inf_le_left (hP.trans h.symm).le).symm.trans
      (eq_of_le_of_card_ge inf_le_right (hQ.trans h.symm).le)) ne

/-- The step from (c) to (a): a central subgroup `P₀` of order `p` and another subgroup `P` of order
`p` generate a copy of `C_p × C_p`. -/
theorem square_of_pair [Finite G] (hp : p.Prime) {P₀ P : Subgroup G} (central : P₀ ≤ center G)
    (h₀ : Nat.card P₀ = p) (h : Nat.card P = p) (ne : P ≠ P₀) :
    Nonempty (↥(P₀ ⊔ P) ≃* Square p) := by
  have := Fact.mk hp
  have : P₀.Normal := ⟨fun a ha g => by
    rw [mem_center_iff.1 (central ha) g, mul_inv_cancel_right]; exact ha⟩
  have meet := inf_eq_bot hp h₀ h ne.symm
  have card : Nat.card ↥(P₀ ⊔ P) = p ^ 2 := by
    -- `(a, b) ↦ ab` is a bijection from `P₀ × P`
    let f : P₀ × P → ↥(P₀ ⊔ P) := fun x =>
      ⟨x.1 * x.2, mul_mem (mem_sup_left x.1.2) (mem_sup_right x.2.2)⟩
    have bij : Function.Bijective f := by
      constructor
      · intro x y e
        have e : (x.1 : G) * x.2 = y.1 * y.2 := congrArg Subtype.val e
        have e' : (y.1 : G)⁻¹ * x.1 = y.2 * (x.2 : G)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
        have m : (y.1 : G)⁻¹ * x.1 ∈ P₀ ⊓ P :=
          ⟨P₀.mul_mem (P₀.inv_mem y.1.2) x.1.2, e' ▸ P.mul_mem y.2.2 (P.inv_mem x.2.2)⟩
        rw [meet, mem_bot] at m
        have h1 : (x.1 : G) = y.1 := (inv_mul_eq_one.1 m).symm
        rw [h1] at e
        exact Prod.ext (Subtype.ext h1) (Subtype.ext (mul_left_cancel e))
      · rintro ⟨g, hg⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.1 hg
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, h₀, h, sq]
  refine square_of_not_isCyclic hp card fun cyc => ?_
  obtain ⟨g, hg⟩ := cyc.exists_ofOrder_eq_natCard
  -- `(ab) ^ p = a ^ p b ^ p = e`
  have one : g ^ p = 1 := by
    obtain ⟨a, ha, b, hb, e⟩ := mem_sup_of_normal_left.1 g.2
    apply Subtype.ext
    have ab : Commute a b := (mem_center_iff.1 (central ha) b).symm
    have a1 : a ^ p = 1 := by
      have := pow_card_eq_one' (x := (⟨a, ha⟩ : P₀)); rw [h₀] at this
      exact congrArg Subtype.val this
    have b1 : b ^ p = 1 := by
      have := pow_card_eq_one' (x := (⟨b, hb⟩ : P)); rw [h] at this
      exact congrArg Subtype.val this
    rw [coe_pow, ← e, ab.mul_pow, a1, b1, mul_one, coe_one]
  have le := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one one)
  rw [hg, card] at le
  nlinarith [hp.two_le]

/-- grp.pgroups.every-abelian-subgroup-cyclic.proof-pair-with-a-central-subgroup. For a finite
`p`-group `G ≠ 1` the following are equivalent: (a) `G` has exactly one subgroup of order `p`;
(b) every abelian subgroup is cyclic; (c) no subgroup is isomorphic to `C_p × C_p`; (d) every
subgroup of order `p ^ 2` is cyclic. -/
theorem pair_with_a_central_subgroup [Finite G] [Nontrivial G] (hp : p.Prime) (hG : IsPGroup p G) :
    [∃! P : Subgroup G, Nat.card P = p,
      ∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsCyclic H,
      ¬ ∃ H : Subgroup G, Nonempty (H ≃* Square p),
      ∀ H : Subgroup G, Nat.card H = p ^ 2 → IsCyclic H].TFAE := by
  have := Fact.mk hp
  -- Cauchy: a nontrivial subgroup contains a subgroup of order `p`
  have cauchy (H : Subgroup G) (hH : H ≠ ⊥) : ∃ P ≤ H, Nat.card P = p := by
    have : Nontrivial H := (nontrivial_iff_ne_bot H).2 hH
    obtain ⟨n, hn, e⟩ := (IsPGroup.nontrivial_iff_card (hG.to_subgroup H)).1 this
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p (e ▸ dvd_pow_self p hn.ne')
    exact ⟨zpowers (x : G), zpowers_le.2 x.2, by rw [Nat.card_zpowers, orderOf_coe, hx]⟩
  tfae_have 1 → 2 := by
    rintro ⟨P, hP, uniq⟩ H comm
    by_cases hH : H = ⊥
    · subst hH; infer_instance
    let _ : CommGroup H :=
      { (inferInstance : Group H) with
        mul_comm := fun a b => Subtype.ext (comm a a.2 b b.2) }
    have : Nontrivial H := (nontrivial_iff_ne_bot H).2 hH
    obtain ⟨n, hn, e⟩ := (IsPGroup.nontrivial_iff_card (hG.to_subgroup H)).1 this
    obtain ⟨Q, hQ, hQp⟩ := cauchy H hH
    refine (AbelianUniqueSubgroupOfOrderP.p_th_power_map_has_kernel_of_order_p hp hn e).1
      ⟨Q.subgroupOf H, (Nat.card_congr (subgroupOfEquivOfLe hQ).toEquiv).trans hQp, ?_⟩
    intro R hR
    have hR' : R.map H.subtype = Q := by
      rw [uniq Q hQp]
      exact uniq _ ((Nat.card_congr
        (R.equivMapOfInjective _ H.subtype_injective).toEquiv).symm.trans hR)
    rw [← hR', subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]
  tfae_have 2 → 3 := by
    rintro h ⟨H, ⟨e⟩⟩
    have := h H fun a ha b hb => congrArg Subtype.val
      (e.injective (by rw [map_mul, map_mul, mul_comm]) :
        (⟨a, ha⟩ : H) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩)
    exact not_isCyclic_square hp (isCyclic_of_surjective e e.surjective)
  tfae_have 3 ↔ 4 := by
    constructor
    · intro h H hH
      by_contra hc
      exact h ⟨H, square_of_not_isCyclic hp hH hc⟩
    · rintro h ⟨H, ⟨e⟩⟩
      have := h H (by rw [Nat.card_congr e.toEquiv]; simp [Square, sq])
      exact not_isCyclic_square hp (isCyclic_of_surjective e e.surjective)
  tfae_have 3 → 1 := by
    intro h
    have hZ : center G ≠ ⊥ := (nontrivial_iff_ne_bot _).1 hG.center_nontrivial
    obtain ⟨P₀, central, h₀⟩ := cauchy _ hZ
    refine ⟨P₀, h₀, fun P hP => ?_⟩
    by_contra ne
    exact h ⟨P₀ ⊔ P, square_of_pair hp central h₀ hP ne⟩
  tfae_finish

end Arche.Lessons.PGroups.PairWithACentralSubgroup
