import Arche.Lessons.Catalogue.Sylow.SharedS04

/-! Groups of order 30: a cyclic normal subgroup of order 15 that holds everything of odd order. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderThirty

open Subgroup SharedS04 Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open scoped Pointwise

/-- The theorem on order `30`. -/
def Statement (G : Type*) [Group G] : Prop :=
  Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 ∧
  ∀ (P : Sylow 3 G) (Q : Sylow 5 G), ∃ H : Subgroup G,
    (H : Set G) = (P : Set G) * (Q : Set G) ∧ IsCyclic H ∧ H.Normal ∧ Nat.card H = 15 ∧
      H.index = 2 ∧ ∀ g : G, Odd (orderOf g) → g ∈ H

variable {G : Type*} [Group G] [Finite G]

lemma card3 (hG : Nat.card G = 30) (P : Sylow 3 G) : Nat.card P.toSubgroup = 3 := by
  simpa using sylowCard (p := 3) (n := 1) (m := 10) (by rw [hG]; rfl) (by decide) P

lemma card5 (hG : Nat.card G = 30) (P : Sylow 5 G) : Nat.card P.toSubgroup = 5 := by
  simpa using sylowCard (p := 5) (n := 1) (m := 6) (by rw [hG]; rfl) (by decide) P

/-- The order of the product of a subgroup of order `3` and one of order `5`. -/
lemma cardJoin (hG : Nat.card G = 30) (P : Sylow 3 G) (Q : Sylow 5 G)
    (h : ((P.toSubgroup ⊔ Q.toSubgroup : Subgroup G) : Set G) = (P : Set G) * (Q : Set G)) :
    Nat.card (P.toSubgroup ⊔ Q.toSubgroup : Subgroup G) = 15 := by
  have f := Arche.Lessons.Sylow.ConjugateAndCounted.productCard P.toSubgroup Q.toSubgroup
  have t : P.toSubgroup ⊓ Q.toSubgroup = ⊥ := (disjoint_of_coprime_natCard (by
    rw [card3 hG, card5 hG]; decide)).eq_bot
  rw [t, card_bot, mul_one, card3 hG, card5 hG] at f
  rw [← SetLike.coe_sort_coe, h]
  exact f

/-- Atom: `grp.sylow.order-30.proof-count-then-cyclic-15`. -/
theorem byCounting (G : Type*) [Group G] (hG : Nat.card G = 30) : Statement G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have n3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 10 :=
    values hG (by decide) (fun k => k = 1 ∨ k = 10) (by decide)
  have n5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 :=
    values hG (by decide) (fun k => k = 1 ∨ k = 6) (by decide)
  -- ten and six together would give `44` elements of order three or five
  have one : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 5 G) = 1 := by
    by_contra! no
    have e3 := elementsOfOrder (p := 3) (G := G) (card3 hG)
    have e5 := elementsOfOrder (p := 5) (G := G) (card5 hG)
    rw [n3.resolve_left no.1] at e3
    rw [n5.resolve_left no.2] at e5
    have d : Disjoint {g : G | orderOf g = 3} {g : G | orderOf g = 5} :=
      Set.disjoint_left.mpr fun g (a : orderOf g = 3) (b : orderOf g = 5) => by omega
    have u := Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ({g : G | orderOf g = 3} ∪ {g : G | orderOf g = 5})
    omega
  -- the product of any two of them is a subgroup of order `15` and index `2`, normal and cyclic
  have product : ∀ (P : Sylow 3 G) (Q : Sylow 5 G),
      ((P.toSubgroup ⊔ Q.toSubgroup : Subgroup G) : Set G) = (P : Set G) * (Q : Set G) := by
    intro P Q
    rcases one with h | h
    · have := normalOfOne h P
      exact normal_mul _ _
    · have := normalOfOne h Q
      exact mul_normal _ _
  have cyclic : ∀ (P : Sylow 3 G) (Q : Sylow 5 G),
      IsCyclic (P.toSubgroup ⊔ Q.toSubgroup : Subgroup G) := fun P Q =>
    cyclicFifteen (cardJoin hG P Q (product P Q))
  have two : ∀ (P : Sylow 3 G) (Q : Sylow 5 G), (P.toSubgroup ⊔ Q.toSubgroup).index = 2 := by
    intro P Q
    have m := card_mul_index (P.toSubgroup ⊔ Q.toSubgroup)
    rw [cardJoin hG P Q (product P Q), hG] at m
    omega
  -- a subgroup of `H` is characteristic in `H`, so normal in `G`
  have descend : ∀ H K : Subgroup G, IsCyclic H → H.index = 2 → K ≤ H → K.Normal := by
    intro H K cy ix le
    have : H.Normal := normal_of_index_eq_two ix
    have : (K.subgroupOf H).Characteristic := characteristicInCyclic _
    have n : ((K.subgroupOf H).map H.subtype).Normal := inferInstance
    rwa [subgroupOf_map_subtype, inf_eq_left.mpr le] at n
  obtain ⟨P₀⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q₀⟩ := Sylow.nonempty (p := 5) (G := G)
  have nP : P₀.toSubgroup.Normal := descend _ _ (cyclic P₀ Q₀) (two P₀ Q₀) le_sup_left
  have nQ : Q₀.toSubgroup.Normal := descend _ _ (cyclic P₀ Q₀) (two P₀ Q₀) le_sup_right
  have := P₀.unique_of_normal nP
  have := Q₀.unique_of_normal nQ
  refine ⟨Nat.card_unique, Nat.card_unique, fun P Q => ⟨_, product P Q, cyclic P Q,
    normal_of_index_eq_two (two P Q), cardJoin hG P Q (product P Q), two P Q, ?_⟩⟩
  -- an element of odd order is a square of one of its powers
  rintro g ⟨k, hk⟩
  have s : (g ^ (k + 1)) ^ 2 = g := by
    rw [← pow_mul, show (k + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  exact s ▸ sq_mem_of_index_two (two P Q) (g ^ (k + 1))

omit [Finite G] in
/-- Left multiplication by an element of order `2` is an odd permutation of `30` elements. -/
lemma oddTranslation [Fintype G] [DecidableEq G] (hG : Nat.card G = 30) (t : G)
    (ht : orderOf t = 2) : Equiv.Perm.sign (MulAction.toPermHom G G t) = -1 := by
  have sq : MulAction.toPermHom G G t ^ 2 = 1 := by
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have none : Fintype.card (Function.fixedPoints (MulAction.toPermHom G G t)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have : t * x = x := hx
    rw [mul_eq_right.mp this, orderOf_one] at ht
    omega
  rw [Equiv.Perm.sign_of_pow_two_eq_one sq, none, ← Nat.card_eq_fintype_card, hG]
  decide

/-- Atom: `grp.sylow.order-30.proof-index-two-subgroup`. -/
theorem byParity (G : Type*) [Group G] (hG : Nat.card G = 30) : Statement G := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  let s : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have st : s t = -1 := oddTranslation hG t ht
  have onto : Function.Surjective s := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one s⟩
    · exact ⟨t, st⟩
  let H := s.ker
  have two : H.index = 2 := by
    rw [index_ker, MonoidHom.range_eq_top.mpr onto, card_top]; simp
  have fifteen : Nat.card H = 15 := by
    have m := card_mul_index H
    rw [two, hG] at m
    omega
  have cyclic : IsCyclic H := cyclicFifteen fifteen
  -- a subgroup of odd order has trivial image in a group of order two
  have odd : ∀ S : Subgroup G, Odd (Nat.card S) → S ≤ H := by
    intro S hS
    have a : Nat.card (S.map s) ∣ Nat.card S := card_map_dvd S s
    have b : Nat.card (S.map s) ∣ 2 := by
      have := card_subgroup_dvd_card (S.map s)
      simpa using this
    have : S.map s = ⊥ := eq_bot_of_card_eq _
      (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr hS) a b)
    exact (map_eq_bot_iff S).mp this
  have hP : ∀ P : Sylow 3 G, P.toSubgroup ≤ H := fun P => odd _ (by rw [card3 hG]; decide)
  have hQ : ∀ Q : Sylow 5 G, Q.toSubgroup ≤ H := fun Q => odd _ (by rw [card5 hG]; decide)
  -- a cyclic group has one subgroup of each order
  have only : ∀ K L : Subgroup G, K ≤ H → L ≤ H → Nat.card K = Nat.card L → K = L := by
    intro K L hK hL c
    have e : K.subgroupOf H = L.subgroupOf H := by
      rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe hL).toEquiv, c]
    have := congrArg (map H.subtype) e
    rwa [subgroupOf_map_subtype, subgroupOf_map_subtype, inf_eq_left.mpr hK,
      inf_eq_left.mpr hL] at this
  have n3 : Nat.card (Sylow 3 G) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun P Q => Sylow.ext (only _ _ (hP P) (hP Q) (by rw [card3 hG, card3 hG]))⟩, Sylow.nonempty⟩
  have n5 : Nat.card (Sylow 5 G) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun P Q => Sylow.ext (only _ _ (hQ P) (hQ Q) (by rw [card5 hG, card5 hG]))⟩, Sylow.nonempty⟩
  refine ⟨n3, n5, fun P Q => ⟨H, ?_, cyclic, inferInstance, fifteen, two, fun g hg => ?_⟩⟩
  · have := normalOfOne n3 P
    have product : ((P.toSubgroup ⊔ Q.toSubgroup : Subgroup G) : Set G) =
      (P : Set G) * (Q : Set G) := normal_mul _ _
    rw [← product, eq_of_le_of_card_ge (sup_le (hP P) (hQ Q))
      (by rw [cardJoin hG P Q product, fifteen])]
  · exact odd (zpowers g) (by rwa [Nat.card_zpowers]) (mem_zpowers g)

end Arche.Lessons.Catalogue.Sylow.OrderThirty
