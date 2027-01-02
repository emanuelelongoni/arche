import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.Tactic

/-! # Sylow subgroups of a quotient -/

namespace Arche.Lessons.Catalogue.Sylow.QuotientInheritance

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {p : ℕ}

/-- `HN/N`, the image of the subgroup `HN` in the quotient `G/N`. -/
abbrev bar (N : Subgroup G) [N.Normal] (H : Subgroup G) : Subgroup (G ⧸ N) :=
  (H ⊔ N).map (QuotientGroup.mk' N)

/-- The conclusion of the theorem on Sylow subgroups of a quotient. -/
structure InQuotient (N : Subgroup G) [N.Normal] (P : Sylow p G) : Prop where
  /-- (a) `PN/N` is a Sylow `p`-subgroup of `G/N`. -/
  image : ∃ S : Sylow p (G ⧸ N), S.toSubgroup = bar N P.toSubgroup
  /-- (b) Every Sylow `p`-subgroup of `G/N` is `P'N/N` with `P'` a Sylow `p`-subgroup of `G`. -/
  every : ∀ X : Sylow p (G ⧸ N), ∃ P' : Sylow p G, X.toSubgroup = bar N P'.toSubgroup
  /-- (c) `n_p(G/N) = [G : N_G(PN)]`. -/
  count : Nat.card (Sylow p (G ⧸ N)) =
    (normalizer ((P.toSubgroup ⊔ N : Subgroup G) : Set G)).index
  /-- (c) `n_p(G/N)` divides `n_p(G)`. -/
  divides : Nat.card (Sylow p (G ⧸ N)) ∣ Nat.card (Sylow p G)
  /-- (d) `PN/N` is trivial exactly when `P ≤ N`. -/
  trivial_iff : bar N P.toSubgroup = ⊥ ↔ P.toSubgroup ≤ N
  /-- (d) This happens exactly when `p` does not divide `[G : N]`. -/
  le_iff : P.toSubgroup ≤ N ↔ ¬ p ∣ N.index
  /-- (d) Either every Sylow `p`-subgroup of `G` lies in `N` or none does. -/
  all_or_none : (∀ S : Sylow p G, S.toSubgroup ≤ N) ∨ ∀ S : Sylow p G, ¬ S.toSubgroup ≤ N

variable (N : Subgroup G) [N.Normal]

lemma bar_eq (H : Subgroup G) : bar N H = H.map (QuotientGroup.mk' N) := by
  rw [bar, Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]

/-- `g (HN) g⁻¹ = (g H g⁻¹) N`. -/
lemma conj_sup (H : Subgroup G) (g : G) :
    (H ⊔ N).map (MulAut.conj g).toMonoidHom = H.map (MulAut.conj g).toMonoidHom ⊔ N := by
  rw [Subgroup.map_sup]
  congr 1
  exact normal_iff_map_conj_eq.mp ‹_› g

/-- Conjugation in `G/N` is conjugation in `G` followed by the projection. -/
lemma conj_map (K : Subgroup G) (g : G) :
    (K.map (QuotientGroup.mk' N)).map (MulAut.conj (g : G ⧸ N)).toMonoidHom =
      (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' N) := by
  rw [map_map, map_map]
  congr 1

lemma trivial_iff_le (H : Subgroup G) : bar N H = ⊥ ↔ H ≤ N := by
  rw [bar_eq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- The index of `PN/N` in `G/N` is `[G : PN]`. -/
lemma index_bar (H : Subgroup G) : (bar N H).index = (H ⊔ N).index := by
  rw [index_map, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), index_top, mul_one,
    QuotientGroup.ker_mk', sup_assoc, sup_idem]

/-- Part (a), by orders. -/
lemma image_sylow [Finite G] [Fact p.Prime] (P : Sylow p G) :
    ∃ S : Sylow p (G ⧸ N), S.toSubgroup = bar N P.toSubgroup := by
  -- the image of the `p`-group `P`, so a `p`-group
  have hP : IsPGroup p (bar N P.toSubgroup) := by
    rw [bar_eq]; exact P.isPGroup.map _
  refine ⟨hP.toSylow fun h => P.not_dvd_index (h.trans ?_), rfl⟩
  rw [index_bar]
  exact index_dvd_of_le le_sup_left

/-- Conjugating `PN/N` by `gN`. -/
lemma smul_bar (P : Sylow p G) (S : Sylow p (G ⧸ N)) (hS : S.toSubgroup = bar N P.toSubgroup)
    (g : G) : ((g : G ⧸ N) • S).toSubgroup =
      ((P.toSubgroup ⊔ N).map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' N) := by
  rw [← conj_map, ← bar, ← hS]
  rfl

/-- Atom: `grp.sylow.sylow-of-quotient.proof-orders-and-conjugacy`. -/
theorem certificate [Finite G] (hp : p.Prime) (P : Sylow p G) : InQuotient N P := by
  have := Fact.mk hp
  obtain ⟨S, hS⟩ := image_sylow N P
  -- (b)
  have b : ∀ X : Sylow p (G ⧸ N), ∃ g : G, X = (g : G ⧸ N) • S := by
    intro X
    obtain ⟨q, hq⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy S X
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, hq⟩
  -- (c) the action of `G` on the Sylow subgroups of `G/N`
  let act : MulAction G (Sylow p (G ⧸ N)) :=
    MulAction.compHom (Sylow p (G ⧸ N)) (QuotientGroup.mk' N)
  have act_def (g : G) (X : Sylow p (G ⧸ N)) : g • X = (g : G ⧸ N) • X := rfl
  have stab : stabilizer G S = normalizer ((P.toSubgroup ⊔ N : Subgroup G) : Set G) := by
    ext g
    rw [mem_stabilizer_iff, act_def, Sylow.ext_iff, smul_bar N P S hS, hS,
      mem_normalizer_iff_map_conj_eq]
    -- subgroups of `G/N` correspond to the subgroups of `G` containing `N`
    constructor
    · intro h
      have h' := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
      rw [conj_sup, comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_assoc, sup_idem,
        sup_assoc, sup_idem] at h'
      exact (conj_sup N _ g).trans h'
    · intro h
      exact congrArg (Subgroup.map (QuotientGroup.mk' N)) h
  have c : Nat.card (Sylow p (G ⧸ N)) =
      (normalizer ((P.toSubgroup ⊔ N : Subgroup G) : Set G)).index := by
    have all : orbit G S = Set.univ := Set.eq_univ_of_forall fun X => by
      obtain ⟨g, hg⟩ := b X
      exact ⟨g, hg.symm⟩
    rw [← stab, index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G S), all]
    exact Nat.card_congr (Equiv.Set.univ _).symm
  have le : normalizer (P.toSubgroup : Set G) ≤
      normalizer ((P.toSubgroup ⊔ N : Subgroup G) : Set G) := by
    intro g hg
    have h : P.toSubgroup.map (MulAut.conj g).toMonoidHom = P.toSubgroup :=
      mem_normalizer_iff_map_conj_eq.mp hg
    exact mem_normalizer_iff_map_conj_eq.mpr ((conj_sup N _ g).trans (by rw [h]))
  -- (d)
  have d (R : Sylow p G) : R.toSubgroup ≤ N ↔ ¬ p ∣ N.index := by
    constructor
    · exact fun h hd => R.not_dvd_index (hd.trans (index_dvd_of_le h))
    · intro h
      obtain ⟨T, hT⟩ := image_sylow N R
      rw [← trivial_iff_le, ← hT, ← card_eq_one]
      obtain ⟨k, hk⟩ := T.isPGroup.exists_card_eq
      have hd : Nat.card T ∣ N.index := by
        rw [index_eq_card]; exact card_subgroup_dvd_card T.toSubgroup
      have hk0 : k = 0 := by
        by_contra hk0
        exact h ((dvd_pow_self p hk0).trans (hk ▸ hd))
      exact hk.trans (by rw [hk0, pow_zero])
  refine ⟨⟨S, hS⟩, fun X => ?_, c, ?_, trivial_iff_le N _, d P, ?_⟩
  · obtain ⟨g, rfl⟩ := b X
    refine ⟨g • P, ?_⟩
    rw [smul_bar N P S hS, conj_sup]
    rfl
  · rw [c, P.card_eq_index_normalizer]
    exact index_dvd_of_le le
  · by_cases h : p ∣ N.index
    · exact Or.inr fun R hR => (d R).mp hR h
    · exact Or.inl fun R => (d R).mpr h

end Arche.Lessons.Catalogue.Sylow.QuotientInheritance
