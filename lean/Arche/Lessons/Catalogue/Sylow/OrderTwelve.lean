import Arche.Lessons.Catalogue.Sylow.SharedS04

/-! Groups of order 12: at least one Sylow number is 1, and if there is more than one Sylow `3`-subgroup, the group is
isomorphic to `A₄`. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderTwelve

open Subgroup SharedS04 Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-- The theorem on order `12`. In part 2, for every numbering `e` of the Sylow `3`-subgroups the
conjugation action, written with these numbers, is injective and its image is `A₄`. -/
def Statement (G : Type*) [Group G] : Prop :=
  (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 3 G) = 1) ∧
  (Nat.card (Sylow 3 G) ≠ 1 →
    Nat.card (Sylow 3 G) = 4 ∧
    (∀ P : Sylow 3 G, normalizer (P : Set G) = P.toSubgroup) ∧
    (∀ e : Sylow 3 G ≃ Fin 4, Function.Injective (numbered (G := G) e) ∧
      (numbered (G := G) e).range = alternatingGroup (Fin 4)) ∧
    Nonempty (G ≃* alternatingGroup (Fin 4)))

variable {G : Type*} [Group G] [Finite G]

lemma card3 (hG : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  simpa using sylowCard (p := 3) (n := 1) (m := 4) (by rw [hG]; rfl) (by decide) P

/-- The number of Sylow `3`-subgroups divides `4` and is `1` modulo `3`. -/
lemma four (hG : Nat.card G = 12) (h : Nat.card (Sylow 3 G) ≠ 1) : Nat.card (Sylow 3 G) = 4 :=
  values hG (by decide) (fun k => k ≠ 1 → k = 4) (by decide) h

/-- As many Sylow `3`-subgroups as the index allows: each is its own normaliser. -/
lemma selfNormalising (hG : Nat.card G = 12) (h : Nat.card (Sylow 3 G) = 4) (P : Sylow 3 G) :
    normalizer (P : Set G) = P.toSubgroup := by
  have m := normaliserCard P
  rw [h, hG] at m
  have c : Nat.card (normalizer (P : Set G)) = 3 := by
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide) ?_
    exact m
  exact (eq_of_le_of_card_ge le_normalizer (c.trans (card3 hG P).symm).le).symm

/-- What is left when the numbered action is known to be faithful. -/
lemma finish (hG : Nat.card G = 12)
    (faithful : Nat.card (Sylow 3 G) = 4 → ∀ e : Sylow 3 G ≃ Fin 4,
      Function.Injective (numbered (G := G) e) ∧
        (numbered (G := G) e).range = alternatingGroup (Fin 4)) : Statement G := by
  have iso : Nat.card (Sylow 3 G) ≠ 1 → Nonempty (G ≃* alternatingGroup (Fin 4)) := by
    intro h
    obtain ⟨inj, im⟩ := faithful (four hG h) (Finite.equivFinOfCardEq (four hG h))
    exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr im)⟩
  refine ⟨?_, fun h => ⟨four hG h, selfNormalising hG (four hG h), faithful (four hG h), iso h⟩⟩
  by_cases h : Nat.card (Sylow 3 G) = 1
  · exact Or.inr h
  · exact Or.inl (oneSylowTwo (iso h).some)

/-- Atom: `grp.sylow.order-12.proof-act-on-four-sylows`. -/
theorem byFourSylows (G : Type*) [Group G] (hG : Nat.card G = 12) : Statement G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine finish hG fun h e => ?_
  have inj : Function.Injective (numbered (G := G) e) := by
    refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
    -- `g` normalises every Sylow `3`-subgroup, so it lies in all of them
    have all : ∀ P : Sylow 3 G, g ∈ P.toSubgroup := by
      intro P
      rw [← selfNormalising hG h P]
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      have := Equiv.congr_fun hg (e P)
      rw [numbered_apply, Equiv.symm_apply_apply] at this
      exact e.injective this
    -- two different subgroups of order `3` meet in the identity
    have : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨P, Q, ne⟩ := exists_pair_ne (Sylow 3 G)
    by_contra g1
    have ord : ∀ R : Sylow 3 G, zpowers g = R.toSubgroup := by
      intro R
      have d : orderOf g ∣ 3 := by
        have := card_dvd_of_le (zpowers_le.mpr (all R))
        rwa [Nat.card_zpowers, show Nat.card R.toSubgroup = 3 from card3 hG R] at this
      have o : orderOf g = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ d).resolve_left
        fun h => g1 (orderOf_eq_one_iff.mp h)
      refine eq_of_le_of_card_ge (zpowers_le.mpr (all R)) ?_
      rw [Nat.card_zpowers, o]
      exact (card3 hG R).le
    exact ne (Sylow.ext ((ord P).symm.trans (ord Q)))
  exact ⟨inj, imageA4 hG _ inj⟩

/-- Atom: `grp.sylow.order-12.proof-act-on-cosets`. -/
theorem byCosets (G : Type*) [Group G] (hG : Nat.card G = 12) : Statement G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine finish hG fun h e => ?_
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  have cP : Nat.card P.toSubgroup = 3 := card3 hG P
  -- `P` is not normal, since there are four Sylow `3`-subgroups
  have notNormal : ¬ P.toSubgroup.Normal := by
    intro n
    have m := normaliserCard P
    rw [show normalizer (P : Set G) = ⊤ from normalizer_eq_top_iff.mpr n, card_top, h, hG] at m
    omega
  -- so its core is trivial and the action on the cosets is faithful
  have core : P.toSubgroup.normalCore = ⊥ := by
    have d := card_dvd_of_le P.toSubgroup.normalCore_le
    rw [cP] at d
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ d with c | c
    · exact eq_bot_of_card_eq _ c
    · refine absurd ?_ notNormal
      rw [← eq_of_le_of_card_ge P.toSubgroup.normalCore_le (by rw [c, cP])]
      exact normalCore_normal _
  have cosets : Function.Injective (MulAction.toPermHom G (G ⧸ P.toSubgroup)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← normalCore_eq_ker, core]
  -- `gP ↦ gPg⁻¹` is a bijection from the cosets to the Sylow `3`-subgroups
  let β : G ⧸ P.toSubgroup → Sylow 3 G := Quotient.lift (fun g : G => g • P) (by
    intro a b hab
    have hab : a⁻¹ * b ∈ P.toSubgroup := QuotientGroup.leftRel_apply.mp hab
    rw [← selfNormalising hG h P] at hab
    have := Sylow.smul_eq_iff_mem_normalizer.mpr hab
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm)
  have βmk : ∀ g : G, β (g : G ⧸ P.toSubgroup) = g • P := fun _ => rfl
  have carry : ∀ (g : G) (x : G ⧸ P.toSubgroup), β (g • x) = g • β x := by
    intro g x
    induction x using QuotientGroup.induction_on with
    | _ a => exact mul_smul g a P
  have bij : Function.Bijective β := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with
      | _ a =>
        induction y using QuotientGroup.induction_on with
        | _ b =>
          intro hab
          rw [βmk, βmk] at hab
          apply QuotientGroup.eq.mpr
          rw [← selfNormalising hG h P]
          apply Sylow.smul_eq_iff_mem_normalizer.mp
          rw [mul_smul, ← hab, inv_smul_smul]
    · intro Q
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      exact ⟨g, hg⟩
  let b : G ⧸ P.toSubgroup ≃ Sylow 3 G := Equiv.ofBijective β bij
  -- number the cosets as the subgroups are numbered
  have cosetsInj : Function.Injective (numbered (G := G) (b.trans e)) :=
    ((b.trans e).permCongrHom.injective).comp cosets
  have image := imageA4 hG _ cosetsInj
  have same : numbered (G := G) (b.trans e) = numbered (G := G) e := by
    ext g i
    rw [numbered_apply, numbered_apply]
    have : b (g • b.symm (e.symm i)) = g • e.symm i :=
      (carry g _).trans (congrArg (g • ·) (b.apply_symm_apply _))
    exact congrArg (fun x => ((e x : Fin 4) : ℕ)) this
  rw [same] at cosetsInj image
  exact ⟨cosetsInj, image⟩

end Arche.Lessons.Catalogue.Sylow.OrderTwelve
