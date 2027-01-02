import Arche.Lessons.Catalogue.Sylow.PrimeTimesPrimePower
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Groups of order `p ^ 2 * q`: a normal Sylow subgroup, by counting elements and by arithmetic. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderPSquaredQ

open SharedS05

variable {G : Type*} [Group G] {p q : ℕ}

private theorem coprime_facts (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ q ∣ p ^ 2 ∧ ¬ p ∣ q :=
  ⟨fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm,
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)⟩

/-- The count of the larger prime `q` is `1` or `p ^ 2`. -/
private theorem two_values (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p ^ 2 * q) :
    Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = p ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  obtain ⟨h1, h2⟩ := counting (k := 1) (by rw [hG, pow_one]) (coprime_facts hp hq hpq.ne).1
  obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow hp).mp h1
  interval_cases i
  · exact Or.inl (by simpa using h)
  · rw [pow_one] at h
    exact absurd (h ▸ h2) (not_one_mod hp.one_lt hpq)
  · exact Or.inr h

/-- If one of the two counts is `1`, there is a normal Sylow subgroup other than `1` and `G`,
and `G` is not simple. -/
private theorem consequences (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q)
    (h : Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow q G) = 1) :
    ((∃ P : Sylow p G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤) ∨
      ∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤) ∧
    ¬ IsSimpleGroup G := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  obtain ⟨c1, c2⟩ := coprime_facts hp hq hne
  have h1 : (∃ P : Sylow p G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧
      (P : Subgroup G) ≠ ⊤) ∨
      ∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤ := by
    rcases h with h | h
    · left
      obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
      obtain ⟨o, i⟩ := order_index (k := 2) (by rw [hG, mul_comm]) c2 P
      refine ⟨P, (normal_iff_count P).mpr h, fun e => ?_, fun e => ?_⟩
      · have o' : Nat.card (P : Subgroup G) = p ^ 2 := o
        rw [e, Subgroup.card_bot] at o'
        exact absurd o'.symm (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
      · rw [e, Subgroup.index_top] at i
        exact hq.one_lt.ne i
    · right
      obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
      obtain ⟨o, i⟩ := order_index (k := 1) (by rw [hG, pow_one]) c1 Q
      refine ⟨Q, (normal_iff_count Q).mpr h, fun e => ?_, fun e => ?_⟩
      · have o' : Nat.card (Q : Subgroup G) = q ^ 1 := o
        rw [e, Subgroup.card_bot, pow_one] at o'
        exact hq.one_lt.ne o'
      · rw [e, Subgroup.index_top] at i
        exact absurd i.symm (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
  refine ⟨h1, fun hs => ?_⟩
  rcases h1 with ⟨P, n, a, b⟩ | ⟨P, n, a, b⟩
  · exact (n.eq_bot_or_eq_top).elim a b
  · exact (n.eq_bot_or_eq_top).elim a b

/-- With `p ^ 2` Sylow `q`-subgroups, the elements of order `q` leave exactly `p ^ 2` others, and
each Sylow `p`-subgroup is the set of these others. -/
private theorem no_room (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) (h : Nat.card (Sylow q G) = p ^ 2) :
    Nat.card (Sylow p G) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  obtain ⟨c1, c2⟩ := coprime_facts hp hq hne
  let S : Set G := {g | orderOf g = q}
  have h1 : S.ncard = p ^ 2 * (q - 1) := by
    have := count_prime_order (G := G) hq
    rw [← sylow_count_eq hG c1, h] at this
    exact this
  have h2 : Sᶜ.ncard = p ^ 2 := by
    have e := Set.ncard_add_ncard_compl S
    rw [h1, hG] at e
    have e2 : p ^ 2 * q = p ^ 2 * (q - 1) + p ^ 2 := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_lt.le]
    omega
  have h3 (P : Sylow p G) : ((P : Subgroup G) : Set G) = Sᶜ := by
    have o : Nat.card (P : Subgroup G) = p ^ 2 :=
      (order_index (k := 2) (by rw [hG, mul_comm]) c2 P).1
    apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
    · intro g hg hs
      have d := (P : Subgroup G).orderOf_dvd_natCard hg
      rw [o, show orderOf g = q from hs] at d
      exact c1 d
    · rw [h2, ← o]
      exact (Nat.card_coe_set_eq _).le
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun A B => Sylow.ext (SetLike.coe_injective ((h3 A).trans (h3 B).symm))⟩, ⟨P⟩⟩

/-- Proof A: count the elements of order `q`.
Atom: `grp.sylow.order-p2q.proof-count-elements`. -/
theorem by_counting_elements (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    (q < p → Nat.card (Sylow p G) = 1) ∧
    (p < q → Nat.card (Sylow q G) = 1 ∨
      (Nat.card (Sylow q G) = p ^ 2 ∧ Nat.card (Sylow p G) = 1)) ∧
    ((∃ P : Sylow p G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤) ∨
      ∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤) ∧
    ¬ IsSimpleGroup G := by
  have a : q < p → Nat.card (Sylow p G) = 1 := fun h =>
    (PrimeTimesPrimePower.by_counting hq hp h one_le_two (by rw [hG, mul_comm])).1
  have b : p < q → Nat.card (Sylow q G) = 1 ∨
      (Nat.card (Sylow q G) = p ^ 2 ∧ Nat.card (Sylow p G) = 1) := fun h =>
    (two_values hp hq h hG).imp id fun e => ⟨e, no_room hp hq hne hG e⟩
  refine ⟨a, b, consequences hp hq hne hG ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact (b h).symm.imp And.right id
  · exact Or.inl (a h)

/-- `n_q = p ^ 2` with `p < q` forces `p = 2` and `q = 3`. -/
theorem only_twelve (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : p ^ 2 ≡ 1 [MOD q]) :
    p = 2 ∧ q = 3 := by
  have h1 : q ∣ p ^ 2 - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp h.symm
  have h2 : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
  have hp2 := hp.two_le
  rw [h2, hq.dvd_mul] at h1
  have h3 : q ∣ p + 1 := h1.resolve_right fun d => by
    have := Nat.le_of_dvd (by omega) d
    omega
  have h4 : q = p + 1 := le_antisymm (Nat.le_of_dvd (by omega) h3) hpq
  rcases hp.eq_two_or_odd with h5 | h5
  · exact ⟨h5, by omega⟩
  · rcases hq.eq_two_or_odd with h6 | h6 <;> omega

/-- A group of order `12` with four Sylow `3`-subgroups is `A_4`, by its action on them. -/
theorem alternating_of_four [Finite G] (hG : Nat.card G = 12) (h : Nat.card (Sylow 3 G) = 4) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- each Sylow 3-subgroup is its own normaliser
  have o (P : Sylow 3 G) : Nat.card (P : Subgroup G) = 3 :=
    (order_index (k := 1) (m := 4) (by omega) (by decide) P).1
  have self (P : Sylow 3 G) : (P : Subgroup G) = Subgroup.normalizer ((P : Subgroup G) : Set G) := by
    apply Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
    have e := (Subgroup.normalizer ((P : Subgroup G) : Set G)).card_mul_index
    have i : (Subgroup.normalizer ((P : Subgroup G) : Set G)).index = 4 :=
      P.card_eq_index_normalizer.symm.trans h
    rw [i, hG] at e
    rw [o P]
    omega
  -- the kernel lies in all of them, so it is trivial
  let f : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
  have inP (g : G) (hg : f g = 1) (P : Sylow 3 G) : g ∈ (P : Subgroup G) := by
    have e : g • P = P := congrArg (fun s : Equiv.Perm (Sylow 3 G) => s P) hg
    rw [self P]
    exact Sylow.smul_eq_iff_mem_normalizer.mp e
  have : Nontrivial (Sylow 3 G) := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  obtain ⟨P, Q, hPQ⟩ := exists_pair_ne (Sylow 3 G)
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra h1
    exact hPQ (Sylow.ext ((generates Nat.prime_three (o P) (inP g hg P) h1).2.symm.trans
      (generates Nat.prime_three (o Q) (inP g hg Q) h1).2))
  -- number the four subgroups; the image has order 12 and index 2
  let n : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq h
  let F : G →* Equiv.Perm (Fin 4) := (n.permCongrHom.toMonoidHom).comp f
  have Finj : Function.Injective F := n.permCongrHom.injective.comp inj
  have c : Nat.card F.range = 12 := by
    rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective Finj).toEquiv).symm
  have idx : F.range.index = 2 := by
    have e := F.range.card_mul_index
    rw [c, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at e
    have : Nat.factorial 4 = 24 := rfl
    omega
  exact ⟨(MonoidHom.ofInjective Finj).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two idx))⟩

private theorem card_four : Nat.card (Fin 4) = 4 := by simp

/-- The double transpositions of `A_4` and the identity form a normal subgroup of order `4`, so
the Sylow `2`-subgroup of a group isomorphic to `A_4` is unique. -/
theorem one_sylow_two [Finite G] (hG : Nat.card G = 12) (e : G ≃* alternatingGroup (Fin 4)) :
    Nat.card (Sylow 2 G) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := (alternatingGroup.kleinFour (Fin 4)).comap e.toMonoidHom
  have hV : V.Normal := (alternatingGroup.normal_kleinFour card_four).comap _
  have cV : Nat.card V = 4 := by
    rw [← alternatingGroup.kleinFour_card_of_card_eq_four card_four]
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have oP : Nat.card P = 2 ^ 2 := (order_index (k := 2) (m := 3) (by omega) (by decide) P).1
  have hc : Nat.card V = 2 ^ (Nat.card G).factorization 2 := by
    rw [← P.card_eq_multiplicity, oP, cV]; rfl
  refine (normal_iff_count (Sylow.ofCard V hc)).mp ?_
  rwa [Sylow.coe_ofCard]

/-- The eight `3`-cycles of `A_4` generate four subgroups of order `3`. -/
theorem alternating_counts : Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c := alternatingGroup.card_of_card_eq_four card_four
  refine ⟨c, ?_, one_sylow_two c (MulEquiv.refl _)⟩
  have h1 : Nat.card {g : alternatingGroup (Fin 4) // orderOf g = 3} = 8 := by
    have e : ∀ g : alternatingGroup (Fin 4), orderOf g = 3 ↔ g ^ 3 = 1 ∧ g ≠ 1 := by
      intro g
      constructor
      · intro h
        refine ⟨h ▸ pow_orderOf_eq_one g, ?_⟩
        rintro rfl
        simp at h
      · rintro ⟨h, h'⟩
        exact orderOf_eq_prime h h'
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  have h2 := count_prime_order (G := alternatingGroup (Fin 4)) Nat.prime_three
  rw [sylow_count_eq (m := 4) c (by decide)]
  omega

/-- The Sylow `2`-subgroups of the dihedral group of order `20` are not normal. -/
theorem dihedral_ten : Nat.card (DihedralGroup 10) = 2 ^ 2 * 5 ∧
    ∀ P : Sylow 2 (DihedralGroup 10), ¬ (P : Subgroup (DihedralGroup 10)).Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c : Nat.card (DihedralGroup 10) = 2 ^ 2 * 5 := by rw [DihedralGroup.nat_card]; rfl
  refine ⟨c, fun P hP => ?_⟩
  have o : Nat.card (P : Subgroup (DihedralGroup 10)) = 2 ^ 2 :=
    (order_index (k := 2) (m := 5) (by omega) (by decide) P).1
  have u := (Nat.card_eq_one_iff_unique.mp ((normal_iff_count P).mp hP)).1
  have hs (i : ZMod 10) : DihedralGroup.sr i ∈ (P : Subgroup (DihedralGroup 10)) := by
    have : IsPGroup 2 (Subgroup.zpowers (DihedralGroup.sr i)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, pow_one])
    obtain ⟨Q, hQ⟩ := this.exists_le_sylow
    rw [Subsingleton.elim P Q]
    exact hQ (Subgroup.mem_zpowers _)
  have hr : DihedralGroup.r (1 : ZMod 10) ∈ (P : Subgroup (DihedralGroup 10)) := by
    have := (P : Subgroup (DihedralGroup 10)).mul_mem (hs 0) (hs 1)
    simpa using this
  have d := (P : Subgroup (DihedralGroup 10)).orderOf_dvd_natCard hr
  rw [o, DihedralGroup.orderOf_r_one] at d
  revert d
  decide

/-- Proof B: the arithmetic leaves only order `12`, where the group is `A_4`.
Atom: `grp.sylow.order-p2q.proof-arithmetic-down-to-12`. -/
theorem by_arithmetic (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    (Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow q G) = 1) ∧
    (q < p → Nat.card (Sylow p G) = 1) ∧
    (p < q → Nat.card (Sylow q G) = 1 ∨
      (Nat.card (Sylow q G) = p ^ 2 ∧ Nat.card (Sylow p G) = 1)) ∧
    ((∃ P : Sylow p G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤) ∨
      ∃ Q : Sylow q G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤) ∧
    ¬ IsSimpleGroup G ∧
    -- the second alternative occurs only in order 12
    (p < q → Nat.card (Sylow q G) = p ^ 2 →
      p = 2 ∧ q = 3 ∧ Nonempty (G ≃* alternatingGroup (Fin 4))) ∧
    -- and `A_4` realises it
    (Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 2 ^ 2 ∧
      Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 ∧
      ∀ P : Sylow 3 (alternatingGroup (Fin 4)),
        ¬ (P : Subgroup (alternatingGroup (Fin 4))).Normal) ∧
    -- in the dihedral group of order 20 the Sylow 2-subgroups are not normal
    (Nat.card (DihedralGroup 10) = 2 ^ 2 * 5 ∧
      ∀ P : Sylow 2 (DihedralGroup 10), ¬ (P : Subgroup (DihedralGroup 10)).Normal) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  have a : q < p → Nat.card (Sylow p G) = 1 := fun h =>
    (PrimeTimesPrimePower.by_counting hq hp h one_le_two (by rw [hG, mul_comm])).1
  have x : p < q → Nat.card (Sylow q G) = p ^ 2 →
      p = 2 ∧ q = 3 ∧ Nonempty (G ≃* alternatingGroup (Fin 4)) := by
    intro h e
    have h2 := (counting (G := G) (q := q) (k := 1) (by rw [hG, pow_one])
      (coprime_facts hp hq hne).1).2
    obtain ⟨rfl, rfl⟩ := only_twelve hp hq h (e ▸ h2)
    exact ⟨rfl, rfl, alternating_of_four hG e⟩
  have b : p < q → Nat.card (Sylow q G) = 1 ∨
      (Nat.card (Sylow q G) = p ^ 2 ∧ Nat.card (Sylow p G) = 1) := fun h =>
    (two_values hp hq h hG).imp id fun e => by
      obtain ⟨rfl, rfl, ⟨f⟩⟩ := x h e
      exact ⟨e, one_sylow_two hG f⟩
  have one : Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow q G) = 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (b h).symm.imp And.right id
    · exact Or.inl (a h)
  obtain ⟨n, s⟩ := consequences hp hq hne hG one
  obtain ⟨a1, a2, a3⟩ := alternating_counts
  refine ⟨one, a, b, n, s, x, ⟨a1, a2, a3, fun P hP => ?_⟩, dihedral_ten⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := (normal_iff_count P).mp hP
  omega

end Arche.Lessons.Catalogue.Sylow.OrderPSquaredQ
