import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table

namespace Arche.Lessons.Astra.SylowSylowSubgroups2.Exercises

open Equiv Equiv.Perm

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

def PElement (p : ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ orderOf g = p ^ k

def E (p : ℕ) (G : Type*) [Group G] : Set G := {g | g = 1 ∨ PElement p g}

omit [Finite G] in
private theorem mem_E_of_pGroup [Fact p.Prime] {L : Subgroup G} (hL : IsPGroup p L)
    {g : G} (hg : g ∈ L) : g ∈ E p G := by
  by_cases h : g = 1
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := hL.exists_orderOf_eq_pow (⟨g, hg⟩ : L)
    rw [← Subgroup.orderOf_coe] at hk
    have hpos : 1 ≤ k := by
      by_contra hn
      have hk0 : k = 0 := by omega
      exact h (orderOf_eq_one_iff.mp (by simpa [hk0] using hk))
    exact Or.inr ⟨k, hpos, hk⟩

omit [Finite G] in
theorem p_element_mem_of_prime_to_index (hp : p.Prime) (N : Subgroup G) [N.Normal]
    (hn : ¬ p ∣ N.index) (g : G) (hg : PElement p g) : g ∈ N := by
  obtain ⟨k, _, hk⟩ := hg
  let q := QuotientGroup.mk' N
  have hdPow : orderOf (q g) ∣ p ^ k := by
    rw [← hk]
    exact orderOf_map_dvd q g
  have hdIndex : orderOf (q g) ∣ N.index := orderOf_dvd_natCard (q g)
  have hc : Nat.Coprime (p ^ k) N.index := (hp.coprime_pow_of_not_dvd hn).symm
  have hd := Nat.dvd_gcd hdPow hdIndex
  rw [show Nat.gcd (p ^ k) N.index = 1 from hc] at hd
  have ho : orderOf (q g) = 1 := Nat.dvd_one.mp hd
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp ho)

omit [Finite G] in
theorem p_subgroup_le_of_prime_to_index (hp : p.Prime) (N : Subgroup G) [N.Normal]
    (hn : ¬ p ∣ N.index) (L : Subgroup G) (hL : IsPGroup p L) : L ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  intro g hg
  rcases mem_E_of_pGroup hL hg with he | hpelt
  · exact he.symm ▸ N.one_mem
  · exact p_element_mem_of_prime_to_index hp N hn g hpelt

private noncomputable def restrictSylow (N : Subgroup G)
    (hN : ∀ P : Sylow p G, (P : Subgroup G) ≤ N) : Sylow p G ≃ Sylow p N :=
  Equiv.ofBijective (fun P => P.subtype (hN P)) ⟨fun _ _ h => Sylow.subtype_injective h, by
    intro Q
    obtain ⟨P, hP⟩ := Q.exists_comap_subtype_eq
    exact ⟨P, Sylow.ext hP⟩⟩

omit [Finite G] in
theorem sylows_of_prime_to_index (hp : p.Prime) (N : Subgroup G) [N.Normal]
    (hn : ¬ p ∣ N.index) :
    (∀ g : G, PElement p g → g ∈ N) ∧
    (∀ L : Subgroup G, IsPGroup p L → L ≤ N) ∧
    Set.range (fun Q : Sylow p N => Q.toSubgroup.map N.subtype) =
      Set.range (fun P : Sylow p G => P.toSubgroup) ∧
    Nat.card (Sylow p N) = Nat.card (Sylow p G) := by
  let hN (P : Sylow p G) : (P : Subgroup G) ≤ N :=
    p_subgroup_le_of_prime_to_index hp N hn _ P.isPGroup
  let e : Sylow p G ≃ Sylow p N := restrictSylow N hN
  have hm (P : Sylow p G) : (e P).toSubgroup.map N.subtype = P.toSubgroup :=
    Subgroup.map_subgroupOf_eq_of_le (hN P)
  refine ⟨p_element_mem_of_prime_to_index hp N hn,
    p_subgroup_le_of_prime_to_index hp N hn, ?_, Nat.card_congr e.symm⟩
  ext L
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨P, rfl⟩ := e.surjective Q
    exact ⟨P, (hm P).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨e P, hm P⟩

theorem a4_and_s4 :
    Set.range (fun Q : Sylow 3 (alternatingGroup (Fin 4)) =>
      Q.toSubgroup.map (alternatingGroup (Fin 4)).subtype) =
      Set.range (fun P : Sylow 3 (Perm (Fin 4)) => P.toSubgroup) ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    Nat.card (Sylow 3 (Perm (Fin 4))) = 4 := by
  have hn : ¬ 3 ∣ (alternatingGroup (Fin 4)).index := by
    rw [alternatingGroup.index_eq_two]
    decide
  obtain ⟨_, _, he, hc⟩ :=
    sylows_of_prime_to_index (by decide : Nat.Prime 3) (alternatingGroup (Fin 4)) hn
  have hs := Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table.table.2.2.2.2.2.1
  exact ⟨he, hc.trans hs, hs⟩

omit [Finite G] in
theorem sylow_union (hp : p.Prime) :
    (⋃ P : Sylow p G, (P : Set G)) = E p G := by
  have : Fact p.Prime := ⟨hp⟩
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨P, hg⟩
    exact mem_E_of_pGroup P.isPGroup hg
  · rintro (he | ⟨k, _, hk⟩)
    · obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
      exact ⟨P, he.symm ▸ P.toSubgroup.one_mem⟩
    · have h : IsPGroup p (Subgroup.zpowers g) :=
        IsPGroup.of_card ((Nat.card_zpowers g).trans hk)
      obtain ⟨P, hP⟩ := h.exists_le_sylow
      exact ⟨P, hP (Subgroup.mem_zpowers _)⟩

private theorem subgroup_of_E_is_pGroup (hp : p.Prime) (L : Subgroup G)
    (hL : (L : Set G) = E p G) : IsPGroup p L := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply isPGroup_iff_card_dvd_pow.mpr
  apply (Nat.exists_dvd_pow_iff Nat.card_pos.ne' hp.ne_zero).mpr
  intro q hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hprime⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q (Nat.dvd_of_mem_primeFactors hq)
  have hg' : orderOf (g : G) = q := (Subgroup.orderOf_coe g).trans hg
  have hm : (g : G) ∈ E p G := by
    rw [← hL]
    exact g.property
  rcases hm with he | ⟨k, _, hk⟩
  · rw [he, orderOf_one] at hg'
    exact (hprime.ne_one hg'.symm).elim
  · have hd : q ∣ p ^ k := by rw [← hk, hg']
    exact hprime.mem_primeFactors' (hprime.dvd_of_dvd_pow hd)

theorem E_is_subgroup_iff_unique (hp : p.Prime) :
    (∃ L : Subgroup G, (L : Set G) = E p G) ↔ Nat.card (Sylow p G) = 1 := by
  constructor
  · rintro ⟨L, hL⟩
    have hLp := subgroup_of_E_is_pGroup hp L hL
    have he (P : Sylow p G) : P.toSubgroup = L := by
      symm
      apply P.maximal_isPGroup.eq_of_ge hLp
      intro g hg
      change g ∈ (L : Set G)
      rw [hL, ← sylow_union hp]
      exact Set.mem_iUnion.mpr ⟨P, hg⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun P Q => Sylow.ext ((he P).trans (he Q).symm)⟩, inferInstance⟩
  · intro hn
    obtain ⟨hsub, ⟨P⟩⟩ := Nat.card_eq_one_iff_unique.mp hn
    refine ⟨P.toSubgroup, ?_⟩
    rw [← sylow_union hp]
    ext g
    rw [Set.mem_iUnion]
    exact ⟨fun hg => ⟨P, hg⟩, fun ⟨Q, hg⟩ => hsub.elim Q P ▸ hg⟩

abbrev S3 := Perm (Fin 3)
def E3 : Finset S3 := {1, swap 0 1, swap 0 2, swap 1 2}

theorem s3_example :
    E 2 S3 = (E3 : Set S3) ∧ (E 2 S3).ncard = 4 ∧
    ¬ (∃ L : Subgroup S3, (L : Set S3) = E 2 S3) ∧
    Nat.card (Sylow 2 S3) = 3 := by
  have hcard : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hsquare : ∀ g : S3, g ∈ E3 ↔ g ^ 2 = 1 := by decide +kernel
  have hE : E 2 S3 = (E3 : Set S3) := by
    ext g
    change (g = 1 ∨ PElement 2 g) ↔ g ∈ E3
    rw [hsquare]
    constructor
    · rintro (rfl | ⟨k, hk, horder⟩)
      · simp
      · have hk1 : k = 1 := by
          by_contra hne
          have hd : 4 ∣ 2 ^ k := pow_dvd_pow 2 (by omega : 2 ≤ k)
          rw [← horder] at hd
          have h := hd.trans (orderOf_dvd_natCard g)
          rw [hcard] at h
          norm_num at h
        have h := pow_orderOf_eq_one g
        simpa [horder, hk1] using h
    · intro hg
      by_cases hg1 : g = 1
      · exact Or.inl hg1
      · exact Or.inr ⟨1, le_rfl, orderOf_eq_prime (p := 2) hg hg1⟩
  have hs := Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table.table.1
  refine ⟨hE, ?_, ?_, hs⟩
  · rw [hE, Set.ncard_coe_finset]
    decide +kernel
  · intro h
    have hc := (E_is_subgroup_iff_unique (by decide : Nat.Prime 2)).mp h
    rw [hs] at hc
    norm_num at hc

universe u

theorem solution14 :
    (∀ {G : Type u} [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ (N : Subgroup G) [N.Normal], (¬ p ∣ N.index) →
        (∀ g : G, PElement p g → g ∈ N) ∧
        (∀ L : Subgroup G, IsPGroup p L → L ≤ N) ∧
        Set.range (fun Q : Sylow p N => Q.toSubgroup.map N.subtype) =
          Set.range (fun P : Sylow p G => P.toSubgroup) ∧
        Nat.card (Sylow p N) = Nat.card (Sylow p G)) ∧
    Set.range (fun Q : Sylow 3 (alternatingGroup (Fin 4)) =>
      Q.toSubgroup.map (alternatingGroup (Fin 4)).subtype) =
      Set.range (fun P : Sylow 3 (Perm (Fin 4)) => P.toSubgroup) ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    Nat.card (Sylow 3 (Perm (Fin 4))) = 4 := by
  refine ⟨?_, a4_and_s4⟩
  intro G _ _ p hp N _ hn
  exact sylows_of_prime_to_index hp N hn

theorem solution15 :
    (∀ {G : Type u} [Group G] [Finite G] (p : ℕ), p.Prime →
      (⋃ P : Sylow p G, (P : Set G)) = E p G ∧
      ((∃ L : Subgroup G, (L : Set G) = E p G) ↔ Nat.card (Sylow p G) = 1)) ∧
    E 2 S3 = (E3 : Set S3) ∧ (E 2 S3).ncard = 4 ∧
    ¬ (∃ L : Subgroup S3, (L : Set S3) = E 2 S3) ∧
    Nat.card (Sylow 2 S3) = 3 :=
  ⟨fun _ hp => ⟨sylow_union hp, E_is_subgroup_iff_unique hp⟩, s3_example⟩

end Arche.Lessons.Astra.SylowSylowSubgroups2.Exercises
