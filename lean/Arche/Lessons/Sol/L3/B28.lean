import Mathlib

/-!
Certificates for worked solutions: simplicity of `A₅` (exercises 15 to 19) and the alternating
group (exercises 1 to 3).
-/

namespace Arche.Lessons.Sol.L3.B28

open Equiv Equiv.Perm

/-! ### a5-simple 15 -/

/-- x.grp.permutations.a5-simple.15.solution -/
theorem normalSubgroupsOfSFive (N : Subgroup (Perm (Fin 5))) :
    N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 5) ∨ N = ⊤ := by
  constructor
  · intro hN
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    have hM : (N.subgroupOf (alternatingGroup (Fin 5))).Normal := inferInstance
    rcases hM.eq_bot_or_eq_top with h | h
    · have hcap : ∀ x ∈ N, sign x = 1 → x = 1 := by
        intro x hx hs
        have : (⟨x, mem_alternatingGroup.2 hs⟩ : alternatingGroup (Fin 5)) ∈
            N.subgroupOf (alternatingGroup (Fin 5)) := hx
        rw [h, Subgroup.mem_bot] at this
        exact congrArg Subtype.val this
      left
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      by_contra hx1
      have hodd : ∀ y ∈ N, y ≠ 1 → sign y = -1 := fun y hy hy1 =>
        (Int.units_eq_one_or (sign y)).resolve_left fun hs => hy1 (hcap y hy hs)
      have huniq : ∀ y ∈ N, y ≠ 1 → y * x = 1 := fun y hy hy1 =>
        hcap _ (N.mul_mem hy hx) (by rw [map_mul, hodd y hy hy1, hodd x hx hx1]; rfl)
      have centre : ∀ z : Perm (Fin 5), (∀ i j : Fin 5, swap i j * z = z * swap i j) → z = 1 := by
        decide +kernel
      apply hx1
      apply centre
      intro i j
      have hcentre : ∀ g : Perm (Fin 5), g * x = x * g := by
        intro g
        have hc : g * x * g⁻¹ ≠ 1 := fun hc => hx1 (conj_eq_one_iff.1 hc)
        have h1 := huniq _ (hN.conj_mem x hx g) hc
        have h2 := huniq x hx hx1
        have : g * x * g⁻¹ = x := mul_right_cancel (h1.trans h2.symm)
        calc g * x = g * x * g⁻¹ * g := by group
          _ = x * g := by rw [this]
      exact hcentre _
    · have hle : alternatingGroup (Fin 5) ≤ N := Subgroup.subgroupOf_eq_top.1 h
      right
      by_cases hN' : N ≤ alternatingGroup (Fin 5)
      · exact Or.inl (le_antisymm hN' hle)
      · right
        obtain ⟨x, hx, hxA⟩ := not_le_iff_exists_mem_notMem.1 hN'
        rw [eq_top_iff]
        intro y _
        by_cases hy : sign y = 1
        · exact hle (mem_alternatingGroup.2 hy)
        · have hx' : sign x = -1 := (Int.units_eq_one_or (sign x)).resolve_left
            fun hs => hxA (mem_alternatingGroup.2 hs)
          have hy' : sign y = -1 := (Int.units_eq_one_or (sign y)).resolve_left hy
          have : y * x⁻¹ ∈ N := hle (mem_alternatingGroup.2 (by
            rw [map_mul, map_inv, hx', hy']; rfl))
          simpa using N.mul_mem this hx
  · rintro (rfl | rfl | rfl) <;> infer_instance

/-! ### a5-simple 16 -/

theorem pairStabiliserSmall : ∀ b c : Fin 5, b ≠ c →
    (Finset.univ.filter fun g : Perm (Fin 5) =>
      sign g = 1 ∧ (g b = b ∨ g b = c) ∧ (g c = b ∨ g c = c)).card ≤ 6 := by
  decide +kernel

theorem fixedPointOfOrderTwelve (K : Subgroup (Perm (Fin 5)))
    (hK : K ≤ alternatingGroup (Fin 5)) (hc : Nat.card K = 12) :
    ∃ i : Fin 5, ∀ k ∈ K, k i = i := by
  classical
  by_contra hno
  have key : ∀ S : Finset (Fin 5), S.card = 2 → (∀ k ∈ K, ∀ x ∈ S, k x ∈ S) → False := by
    intro S hS hinv
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 hS
    have hsub : (Finset.univ.filter fun g => g ∈ K) ⊆
        Finset.univ.filter fun g : Perm (Fin 5) =>
          sign g = 1 ∧ (g b = b ∨ g b = c) ∧ (g c = b ∨ g c = c) := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨mem_alternatingGroup.1 (hK hg), ?_, ?_⟩
      · simpa using hinv g hg b (by simp)
      · simpa using hinv g hg c (by simp)
    have h12 : (Finset.univ.filter fun g => g ∈ K).card = 12 := by
      rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := (Finset.card_le_card hsub).trans (pairStabiliserSmall b c hbc)
    omega
  have one : ∀ S : Finset (Fin 5), S.card = 1 → (∀ k ∈ K, ∀ x ∈ S, k x ∈ S) → False := by
    intro S hS hinv
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    exact hno ⟨i, fun k hk => by simpa using hinv k hk i (by simp)⟩
  let O : Finset (Fin 5) := (MulAction.orbit K (0 : Fin 5)).toFinset
  have hO : ∀ x, x ∈ O ↔ ∃ k : K, (k : Perm (Fin 5)) 0 = x := by
    intro x
    simp only [O, Set.mem_toFinset]
    rfl
  have hOinv : ∀ k ∈ K, ∀ x ∈ O, k x ∈ O := by
    intro k hk x hx
    obtain ⟨k', rfl⟩ := (hO x).1 hx
    exact (hO _).2 ⟨⟨k, hk⟩ * k', rfl⟩
  have hOc : ∀ k ∈ K, ∀ x ∈ Oᶜ, k x ∈ Oᶜ := by
    intro k hk x hx
    rw [Finset.mem_compl] at hx ⊢
    intro h
    have := hOinv k⁻¹ (K.inv_mem hk) _ h
    simp at this
    exact hx this
  have hdvd : O.card ∣ 12 := by
    have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K (0 : Fin 5)
    rw [← hc, Nat.card_eq_fintype_card, ← this]
    simp only [O, Set.toFinset_card]
    exact dvd_mul_right _ _
  have hpos : 0 < O.card := Finset.card_pos.2 ⟨0, (hO 0).2 ⟨1, rfl⟩⟩
  have hle : O.card ≤ 5 := by simpa using Finset.card_le_univ O
  have hcompl : Oᶜ.card = 5 - O.card := by rw [Finset.card_compl, Fintype.card_fin]
  have : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 ∨ O.card = 4 ∨ O.card = 5 := by omega
  rcases this with h | h | h | h | h
  · exact one O h hOinv
  · exact key O h hOinv
  · exact key Oᶜ (by omega) hOc
  · exact one Oᶜ (by omega) hOc
  · rw [h] at hdvd
    exact absurd hdvd (by decide)

theorem pointStabiliserCounts : ∀ i : Fin 5,
    (Finset.univ.filter fun g : Perm (Fin 5) => sign g = 1 ∧ g i = i).card = 12 ∧
    (Finset.univ.filter fun g : Perm (Fin 5) =>
      sign g = 1 ∧ g i = i ∧ g ^ 2 = 1 ∧ g ≠ 1).card = 3 ∧
    (Finset.univ.filter fun g : Perm (Fin 5) =>
      sign g = 1 ∧ g i = i ∧ g ^ 3 = 1 ∧ g ≠ 1).card = 8 := by
  decide +kernel

def fixing (i : Fin 5) : Subgroup (Perm (Fin 5)) :=
  alternatingGroup (Fin 5) ⊓ MulAction.stabilizer (Perm (Fin 5)) i

theorem mem_fixing (i : Fin 5) (g : Perm (Fin 5)) : g ∈ fixing i ↔ sign g = 1 ∧ g i = i := by
  simp [fixing, Subgroup.mem_inf, mem_alternatingGroup, MulAction.mem_stabilizer_iff]

theorem card_fixing (i : Fin 5) : Nat.card (fixing i) = 12 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [mem_fixing]
  exact (pointStabiliserCounts i).1

theorem fixingIsoAFour (i : Fin 5) : Nonempty (alternatingGroup (Fin 4) ≃* fixing i) := by
  classical
  let e : Fin 4 ≃ {x : Fin 5 // x ≠ i} := finSuccAboveEquiv i
  let φ : alternatingGroup (Fin 4) →* Perm (Fin 5) :=
    (Equiv.Perm.extendDomainHom e).comp (alternatingGroup (Fin 4)).subtype
  have hφ : ∀ g, φ g ∈ fixing i := by
    intro g
    rw [mem_fixing]
    refine ⟨?_, ?_⟩
    · show sign ((g : Perm (Fin 4)).extendDomain e) = 1
      rw [sign_extendDomain]
      exact mem_alternatingGroup.1 g.2
    · exact extendDomain_apply_not_subtype _ _ (by simp)
  let ψ := φ.codRestrict (fixing i) hφ
  have hinj : Function.Injective ψ := by
    intro a b h
    have h' : φ a = φ b := congrArg Subtype.val h
    exact Subtype.ext (extendDomainHom_injective e h')
  have hcard : Nat.card (alternatingGroup (Fin 4)) = Nat.card (fixing i) := by
    rw [card_fixing, nat_card_alternatingGroup, Nat.card_fin]
    rfl
  exact ⟨MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).2 ⟨hinj, hcard⟩)⟩

/-- x.grp.permutations.a5-simple.16.solution -/
theorem subgroupsOfOrderTwelve :
    (∀ K : Subgroup (Perm (Fin 5)), K ≤ alternatingGroup (Fin 5) → Nat.card K = 12 →
      (∃ i : Fin 5, ∀ k ∈ K, k i = i) ∧
      (∃ i : Fin 5, K = fixing i) ∧
      Nat.card {g : Perm (Fin 5) // g ∈ K ∧ orderOf g = 2} = 3 ∧
      Nat.card {g : Perm (Fin 5) // g ∈ K ∧ orderOf g = 3} = 8) ∧
    (∀ i : Fin 5, fixing i ≤ alternatingGroup (Fin 5) ∧ Nat.card (fixing i) = 12 ∧
      Nonempty (alternatingGroup (Fin 4) ≃* fixing i)) ∧
    Function.Injective fixing := by
  classical
  refine ⟨fun K hK hc => ?_, fun i => ⟨inf_le_left, card_fixing i, fixingIsoAFour i⟩, ?_⟩
  · obtain ⟨i, hi⟩ := fixedPointOfOrderTwelve K hK hc
    have hKi : K = fixing i := by
      apply Subgroup.eq_of_le_of_card_ge
      · intro k hk
        exact (mem_fixing i k).2 ⟨mem_alternatingGroup.1 (hK hk), hi k hk⟩
      · rw [card_fixing, hc]
    have count : ∀ p n : ℕ, p.Prime →
        (Finset.univ.filter fun g : Perm (Fin 5) =>
          sign g = 1 ∧ g i = i ∧ g ^ p = 1 ∧ g ≠ 1).card = n →
        Nat.card {g : Perm (Fin 5) // g ∈ K ∧ orderOf g = p} = n := by
      intro p n hp h
      have := Fact.mk hp
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← h]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hKi, mem_fixing,
        orderOf_eq_prime_iff, and_assoc]
    exact ⟨⟨i, hi⟩, ⟨i, hKi⟩, count 2 3 Nat.prime_two (pointStabiliserCounts i).2.1,
      count 3 8 Nat.prime_three (pointStabiliserCounts i).2.2⟩
  · intro i j h
    have key : ∀ i j : Fin 5, i ≠ j → ∃ g : Perm (Fin 5), sign g = 1 ∧ g i = i ∧ g j ≠ j := by
      decide +kernel
    by_contra hij
    obtain ⟨g, hs, hgi, hgj⟩ := key i j hij
    have : g ∈ fixing j := h ▸ (mem_fixing i g).2 ⟨hs, hgi⟩
    exact hgj ((mem_fixing j g).1 this).2

/-! ### a5-simple 17 -/

/-- The sums of some of the numbers of a list. -/
def sums (l : List ℕ) : List ℕ := l.sublists.map List.sum

theorem classSizeArithmeticSix :
    ∀ s ∈ sums [45, 40, 40, 90, 72, 72], (s + 1) ∣ 360 → s = 0 ∨ s = 359 := by
  decide +kernel

theorem classSizeArithmeticSeven :
    ∀ s ∈ sums [105, 70, 210, 280, 630, 504, 360, 360], (s + 1) ∣ 2520 → s = 0 ∨ s = 2519 := by
  decide +kernel

/-- A prime that does not divide the index: every element of that order lies in `N`. -/
theorem mem_of_prime_not_dvd_index {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) (p : ℕ) (hp : p.Prime) (hg : g ^ p = 1) (h : ¬ p ∣ N.index) : g ∈ N := by
  have h1 : orderOf (QuotientGroup.mk' N g) ∣ p :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg, map_one])
  have h2 : orderOf (QuotientGroup.mk' N g) ∣ N.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  rcases (Nat.dvd_prime hp).1 h1 with h3 | h3
  · exact (QuotientGroup.eq_one_iff g).1 (orderOf_eq_one_iff.1 h3)
  · exact absurd (h3 ▸ h2) h

/-- If `N` contains `1` and all elements of a set not containing `1`, it is larger than the set. -/
theorem card_bound {G : Type*} [Group G] [Finite G] (N : Subgroup G) (P : G → Prop)
    (h1 : ¬ P 1) (h : ∀ g, P g → g ∈ N) : Nat.card {g : G // P g} + 1 ≤ Nat.card N := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, ← Finset.card_insert_of_notMem (a := (1 : G)) (by simpa using h1)]
  apply Finset.card_le_card
  intro g hg
  rcases Finset.mem_insert.1 hg with rfl | hg
  · simp [N.one_mem]
  · simpa using h g (by simpa using hg)

theorem elementCountingSix {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 360)
    (h2 : Nat.card {g : G // orderOf g = 2} = 45) (h3 : Nat.card {g : G // orderOf g = 3} = 80)
    (h4 : Nat.card {g : G // orderOf g = 4} = 90) (h5 : Nat.card {g : G // orderOf g = 5} = 144)
    (N : Subgroup G) [N.Normal] : Nat.card N ∈ [1, 2, 3, 4, 6, 12, 360] := by
  classical
  have := Fintype.ofFinite G
  have hmd : Nat.card N * N.index = 360 := hG ▸ N.card_mul_index
  have bound : ∀ n : ℕ, n ≠ 1 → (∀ g : G, orderOf g = n → g ∈ N) →
      Nat.card {g : G // orderOf g = n} + 1 ≤ Nat.card N := fun n hn h =>
    card_bound N _ (by rw [orderOf_one]; exact fun e => hn e.symm) h
  have inN : ∀ p : ℕ, p.Prime → ¬ p ∣ N.index → ∀ g : G, orderOf g = p → g ∈ N :=
    fun p hp h g hg => mem_of_prime_not_dvd_index N g p hp (hg ▸ pow_orderOf_eq_one g) h
  have hmem : Nat.card N ∈ Nat.divisors 360 :=
    Nat.mem_divisors.2 ⟨⟨_, hmd.symm⟩, by norm_num⟩
  have hidx : N.index = 360 / Nat.card N := by
    rw [← hmd, Nat.mul_div_cancel_left _ Nat.card_pos]
  have b5 := fun h => bound 5 (by norm_num) (inN 5 Nat.prime_five h)
  have b3 := fun h => bound 3 (by norm_num) (inN 3 Nat.prime_three h)
  have b2 : ¬ 2 ∣ N.index →
      Nat.card {g : G // orderOf g = 2 ∨ orderOf g = 4} + 1 ≤ Nat.card N := by
    intro h
    apply card_bound
    · rw [orderOf_one]; omega
    · rintro g (hg | hg)
      · exact inN 2 Nat.prime_two h g hg
      · have hsq : g ^ 2 ∈ N := by
          apply inN 2 Nat.prime_two h
          rw [orderOf_pow' _ two_ne_zero, hg]; rfl
        have : (QuotientGroup.mk' N g) ^ 2 = 1 := by
          rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 hsq
        have hd1 := orderOf_dvd_of_pow_eq_one this
        have hd2 : orderOf (QuotientGroup.mk' N g) ∣ N.index := by
          rw [Subgroup.index_eq_card]; exact orderOf_dvd_natCard _
        rcases (Nat.dvd_prime Nat.prime_two).1 hd1 with h' | h'
        · exact (QuotientGroup.eq_one_iff g).1 (orderOf_eq_one_iff.1 h')
        · exact absurd (h' ▸ hd2) h
  have h24 : Nat.card {g : G // orderOf g = 2 ∨ orderOf g = 4} = 135 := by
    have hdis : Disjoint (fun g : G => orderOf g = 2) (fun g => orderOf g = 4) := by
      rw [Pi.disjoint_iff]
      intro g
      rw [Prop.disjoint_iff]
      omega
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_or_disjoint _ _ hdis,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h2, h4]
  rw [h5] at b5
  rw [h3] at b3
  rw [h24] at b2
  have b35 : ¬ 3 ∣ N.index → ¬ 5 ∣ N.index → 225 ≤ Nat.card N := by
    intro n3 n5
    have : Nat.card {g : G // orderOf g = 3 ∨ orderOf g = 5} + 1 ≤ Nat.card N := by
      apply card_bound
      · rw [orderOf_one]; omega
      · rintro g (hg | hg)
        · exact inN 3 Nat.prime_three n3 g hg
        · exact inN 5 Nat.prime_five n5 g hg
    have hdis : Disjoint (fun g : G => orderOf g = 3) (fun g => orderOf g = 5) := by
      rw [Pi.disjoint_iff]
      intro g
      rw [Prop.disjoint_iff]
      omega
    have e : Nat.card {g : G // orderOf g = 3 ∨ orderOf g = 5} = 224 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_or_disjoint _ _ hdis,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h3, h5]
    omega
  rw [hidx] at b2 b3 b5 b35
  have hdiv : Nat.divisors 360 = {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45,
      60, 72, 90, 120, 180, 360} := by decide +kernel
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h <;> rw [h] at b2 b3 b5 b35 ⊢ <;> revert b2 b3 b5 b35 <;> decide

theorem countsInASix :
    (Finset.univ.filter fun g : Perm (Fin 6) => sign g = 1 ∧ g ^ 2 = 1 ∧ g ≠ 1).card = 45 ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => sign g = 1 ∧ g ^ 3 = 1 ∧ g ≠ 1).card = 80 ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => sign g = 1 ∧ g ^ 4 = 1 ∧ g ^ 2 ≠ 1).card = 90 ∧
    (Finset.univ.filter fun g : Perm (Fin 6) => sign g = 1 ∧ g ^ 5 = 1 ∧ g ≠ 1).card = 144 := by
  decide +kernel

theorem cardOrderInASix (n c : ℕ) (P : Perm (Fin 6) → Prop) [DecidablePred P]
    (hP : ∀ g : Perm (Fin 6), orderOf g = n ↔ P g)
    (h : (Finset.univ.filter fun g : Perm (Fin 6) => sign g = 1 ∧ P g).card = c) :
    Nat.card {g : alternatingGroup (Fin 6) // orderOf g = n} = c := by
  let e : {g : alternatingGroup (Fin 6) // orderOf g = n} ≃
      {g : Perm (Fin 6) // sign g = 1 ∧ P g} :=
    { toFun := fun g => ⟨g.1.1, mem_alternatingGroup.1 g.1.2,
        (hP _).1 (by rw [Subgroup.orderOf_coe]; exact g.2)⟩
      invFun := fun g => ⟨⟨g.1, mem_alternatingGroup.2 g.2.1⟩, by
        rw [← Subgroup.orderOf_coe]; exact (hP _).2 g.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, ← h]

/-- A commutator computed on one representative is found, relabelled, in every normal subgroup
that contains a permutation of the same cycle type. -/
theorem relabelCommutator (N : Subgroup (alternatingGroup (Fin 6))) [N.Normal]
    (x : alternatingGroup (Fin 6)) (hx : x ∈ N) (x0 g0 c0 : Perm (Fin 6)) (hg0 : sign g0 = 1)
    (hc0 : g0 * x0 * g0⁻¹ * x0⁻¹ = c0) (hct : (x : Perm (Fin 6)).cycleType = x0.cycleType) :
    ∃ c ∈ N, (c : Perm (Fin 6)).supportFinset.card = c0.supportFinset.card ∧
      (c : Perm (Fin 6)).cycleType = c0.cycleType := by
  obtain ⟨s, hs⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 hct.symm)
  have hg : sign (s * g0 * s⁻¹) = 1 := by simp [hg0, mul_comm]
  let g : alternatingGroup (Fin 6) := ⟨s * g0 * s⁻¹, mem_alternatingGroup.2 hg⟩
  refine ⟨g * x * g⁻¹ * x⁻¹, N.mul_mem ((inferInstance : N.Normal).conj_mem x hx g) (N.inv_mem hx), ?_⟩
  have : ((g * x * g⁻¹ * x⁻¹ : alternatingGroup (Fin 6)) : Perm (Fin 6)) = s * c0 * s⁻¹ := by
    show s * g0 * s⁻¹ * (x : Perm (Fin 6)) * (s * g0 * s⁻¹)⁻¹ * (x : Perm (Fin 6))⁻¹ = _
    rw [← hs, ← hc0]
    group
  rw [this]
  exact ⟨by rw [← sum_cycleType, ← sum_cycleType, cycleType_conj], cycleType_conj⟩

theorem evenTypesOfSix (x : Perm (Fin 6)) (h : sign x = 1) :
    x.cycleType = 0 ∨ x.cycleType = {2, 2} ∨ x.cycleType = {3} ∨ x.cycleType = {3, 3} ∨
      x.cycleType = {4, 2} ∨ x.cycleType = {5} := by
  have key : ∀ y : Perm (Fin 6), sign y = 1 →
      y.partition.parts ∈ ({{1,1,1,1,1,1}, {2,2,1,1}, {3,1,1,1}, {3,3}, {4,2}, {5,1}} :
        Finset (Multiset ℕ)) := by
    intro y hy
    have hsum := y.partition.parts_sum
    rw [sign_of_cycleType] at hy
    have h2 : ∀ a ∈ y.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
    have hs : y.cycleType.sum ≤ 6 := by
      rw [sum_cycleType]
      simpa using Finset.card_le_univ y.supportFinset
    rw [parts_partition, Fintype.card_fin, ← sum_cycleType]
    have all : ∀ m ∈ ({2,2,2,3,3,4,5,6} : Multiset ℕ).powerset, m.sum ≤ 6 →
        (-1 : ℤˣ) ^ (m.sum + m.card) = 1 →
        m + Multiset.replicate (6 - m.sum) 1 ∈
          ({{1,1,1,1,1,1}, {2,2,1,1}, {3,1,1,1}, {3,3}, {4,2}, {5,1}} :
            Finset (Multiset ℕ)) := by decide +kernel
    have hle : y.cycleType ≤ ({2,2,2,3,3,4,5,6} : Multiset ℕ) := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ y.cycleType
      · have h1 : y.cycleType.count a * a ≤ 6 := by
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1
            (Multiset.le_count_iff_replicate_le.1 (le_refl (y.cycleType.count a)))
          have := congrArg Multiset.sum ht
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
          omega
        have h2' := h2 a ha
        have h3 : a ≤ 6 := le_trans (Multiset.le_sum_of_mem ha) hs
        have : y.cycleType.count a ≤ 6 / a := (Nat.le_div_iff_mul_le (by omega)).2 h1
        refine this.trans ?_
        interval_cases a <;> decide
      · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _
    have := all _ (Multiset.mem_powerset.2 hle) hs hy
    exact this
  have hf : x.partition.parts.filter (2 ≤ ·) = x.cycleType := by
    rw [parts_partition, Multiset.filter_add,
      Multiset.filter_eq_self.2 (fun a ha => two_le_of_mem_cycleType ha),
      Multiset.filter_eq_nil.2 (by
        intro a ha
        rw [Multiset.eq_of_mem_replicate ha]; omega), add_zero]
  have := key x h
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e | e | e | e | e <;> rw [e] at hf <;> rw [← hf] <;> decide

theorem commutatorSupport {α : Type*} [Fintype α] [DecidableEq α] (g x : Perm α)
    (hg : g.IsThreeCycle) : (g * x * g⁻¹ * x⁻¹).supportFinset.card ≤ 6 := by
  have h : g * x * g⁻¹ * x⁻¹ = g * (x * g⁻¹ * x⁻¹) := by group
  have h3 : g.supportFinset.card = 3 := hg.card_supportFinset
  have h4 : (x * g⁻¹ * x⁻¹).supportFinset.card = 3 := by
    rw [card_supportFinset_conj, supportFinset_inv, h3]
  rw [h]
  calc _ ≤ (g.supportFinset ⊔ (x * g⁻¹ * x⁻¹).supportFinset).card :=
        Finset.card_le_card (supportFinset_mul_subset _ _)
    _ ≤ g.supportFinset.card + (x * g⁻¹ * x⁻¹).supportFinset.card := Finset.card_union_le _ _
    _ = 6 := by omega

theorem threeCycleProofSix (N : Subgroup (alternatingGroup (Fin 6))) [N.Normal] (hN : N ≠ ⊥) :
    ∃ c ∈ N, (c : Perm (Fin 6)).IsThreeCycle := by
  have three : ∀ (x : alternatingGroup (Fin 6)), x ∈ N → ∀ (x0 g0 c0 : Perm (Fin 6)),
      sign g0 = 1 → g0 * x0 * g0⁻¹ * x0⁻¹ = c0 → (x : Perm (Fin 6)).cycleType = x0.cycleType →
      c0.supportFinset.card = 3 → ∃ c ∈ N, (c : Perm (Fin 6)).IsThreeCycle := by
    intro x hx x0 g0 c0 hg hc hct h3
    obtain ⟨c, hc1, hc2, -⟩ := relabelCommutator N x hx x0 g0 c0 hg hc hct
    exact ⟨c, hc1, card_supportFinset_eq_three_iff.1 (hc2.trans h3)⟩
  have ct : ∀ (x0 : Perm (Fin 6)) (m : Multiset ℕ), x0.partition.parts.filter (2 ≤ ·) = m →
      x0.cycleType = m := by
    intro x0 m h
    rw [← h, parts_partition, Multiset.filter_add,
      Multiset.filter_eq_self.2 (fun a ha => two_le_of_mem_cycleType ha),
      Multiset.filter_eq_nil.2 (by
        intro a ha
        rw [Multiset.eq_of_mem_replicate ha]; omega), add_zero]
  have five : ∀ x : alternatingGroup (Fin 6), x ∈ N → (x : Perm (Fin 6)).cycleType = {5} →
      ∃ c ∈ N, (c : Perm (Fin 6)).IsThreeCycle := by
    intro x hx h
    refine three x hx (c[0, 1, 2, 3, 4]) (c[0, 1, 2])
      (c[0, 1, 2] * c[0, 1, 2, 3, 4] * (c[0, 1, 2])⁻¹ * (c[0, 1, 2, 3, 4])⁻¹)
      (by decide) rfl ?_ (by decide +kernel)
    have e := (List.isCycle_formPerm (l := ([0, 1, 2, 3, 4] : List (Fin 6))) (by decide)
      (by decide)).cycleType
    rw [h]
    exact Eq.trans (by decide +kernel : ({5} : Multiset ℕ) =
      {(c[0, 1, 2, 3, 4] : Perm (Fin 6)).supportFinset.card}) e.symm
  obtain ⟨x, hx, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hN
  have hx1' : (x : Perm (Fin 6)) ≠ 1 := fun h => hx1 (Subtype.ext h)
  rcases evenTypesOfSix x (mem_alternatingGroup.1 x.2) with h | h | h | h | h | h
  · exact absurd (cycleType_eq_zero.1 h) hx1'
  · refine three x hx (swap 0 1 * swap 2 3) (c[2, 3, 4])
      (c[2, 3, 4] * (swap 0 1 * swap 2 3) * (c[2, 3, 4])⁻¹ * (swap 0 1 * swap 2 3)⁻¹)
      (by decide) rfl ?_ (by decide +kernel)
    rw [h]
    refine (ct _ _ ?_).symm
    rw [parts_partition]
    have : (swap (0 : Fin 6) 1 * swap 2 3).cycleType = {2, 2} := by
      rw [Disjoint.cycleType_mul (by
          rw [disjoint_iff_disjoint_supportFinset, supportFinset_swap (by decide),
            supportFinset_swap (by decide)]
          decide),
        (swap_isSwap_iff.2 (by decide : (0 : Fin 6) ≠ 1)).isCycle.cycleType,
        (swap_isSwap_iff.2 (by decide : (2 : Fin 6) ≠ 3)).isCycle.cycleType]
      rw [supportFinset_swap (by decide), supportFinset_swap (by decide)]
      decide
    rw [this]
    decide +kernel
  · exact ⟨x, hx, h⟩
  · have h33 : (c[0, 1, 2] * c[3, 4, 5] : Perm (Fin 6)).cycleType = {3, 3} := by
      have t1 : (c[0, 1, 2] : Perm (Fin 6)).IsThreeCycle :=
        card_supportFinset_eq_three_iff.1 (by decide +kernel)
      have t2 : (c[3, 4, 5] : Perm (Fin 6)).IsThreeCycle :=
        card_supportFinset_eq_three_iff.1 (by decide +kernel)
      rw [Disjoint.cycleType_mul (by
        rw [disjoint_iff_disjoint_supportFinset]; decide +kernel), t1.cycleType, t2.cycleType]
      rfl
    obtain ⟨c, hcN, -, hc⟩ := relabelCommutator N x hx (c[0, 1, 2] * c[3, 4, 5]) (c[0, 1, 3])
      (c[0, 1, 3] * (c[0, 1, 2] * c[3, 4, 5]) * (c[0, 1, 3])⁻¹ * (c[0, 1, 2] * c[3, 4, 5])⁻¹)
      (by decide) rfl (h.trans h33.symm)
    refine five c hcN (hc.trans ?_)
    have e : c[0, 1, 3] * (c[0, 1, 2] * c[3, 4, 5]) * (c[0, 1, 3])⁻¹ *
        (c[0, 1, 2] * c[3, 4, 5])⁻¹ = (c[0, 1, 4, 2, 3] : Perm (Fin 6)) := by decide +kernel
    rw [e]
    have e5 := (List.isCycle_formPerm (l := ([0, 1, 4, 2, 3] : List (Fin 6))) (by decide)
      (by decide)).cycleType
    exact Eq.trans (show (c[0, 1, 4, 2, 3] : Perm (Fin 6)).cycleType =
      {(c[0, 1, 4, 2, 3] : Perm (Fin 6)).supportFinset.card} from e5) (by decide +kernel)
  · have h42 : (c[0, 1, 2, 3] * swap 4 5 : Perm (Fin 6)).cycleType = {4, 2} := by
      have t1 : (c[0, 1, 2, 3] : Perm (Fin 6)).cycleType = {4} := by
        have e4 := (List.isCycle_formPerm (l := ([0, 1, 2, 3] : List (Fin 6))) (by decide)
          (by decide)).cycleType
        exact Eq.trans (show (c[0, 1, 2, 3] : Perm (Fin 6)).cycleType =
          {(c[0, 1, 2, 3] : Perm (Fin 6)).supportFinset.card} from e4) (by decide +kernel)
      rw [Disjoint.cycleType_mul (by
        rw [disjoint_iff_disjoint_supportFinset, supportFinset_swap (by decide)]; decide +kernel),
        t1, (swap_isSwap_iff.2 (by decide : (4 : Fin 6) ≠ 5)).isCycle.cycleType]
      rfl
    exact three x hx (c[0, 1, 2, 3] * swap 4 5) (c[0, 1, 2])
      (c[0, 1, 2] * (c[0, 1, 2, 3] * swap 4 5) * (c[0, 1, 2])⁻¹ * (c[0, 1, 2, 3] * swap 4 5)⁻¹)
      (by decide) rfl (h.trans h42.symm) (by decide +kernel)
  · exact five x hx h

/-- x.grp.permutations.a5-simple.17.solution -/
theorem aSixThreeProofs :
    IsSimpleGroup (alternatingGroup (Fin 6)) ∧
    (∀ s ∈ sums [45, 40, 40, 90, 72, 72], (s + 1) ∣ 360 → s = 0 ∨ s = 359) ∧
    (∀ N : Subgroup (alternatingGroup (Fin 6)), N.Normal →
      Nat.card N ∈ [1, 2, 3, 4, 6, 12, 360]) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = 360 →
      Nat.card {g : G // orderOf g = 2} = 45 → Nat.card {g : G // orderOf g = 3} = 80 →
      Nat.card {g : G // orderOf g = 4} = 90 → Nat.card {g : G // orderOf g = 5} = 144 →
      (∀ g : G, g ≠ 1 → 40 ≤ Nat.card {h : G // IsConj g h}) →
      ∀ N : Subgroup G, N.Normal → Nat.card N = 1 ∨ Nat.card N = 360) ∧
    (∀ N : Subgroup (alternatingGroup (Fin 6)), N.Normal →
      (∃ c ∈ N, (c : Perm (Fin 6)).IsThreeCycle) → N = ⊤) ∧
    (∀ N : Subgroup (alternatingGroup (Fin 6)), N.Normal → N ≠ ⊥ →
      ∃ c ∈ N, (c : Perm (Fin 6)).IsThreeCycle) ∧
    (c[0, 1, 2] * (c[0, 1, 2, 3] * swap 4 5) * (c[0, 1, 2])⁻¹ * (c[0, 1, 2, 3] * swap 4 5)⁻¹ =
      (c[0, 1, 3] : Perm (Fin 6))) ∧
    (c[0, 1, 3] * (c[0, 1, 2] * c[3, 4, 5]) * (c[0, 1, 3])⁻¹ * (c[0, 1, 2] * c[3, 4, 5])⁻¹ =
      (c[0, 1, 4, 2, 3] : Perm (Fin 6))) ∧
    (∀ s ∈ sums [105, 70, 210, 280, 630, 504, 360, 360],
      (s + 1) ∣ 2520 → s = 0 ∨ s = 2519) ∧
    (∀ (n : ℕ) (g x : Perm (Fin n)), g.IsThreeCycle →
      (g * x * g⁻¹ * x⁻¹).supportFinset.card ≤ 6) ∧
    (∀ m ∈ [1, 2, 3, 4, 6, 12], 2 * 3 * 5 ∣ 360 / m) := by
  have hcard : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have c := countsInASix
  refine ⟨alternatingGroup.isSimpleGroup (by simp), classSizeArithmeticSix, ?_, ?_, ?_,
    fun N _ h => threeCycleProofSix N h, by decide +kernel, by decide +kernel,
    classSizeArithmeticSeven, fun n g x hg => commutatorSupport g x hg, by decide⟩
  · intro N _
    have ord : ∀ (p : ℕ), p.Prime → ∀ g : Perm (Fin 6), orderOf g = p ↔ g ^ p = 1 ∧ g ≠ 1 :=
      fun p hp g => by
        have := Fact.mk hp
        exact orderOf_eq_prime_iff
    refine elementCountingSix hcard
      (cardOrderInASix 2 45 _ (ord 2 Nat.prime_two) c.1)
      (cardOrderInASix 3 80 _ (ord 3 Nat.prime_three) c.2.1)
      (cardOrderInASix 4 90 (fun g => g ^ 4 = 1 ∧ g ^ 2 ≠ 1) (fun g => ?_) c.2.2.1)
      (cardOrderInASix 5 144 _ (ord 5 Nat.prime_five) c.2.2.2) N
    constructor
    · intro h
      exact ⟨h ▸ pow_orderOf_eq_one g,
        pow_ne_one_of_lt_orderOf two_ne_zero (by omega)⟩
    · rintro ⟨h4, h2⟩
      have := Fact.mk Nat.prime_two
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  · intro G _ _ hG h2 h3 h4 h5 hcl N _
    have h := elementCountingSix hG h2 h3 h4 h5 N
    by_cases hN : N = ⊥
    · left; rw [hN, Subgroup.card_bot]
    · right
      obtain ⟨g, hg, hg1⟩ := N.bot_or_exists_ne_one.resolve_left hN
      have h41 : Nat.card {h : G // IsConj g h} + 1 ≤ Nat.card N := by
        apply card_bound
        · intro hc
          exact hg1 (isConj_one_left.1 hc)
        · intro y hy
          obtain ⟨a, rfl⟩ := isConj_iff.1 hy
          exact (inferInstance : N.Normal).conj_mem g hg a
      have := hcl g hg1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rintro N _ ⟨x, hx, h3⟩
    have key : alternatingGroup (Fin 6) ≤ N.map (alternatingGroup (Fin 6)).subtype := by
      intro y hy
      rw [← closure_three_cycles_eq_alternating] at hy
      refine (Subgroup.closure_le _).2 ?_ hy
      intro z (hz : z.IsThreeCycle)
      obtain ⟨g, hg⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj (α := Fin 6) (by simp)
        (σ := x) (τ := ⟨z, hz.mem_alternatingGroup⟩) h3 hz)
      exact ⟨_, hg ▸ (inferInstance : N.Normal).conj_mem x hx g, rfl⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨w, hw, e⟩ := key y.2
    exact (Subtype.ext e : w = y) ▸ hw

/-! ### a5-simple 18 -/

theorem everyElementOfAFive : ∀ x : Perm (Fin 5), sign x = 1 →
    ∃ a : Perm (Fin 5), sign a = 1 ∧ ∃ b : Perm (Fin 5), sign b = 1 ∧ x = a * b * a⁻¹ * b⁻¹ := by
  decide +kernel

theorem fiveCycleClasses : ∃ x y : Perm (Fin 5), sign x = 1 ∧ sign y = 1 ∧
    x ^ 5 = 1 ∧ x ≠ 1 ∧ y ^ 5 = 1 ∧ y ≠ 1 ∧
    (∀ g : Perm (Fin 5), sign g = 1 → g * x * g⁻¹ ≠ y) ∧
    ∀ z : Perm (Fin 5), z ^ 5 = 1 → z ≠ 1 →
      ∃ g : Perm (Fin 5), sign g = 1 ∧ (g * x * g⁻¹ = z ∨ g * y * g⁻¹ = z) := by
  refine ⟨c[0, 1, 2, 3, 4], c[0, 2, 1, 3, 4], ?_⟩
  decide +kernel

theorem commutatorsInAFourSubset :
    (∀ a : Perm (Fin 4), sign a = 1 → ∀ b : Perm (Fin 4), sign b = 1 →
      a * b * a⁻¹ * b⁻¹ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2} : Finset (Perm (Fin 4)))) := by
  decide +kernel

theorem commutatorsInAFourOnto :
    ∀ v ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))),
      ∃ a : Perm (Fin 4), sign a = 1 ∧ ∃ b : Perm (Fin 4), sign b = 1 ∧
        v = a * b * a⁻¹ * b⁻¹ := by
  intro v hv
  fin_cases hv <;> decide +kernel

/-- A group of class two on `(ℤ/2)⁴ × (ℤ/2)⁶`, in which commutators are not closed
under products. -/
@[ext]
structure Two where
  v : Fin 4 → ZMod 2
  w : Fin 6 → ZMod 2

def form (a b : Fin 4 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![a 0 * b 1, a 0 * b 2, a 0 * b 3, a 1 * b 2, a 1 * b 3, a 2 * b 3]

theorem form_add_left (a b c : Fin 4 → ZMod 2) : form (a + b) c = form a c + form b c := by
  ext i; fin_cases i <;> simp [form, add_mul]

theorem form_add_right (a b c : Fin 4 → ZMod 2) : form a (b + c) = form a b + form a c := by
  ext i; fin_cases i <;> simp [form, mul_add]

theorem form_zero_left (a : Fin 4 → ZMod 2) : form 0 a = 0 := by
  ext i; fin_cases i <;> simp [form]

theorem form_zero_right (a : Fin 4 → ZMod 2) : form a 0 = 0 := by
  ext i; fin_cases i <;> simp [form]

theorem form_neg_left (a b : Fin 4 → ZMod 2) : form (-a) b = - form a b := by
  ext i; fin_cases i <;> simp [form]

instance : Mul Two := ⟨fun x y => ⟨x.v + y.v, x.w + y.w + form x.v y.v⟩⟩
instance : One Two := ⟨⟨0, 0⟩⟩
instance : Inv Two := ⟨fun x => ⟨-x.v, -x.w + form x.v x.v⟩⟩

theorem mul_def (x y : Two) : x * y = ⟨x.v + y.v, x.w + y.w + form x.v y.v⟩ := rfl
theorem one_def : (1 : Two) = ⟨0, 0⟩ := rfl
theorem inv_def (x : Two) : x⁻¹ = ⟨-x.v, -x.w + form x.v x.v⟩ := rfl

instance : Group Two := Group.ofLeftAxioms
  (fun a b c => by
    simp only [mul_def, form_add_left, form_add_right]
    ext1
    · exact add_assoc _ _ _
    · show _ = _
      abel_nf)
  (fun a => by simp [mul_def, one_def, form_zero_left])
  (fun a => by
    simp only [mul_def, inv_def, one_def, form_neg_left]
    ext1
    · exact neg_add_cancel _
    · show _ = _
      abel_nf)

theorem commutator_two (a b : Two) : a * b * a⁻¹ * b⁻¹ = ⟨0, form a.v b.v - form b.v a.v⟩ := by
  have key : a * b = (⟨0, form a.v b.v - form b.v a.v⟩ : Two) * (b * a) := by
    simp only [mul_def, form_zero_left, zero_add, add_zero]
    ext1
    · exact add_comm _ _
    · show _ = _
      abel_nf
  rw [key]
  group

theorem commutatorsNotClosed : ∃ a b c d : Two, ∀ e f : Two,
    e * f * e⁻¹ * f⁻¹ ≠ (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) := by
  refine ⟨⟨![1, 0, 0, 0], 0⟩, ⟨![0, 1, 0, 0], 0⟩, ⟨![0, 0, 1, 0], 0⟩, ⟨![0, 0, 0, 1], 0⟩,
    fun e f h => ?_⟩
  rw [commutator_two, commutator_two, commutator_two, mul_def] at h
  simp only [form_zero_left, add_zero, Two.mk.injEq] at h
  have h' : form e.v f.v - form f.v e.v = ![1, 0, 0, 0, 0, 1] := by
    rw [h.2]; decide
  have plucker : ∀ a b : Fin 4 → ZMod 2,
      (form a b - form b a) 0 * (form a b - form b a) 5
      - (form a b - form b a) 1 * (form a b - form b a) 4
      + (form a b - form b a) 2 * (form a b - form b a) 3 = 0 := by
    intro a b
    simp [form]
    ring
  have := plucker e.v f.v
  rw [h'] at this
  exact absurd this (by decide)

/-- x.grp.permutations.a5-simple.18.solution -/
theorem commutatorsOfAFive :
    (∀ x : alternatingGroup (Fin 5), ∃ a b : alternatingGroup (Fin 5), x = a * b * a⁻¹ * b⁻¹) ∧
    (c[0, 1, 2] * c[2, 3, 4] * (c[0, 1, 2])⁻¹ * (c[2, 3, 4])⁻¹ = (c[0, 3, 2] : Perm (Fin 5))) ∧
    (c[0, 1, 2] * c[0, 1, 3] * (c[0, 1, 2])⁻¹ * (c[0, 1, 3])⁻¹ =
      (swap 0 1 * swap 2 3 : Perm (Fin 5))) ∧
    ((swap 0 1 * swap 2 3) * c[0, 2, 4] * (swap 0 1 * swap 2 3)⁻¹ * (c[0, 2, 4])⁻¹ =
      (c[0, 1, 3, 4, 2] : Perm (Fin 5))) ∧
    (∃ x y : Perm (Fin 5), sign x = 1 ∧ sign y = 1 ∧ x ^ 5 = 1 ∧ x ≠ 1 ∧ y ^ 5 = 1 ∧ y ≠ 1 ∧
      (∀ g : Perm (Fin 5), sign g = 1 → g * x * g⁻¹ ≠ y) ∧
      ∀ z : Perm (Fin 5), z ^ 5 = 1 → z ≠ 1 →
        ∃ g : Perm (Fin 5), sign g = 1 ∧ (g * x * g⁻¹ = z ∨ g * y * g⁻¹ = z)) ∧
    (∀ a : Perm (Fin 4), sign a = 1 → ∀ b : Perm (Fin 4), sign b = 1 →
      a * b * a⁻¹ * b⁻¹ ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2} : Finset (Perm (Fin 4)))) ∧
    (∀ v ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))),
      ∃ a : Perm (Fin 4), sign a = 1 ∧ ∃ b : Perm (Fin 4), sign b = 1 ∧
        v = a * b * a⁻¹ * b⁻¹) ∧
    (∀ x : Perm (Fin 5), x ∈ alternatingGroup (Fin 5) ↔
      ∃ a b : Perm (Fin 5), x = a * b * a⁻¹ * b⁻¹) ∧
    (∀ (G : Type) [Group G] (a b : G), (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹) ∧
    (∃ (G : Type) (_ : Group G) (a b c d : G), ∀ e f : G,
      e * f * e⁻¹ * f⁻¹ ≠ (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹)) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, fiveCycleClasses,
    commutatorsInAFourSubset, commutatorsInAFourOnto, ?_, fun G _ a b => by group,
    ⟨Two, inferInstance, commutatorsNotClosed⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, h⟩ := everyElementOfAFive x (mem_alternatingGroup.1 hx)
    exact ⟨⟨a, mem_alternatingGroup.2 ha⟩, ⟨b, mem_alternatingGroup.2 hb⟩, Subtype.ext h⟩
  · intro x
    rw [mem_alternatingGroup]
    constructor
    · intro hx
      obtain ⟨a, _, b, _, h⟩ := everyElementOfAFive x hx
      exact ⟨a, b, h⟩
    · rintro ⟨a, b, rfl⟩
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (sign a), mul_inv_cancel_right,
        mul_inv_cancel]

/-! ### a5-simple 19 -/

/-- x.grp.permutations.a5-simple.19.solution -/
theorem orderSixty (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 60)
    (h5 : Nat.card {g : G // orderOf g = 5} = 24) :
    (∀ N : Subgroup G, N.Normal → Nat.card N = 30 ∨ Nat.card N = 60 ∨ Nat.card N ∣ 12) ∧
    (Nat.card {g : G // orderOf g = 3} = 20 →
      ∀ N : Subgroup G, N.Normal →
        Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 60) ∧
    (Nat.card {g : G // orderOf g = 3} = 20 → Nat.card {g : G // orderOf g = 2} = 15 →
      (∀ z : G, (∀ g : G, g * z = z * g) → z = 1) → IsSimpleGroup G) := by
  classical
  have bound : ∀ (N : Subgroup G), N.Normal → ∀ p : ℕ, p.Prime → ¬ p ∣ N.index →
      Nat.card {g : G // orderOf g = p} + 1 ≤ Nat.card N := by
    intro N _ p hp h
    apply card_bound
    · rw [orderOf_one]; exact fun e => hp.ne_one e.symm
    · exact fun g hg => mem_of_prime_not_dvd_index N g p hp (hg ▸ pow_orderOf_eq_one g) h
  have hdiv : Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide +kernel
  have data : ∀ N : Subgroup G,
      Nat.card N ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ) ∧
      N.index = 60 / Nat.card N := by
    intro N
    have hmd : Nat.card N * N.index = 60 := hG ▸ N.card_mul_index
    refine ⟨hdiv ▸ Nat.mem_divisors.2 ⟨⟨_, hmd.symm⟩, by norm_num⟩, ?_⟩
    rw [← hmd, Nat.mul_div_cancel_left _ Nat.card_pos]
  have a : ∀ N : Subgroup G, N.Normal →
      Nat.card N = 30 ∨ Nat.card N = 60 ∨ Nat.card N ∣ 12 := by
    intro N hN
    have b := bound N hN 5 Nat.prime_five
    obtain ⟨hm, hi⟩ := data N
    rw [h5, hi] at b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at b ⊢ <;> revert b <;> decide
  have b : Nat.card {g : G // orderOf g = 3} = 20 → ∀ N : Subgroup G, N.Normal →
      Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 60 := by
    intro h3 N hN
    have b3 := bound N hN 3 Nat.prime_three
    have b5 := bound N hN 5 Nat.prime_five
    obtain ⟨hm, hi⟩ := data N
    rw [h3, hi] at b3
    rw [h5, hi] at b5
    have both : ¬ 3 ∣ 60 / Nat.card N → ¬ 5 ∣ 60 / Nat.card N → 45 ≤ Nat.card N := by
      intro n3 n5
      have : Nat.card {g : G // orderOf g = 3 ∨ orderOf g = 5} + 1 ≤ Nat.card N := by
        apply card_bound
        · rw [orderOf_one]; omega
        · rintro g (hg | hg)
          · exact mem_of_prime_not_dvd_index N g 3 Nat.prime_three
              (hg ▸ pow_orderOf_eq_one g) (hi ▸ n3)
          · exact mem_of_prime_not_dvd_index N g 5 Nat.prime_five
              (hg ▸ pow_orderOf_eq_one g) (hi ▸ n5)
      have hdis : Disjoint (fun g : G => orderOf g = 3) (fun g => orderOf g = 5) := by
        rw [Pi.disjoint_iff]
        intro g
        rw [Prop.disjoint_iff]
        omega
      have := Fintype.ofFinite G
      have e : Nat.card {g : G // orderOf g = 3 ∨ orderOf g = 5} = 44 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_or_disjoint _ _ hdis,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h3, h5]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at b3 b5 both ⊢ <;> revert b3 b5 both <;> decide
  refine ⟨a, b, fun h3 h2 hz => ?_⟩
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine { eq_bot_or_eq_top_of_normal := fun N hN => ?_ }
  rcases b h3 N hN with h | h | h | h
  · exact Or.inl (Subgroup.card_eq_one.1 h)
  · exfalso
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h
    have hN1 : ∃ z ∈ N, z ≠ 1 ∧ ∀ w ∈ N, w ≠ 1 → w = z := by
      have huniv : ∀ w : N, w = x ∨ w = y := by
        intro w
        have : w ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ w
        simpa using this
      have h1 := huniv 1
      have mk : ∀ z : N, z ≠ 1 → (∀ w : N, w = 1 ∨ w = z) →
          ∃ z ∈ N, z ≠ 1 ∧ ∀ w ∈ N, w ≠ 1 → w = z := by
        intro z hz1 hw
        refine ⟨z, z.2, fun e => hz1 (Subtype.ext e), fun w hwN hw1 => ?_⟩
        rcases hw ⟨w, hwN⟩ with e | e
        · exact absurd (congrArg Subtype.val e) hw1
        · exact congrArg Subtype.val e
      rcases h1 with e | e
      · refine mk y (fun e' => hxy (e.symm.trans e'.symm)) (fun w => ?_)
        rw [e]; exact huniv w
      · refine mk x (fun e' => hxy (e'.trans e)) (fun w => ?_)
        rw [e]; exact (huniv w).symm
    obtain ⟨z, hzN, hz1, hu'⟩ := hN1
    apply hz1
    apply hz
    intro g
    have : g * z * g⁻¹ = z :=
      hu' _ (hN.conj_mem z hzN g) (fun hc => hz1 (conj_eq_one_iff.1 hc))
    calc g * z = g * z * g⁻¹ * g := by group
      _ = z * g := by rw [this]
  · exfalso
    have hi : N.index = 15 := by rw [(data N).2, h]
    have := bound N hN 2 Nat.prime_two (by rw [hi]; decide)
    omega
  · exact Or.inr (N.eq_top_of_card_eq (h.trans hG.symm))

/-! ### alternating-group 1 -/

/-- x.grp.permutations.alternating-group.01.solution
Points `1, …, n` are written `0, …, n - 1`. -/
theorem parities :
    sign (c[0, 1, 2, 3, 4, 5] : Perm (Fin 6)) = -1 ∧
    sign (swap 0 1 * c[2, 3, 4] * c[5, 6, 7, 8] : Perm (Fin 9)) = 1 ∧
    (∃ p : Perm (Fin 7), ⇑p = ![2, 0, 1, 6, 3, 4, 5] ∧ p = c[0, 2, 1] * c[3, 6, 5, 4] ∧
      sign p = -1) ∧
    (∀ i : Fin 8, Fin.revPerm i = 7 - i) ∧
    (Fin.revPerm : Perm (Fin 8)) = swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 ∧
    sign (Fin.revPerm : Perm (Fin 8)) = 1 ∧
    sign (c[0, 1, 2] * c[1, 2, 3] * swap 3 4 : Perm (Fin 5)) = -1 ∧
    (c[0, 1, 2] * c[1, 2, 3] * swap 3 4 : Perm (Fin 5)) = swap 0 1 * c[2, 3, 4] := by
  refine ⟨by decide, by decide, ⟨c[0, 2, 1] * c[3, 6, 5, 4], by decide +kernel, rfl, by decide⟩,
    by decide, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩

/-! ### alternating-group 2 -/

def partitionsOfSix : List (Multiset ℕ) :=
  [{1,1,1,1,1,1}, {2,1,1,1,1}, {2,2,1,1}, {2,2,2}, {3,1,1,1}, {3,2,1}, {3,3}, {4,1,1}, {4,2},
    {5,1}, {6}]

theorem elevenPartitions : Fintype.card (Nat.Partition 6) = 11 := by
  have table : ∀ (a : Fin 7) (b : Fin 4) (c : Fin 3) (d e f : Fin 2),
      (a : ℕ) + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 = 6 →
      Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c 3 +
        Multiset.replicate d 4 + Multiset.replicate e 5 + Multiset.replicate f 6 ∈
        partitionsOfSix := by decide +kernel
  have mem : ∀ p : Nat.Partition 6, p.parts ∈ partitionsOfSix := by
    intro p
    have hsub : p.parts.toFinset ⊆ {1, 2, 3, 4, 5, 6} := by
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      have h1 := p.parts_pos hx
      have h2 := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdec : p.parts = ∑ i ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
        Multiset.replicate (p.parts.count i) i := by
      conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq p.parts]
      simp only [Multiset.nsmul_singleton]
      exact Finset.sum_subset hsub fun x _ hx => by
        rw [Multiset.count_eq_zero_of_notMem (by simpa using hx)]; rfl
    have hsum := congrArg Multiset.sum hdec
    rw [p.parts_sum] at hsum
    simp [Finset.sum_insert] at hdec hsum
    have := table ⟨p.parts.count 1, by omega⟩ ⟨p.parts.count 2, by omega⟩
      ⟨p.parts.count 3, by omega⟩ ⟨p.parts.count 4, by omega⟩ ⟨p.parts.count 5, by omega⟩
      ⟨p.parts.count 6, by omega⟩ (by dsimp only; omega)
    dsimp only at this
    rw [hdec]
    simpa only [add_assoc] using this
  have all : ∀ m ∈ partitionsOfSix, (∀ i ∈ m, 0 < i) ∧ m.sum = 6 := by decide +kernel
  have hn : partitionsOfSix.Nodup := by decide +kernel
  have himg : (Finset.univ : Finset (Nat.Partition 6)).image Nat.Partition.parts =
      partitionsOfSix.toFinset := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨p, rfl⟩
      exact mem p
    · intro hm
      exact ⟨⟨m, fun hi => (all m hm).1 _ hi, (all m hm).2⟩, rfl⟩
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _
    (fun p q h => Nat.Partition.ext h), himg, List.toFinset_card_of_nodup hn]
  rfl

/-- x.grp.permutations.alternating-group.02.solution -/
theorem evenTypesAndCounts :
    (∀ x : Perm (Fin 6), sign x = 1 ↔
      x.cycleType ∈ [0, {2, 2}, {3}, {3, 3}, {4, 2}, {5}]) ∧
    [({} : Multiset ℕ), {2, 2}, {3}, {3, 3}, {4, 2}, {5}].map
      (fun m => Nat.card {x : Perm (Fin 6) // x.cycleType = m}) = [1, 45, 40, 40, 90, 144] ∧
    1 + 45 + 40 + 40 + 90 + 144 = 360 ∧
    Nat.card (alternatingGroup (Fin 6)) = 360 ∧ Nat.factorial 6 / 2 = 360 ∧
    Fintype.card (Nat.Partition 6) = 11 := by
  have count : ∀ m : Multiset ℕ, Nat.card {x : Perm (Fin 6) // x.cycleType = m} =
      if (m.sum ≤ 6 ∧ ∀ a ∈ m, 2 ≤ a) then
        Nat.factorial 6 / (Nat.factorial (6 - m.sum) * m.prod *
          ∏ n ∈ m.toFinset, Nat.factorial (m.count n))
      else 0 := by
    intro m
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := card_of_cycleType (α := Fin 6) m
    simpa only [Fintype.card_fin] using this
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, ?_, rfl, ?_, rfl, elevenPartitions⟩
  · simpa only [List.mem_cons, List.not_mem_nil, or_false] using evenTypesOfSix x h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [sign_of_cycleType]
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide
  · simp only [List.map_cons, List.map_nil, count]
    decide +kernel
  · rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

/-! ### alternating-group 3 -/

/-- x.grp.permutations.alternating-group.03.solution -/
theorem oddPermutations :
    (∀ n : ℕ, 2 ≤ n → ¬ ∃ H : Subgroup (Perm (Fin n)), ∀ σ, σ ∈ H ↔ sign σ = -1) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (σ τ : Perm α),
      sign σ = -1 → sign τ = -1 → sign (σ * τ) = 1) ∧
    (¬ ∃ H : Subgroup (Perm (Fin 4)), ∀ σ, σ ∈ H ↔ sign σ = -1 ∨ σ = 1) ∧
    (∃ H : Subgroup (Perm (Fin 2)), ∀ σ, σ ∈ H ↔ sign σ = -1 ∨ σ = 1) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (τ : Perm α), sign τ = -1 →
      Set.BijOn (fun σ => τ * σ) {σ | sign σ = 1} {σ | sign σ = -1}) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (a b c : Perm α),
      a.IsThreeCycle → b.IsThreeCycle → c.IsThreeCycle → sign (a * b * c) ≠ -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro n _ ⟨H, hH⟩
    have := (hH 1).1 H.one_mem
    rw [map_one] at this
    exact absurd this (by decide)
  · intro α _ _ σ τ hσ hτ
    rw [map_mul, hσ, hτ]; rfl
  · rintro ⟨H, hH⟩
    have h1 : swap (0 : Fin 4) 1 ∈ H := (hH _).2 (Or.inl (sign_swap (by decide)))
    have h2 : swap (1 : Fin 4) 2 ∈ H := (hH _).2 (Or.inl (sign_swap (by decide)))
    rcases (hH _).1 (H.mul_mem h1 h2) with h | h
    · rw [map_mul, sign_swap (by decide), sign_swap (by decide)] at h
      exact absurd h (by decide)
    · exact absurd h (by decide)
  · have h : ∀ σ : Perm (Fin 2), sign σ = -1 ∨ σ = 1 := by decide
    exact ⟨⊤, fun σ => ⟨fun _ => h σ, fun _ => Subgroup.mem_top _⟩⟩
  · intro α _ _ τ hτ
    refine ⟨fun σ hσ => ?_, (mul_right_injective τ).injOn, fun σ hσ => ?_⟩
    · show sign (τ * σ) = -1
      rw [map_mul, hτ, show sign σ = 1 from hσ, mul_one]
    · refine ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left _ _⟩
      show sign (τ⁻¹ * σ) = 1
      rw [map_mul, map_inv, hτ, show sign σ = -1 from hσ]; rfl
  · intro α _ _ a b c ha hb hc
    rw [map_mul, map_mul, ha.sign, hb.sign, hc.sign]
    decide

end Arche.Lessons.Sol.L3.B28
