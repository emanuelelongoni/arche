import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.SubgroupsOfCyclic

open Subgroup

variable {G : Type*} [Group G]

-- grp.foundations.subgroups-of-cyclic.proof-least-positive-exponent
private theorem minimalPositiveExponent (g : G) (H : Subgroup G)
    (existsPositive : ∃ n : ℕ, 0 < n ∧ g ^ (n : ℤ) ∈ H) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℤ, g ^ k ∈ H ↔ (m : ℤ) ∣ k := by
  classical
  let m := Nat.find existsPositive
  obtain ⟨pos, hm⟩ := Nat.find_spec existsPositive
  refine ⟨m, pos, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    let d : ℤ := m
    let q := k / d
    let r := k % d
    have split : d * q + r = k := Int.mul_ediv_add_emod _ _
    have repr : r = k + d * (-q) := by linarith
    have hr : g ^ r ∈ H := by
      rw [repr, zpow_add, zpow_mul]
      exact H.mul_mem hk (H.zpow_mem hm _)
    have dpos : 0 < d := by change 0 < (m : ℤ); exact_mod_cast (show 0 < m from pos)
    have lower : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt dpos)
    have upper : r < d := Int.emod_lt_of_pos _ dpos
    have zero : r = 0 := by
      by_contra hn
      have less := Nat.find_min' existsPositive (m := r.toNat)
        ⟨by omega, by rwa [Int.toNat_of_nonneg lower]⟩
      change m ≤ r.toNat at less
      omega
    exact ⟨q, by linarith⟩
  · rintro ⟨q, rfl⟩
    rw [zpow_mul]
    exact H.zpow_mem hm q

private theorem powersFromExponentCondition (g : G) (hg : zpowers g = ⊤)
    (H : Subgroup G) (m : ℕ) (h : ∀ k : ℤ, g ^ k ∈ H ↔ (m : ℤ) ∣ k) :
    H = zpowers (g ^ (m : ℤ)) := by
  ext x
  have hx : x ∈ zpowers g := hg ▸ mem_top _
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := (h k).mp hx
    exact mem_zpowers_iff.mpr ⟨q, by rw [← zpow_mul, ← hq]⟩
  · intro hx
    obtain ⟨q, he⟩ := mem_zpowers_iff.mp hx
    rw [← he, ← zpow_mul]
    exact (h _).mpr ⟨q, rfl⟩

theorem finiteCyclicSubgroupByDivision (g : G) (hg : zpowers g = ⊤) (finite : IsOfFinOrder g)
    (H : Subgroup G) : ∃ m : ℕ, 0 < m ∧ m ∣ orderOf g ∧ H = zpowers (g ^ (m : ℤ)) := by
  have positive : ∃ n : ℕ, 0 < n ∧ g ^ (n : ℤ) ∈ H :=
    ⟨orderOf g, orderOf_pos_iff.mpr finite, by rw [zpow_natCast, pow_orderOf_eq_one]; exact H.one_mem⟩
  obtain ⟨m, hm, criterion⟩ := minimalPositiveExponent g H positive
  have period : g ^ (orderOf g : ℤ) ∈ H := by
    rw [zpow_natCast, pow_orderOf_eq_one]
    exact H.one_mem
  exact ⟨m, hm, by exact_mod_cast (criterion _).mp period, powersFromExponentCondition g hg H m criterion⟩

-- grp.foundations.subgroups-of-cyclic.proof-pull-back-to-the-integers
private def exponentsIn (g : G) (H : Subgroup G) : AddSubgroup ℤ where
  carrier := {k | g ^ k ∈ H}
  zero_mem' := by change g ^ (0 : ℤ) ∈ H; rw [zpow_zero]; exact H.one_mem
  add_mem' := by intro i j hi hj; change g ^ (i + j) ∈ H; rw [zpow_add]; exact H.mul_mem hi hj
  neg_mem' := by intro i hi; change g ^ (-i) ∈ H; rw [zpow_neg]; exact H.inv_mem hi

private theorem exponentSubgroupIsMultiples (g : G) (H : Subgroup G) :
    ∃ m : ℕ, ∀ k : ℤ, k ∈ exponentsIn g H ↔ (m : ℤ) ∣ k := by
  let E := exponentsIn g H
  let := E.isAddCyclic
  obtain ⟨c, hc⟩ := IsAddCyclic.exists_zsmul_surjective (G := E)
  refine ⟨c.val.natAbs, ?_⟩
  intro k
  change k ∈ E ↔ (c.val.natAbs : ℤ) ∣ k
  have absDvd : (c.val.natAbs : ℤ) ∣ k ↔ c.val ∣ k := by
    simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [absDvd]
  constructor
  · intro hk
    obtain ⟨q, hq⟩ := hc ⟨k, hk⟩
    have he := congrArg Subtype.val hq
    change q • c.val = k at he
    rw [zsmul_eq_mul, mul_comm] at he
    exact ⟨q, he.symm⟩
  · rintro ⟨q, rfl⟩
    rw [mul_comm]
    have h := E.zsmul_mem c.property q
    rwa [zsmul_eq_mul] at h

theorem cyclicSubgroupByPullback (g : G) (hg : zpowers g = ⊤) (H : Subgroup G) :
    ∃ m : ℕ, m ∣ orderOf g ∧ H = zpowers (g ^ (m : ℤ)) := by
  obtain ⟨m, h⟩ := exponentSubgroupIsMultiples g H
  have period : (orderOf g : ℤ) ∈ exponentsIn g H := by
    change g ^ (orderOf g : ℤ) ∈ H
    rw [zpow_natCast, pow_orderOf_eq_one]
    exact H.one_mem
  exact ⟨m, by exact_mod_cast (h _).mp period, powersFromExponentCondition g hg H m h⟩

-- grp.foundations.subgroups-of-cyclic.proof-uniqueness-by-solutions
theorem subgroupOfRootCount [Fintype G] (H : Subgroup G) (g : G)
    (hcyclic : H = zpowers g) (d : ℕ) (size : Nat.card H = d)
    (count : {x : G | x ^ d = 1}.ncard ≤ d) :
    (H : Set G) = {x : G | x ^ d = 1} := by
  have period : g ^ d = 1 := by rw [← size, hcyclic, Nat.card_zpowers, pow_orderOf_eq_one]
  have sub : (H : Set G) ⊆ {x : G | x ^ d = 1} := by
    intro x hx
    change x ∈ H at hx
    rw [hcyclic] at hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    change (g ^ k) ^ d = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, period, one_zpow]
  exact Set.eq_of_subset_of_ncard_le sub (size ▸ count)

-- grp.foundations.subgroup-lattice-of-cyclic.proof-containment-is-divisibility
theorem cyclicContainmentByDivisibility (g : G) (a b : ℤ) (hb : b ∣ (orderOf g : ℤ)) :
    zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ b ∣ a := by
  constructor
  · intro incl
    obtain ⟨t, h⟩ := mem_zpowers_iff.mp (incl (mem_zpowers _))
    rw [← zpow_mul] at h
    have difference : (orderOf g : ℤ) ∣ a - b * t :=
      orderOf_dvd_sub_iff_zpow_eq_zpow.mpr h.symm
    obtain ⟨s, hs⟩ := dvd_trans hb difference
    exact ⟨t + s, by linarith⟩
  · rintro ⟨t, rfl⟩
    apply zpowers_le.mpr
    exact mem_zpowers_iff.mpr ⟨t, (zpow_mul g b t).symm⟩

-- grp.foundations.subgroup-lattice-of-cyclic.proof-pull-back-to-the-integers
private def imageOfExponents (g : G) (E : AddSubgroup ℤ) : Subgroup G where
  carrier := {x | ∃ k ∈ E, g ^ k = x}
  one_mem' := ⟨0, E.zero_mem, zpow_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    exact ⟨i + j, E.add_mem hi hj, zpow_add g i j⟩
  inv_mem' := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨-i, E.neg_mem hi, zpow_neg g i⟩

theorem imageOfPullback (g : G) (hg : zpowers g = ⊤) (H : Subgroup G) :
    imageOfExponents g (exponentsIn g H) = H := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hx
    have whole : x ∈ zpowers g := hg ▸ mem_top _
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp whole
    exact ⟨k, hx, rfl⟩

theorem pullbackOfImage (g : G) (E : AddSubgroup ℤ)
    (periods : ∀ k : ℤ, (orderOf g : ℤ) ∣ k → k ∈ E) :
    exponentsIn g (imageOfExponents g E) = E := by
  ext k
  constructor
  · rintro ⟨j, hj, he⟩
    have d := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he.symm
    have h := E.add_mem (periods _ d) hj
    rwa [sub_add_cancel] at h
  · intro hk
    exact ⟨k, hk, rfl⟩

-- grp.foundations.subgroups-of-infinite-cyclic.proof-least-positive-exponent
theorem infiniteCyclicContainment (g : G) (ho : orderOf g = 0) (a b : ℤ) :
    zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ b ∣ a :=
  cyclicContainmentByDivisibility g a b (by rw [ho, Nat.cast_zero]; exact dvd_zero _)

-- grp.foundations.subgroups-of-infinite-cyclic.proof-transport-from-z
theorem infiniteCyclicTransport (g : G) (hg : zpowers g = ⊤) (ho : orderOf g = 0)
    (H : Subgroup G) (E : AddSubgroup ℤ) :
    imageOfExponents g (exponentsIn g H) = H ∧ exponentsIn g (imageOfExponents g E) = E := by
  refine ⟨imageOfPullback g hg H, pullbackOfImage g E ?_⟩
  intro k h
  rw [ho, Nat.cast_zero, zero_dvd_iff] at h
  rw [h]
  exact E.zero_mem

section PrimeOrder

private theorem generative (G : Type*) [Group G] (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤)
    (g : G) (hg : g ≠ 1) : zpowers g = ⊤ := by
  rcases only (zpowers g) with h | h
  · have m : g ∈ zpowers g := mem_zpowers _
    rw [h, mem_bot] at m
    exact (hg m).elim
  · exact h

private theorem primeCaseIsFinite (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤)
    (g : G) (hg : g ≠ 1) : IsOfFinOrder g := by
  by_contra inf
  have zero := orderOf_eq_zero_iff.mpr inf
  have square : g ^ (2 : ℤ) ≠ 1 := by
    intro he
    have d := orderOf_dvd_iff_zpow_eq_one.mpr he
    rw [zero, Nat.cast_zero, zero_dvd_iff] at d
    norm_num at d
  have h : zpowers g ≤ zpowers (g ^ (2 : ℤ)) := by rw [generative G only g hg, generative G only _ square]
  have d := (infiniteCyclicContainment g zero 1 2).mp (by rwa [zpow_one])
  norm_num at d

-- grp.foundations.no-proper-subgroups.proof-any-element-generates
theorem twoSubgroupsByDivisorList (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) (g : G) (hg : g ≠ 1) :
    Nat.Prime (orderOf g) := by
  have finite := primeCaseIsFinite only g hg
  have gt := orderOf_pos_iff.mpr finite
  have neOne : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega, ?_⟩
  intro d hd le
  by_contra hn
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos le gt
  let c := orderOf g / d
  have cd : c ∣ orderOf g := Nat.div_dvd_of_dvd le
  have count : Nat.card (zpowers (g ^ c)) = d := by
    rw [Nat.card_zpowers, finite.orderOf_pow, Nat.gcd_eq_right cd, Nat.div_div_self le (ne_of_gt gt)]
  rcases only (zpowers (g ^ c)) with h | h
  · rw [h, Subgroup.card_bot] at count
    exact hn count.symm
  · have eq : Nat.card (zpowers (g ^ c)) = Nat.card (zpowers g) := by
      rw [h, generative G only g hg]
    rw [count, Nat.card_zpowers] at eq
    omega

-- grp.foundations.no-proper-subgroups.proof-every-power-generates
theorem twoSubgroupsByPowerOrders (only : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) (g : G) (hg : g ≠ 1) :
    Nat.Prime (orderOf g) := by
  have finite := primeCaseIsFinite only g hg
  have gt := orderOf_pos_iff.mpr finite
  have neOne : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega, ?_⟩
  intro k hk d
  by_contra hn
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos d gt
  have neq : g ^ k ≠ 1 := fun h => (not_le_of_gt hk) (Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one h))
  have eq : zpowers (g ^ k) = zpowers g := (generative G only _ neq).trans (generative G only _ hg).symm
  have counts := congrArg (fun H : Subgroup G => Nat.card H) eq
  rw [Nat.card_zpowers, Nat.card_zpowers, finite.orderOf_pow, Nat.gcd_eq_right d] at counts
  have exactMul := Nat.div_mul_cancel d
  rw [counts] at exactMul
  have hk1 := Nat.eq_of_mul_eq_mul_left gt (exactMul.trans (Nat.mul_one _).symm)
  exact hn hk1

end PrimeOrder

section Chains

-- grp.foundations.chain-of-subgroups-cyclic.proof-maximal-cyclic-subgroup
theorem chainIsCyclicByLargestCyclic [Fintype G] (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) :
    ∃ g : G, zpowers g = ⊤ := by
  classical
  obtain ⟨g, _, largest⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun x => Nat.card (zpowers x)) Finset.univ_nonempty
  refine ⟨g, top_le_iff.mp ?_⟩
  intro x _
  rcases chain (zpowers x) (zpowers g) with sub | sub
  · exact sub (mem_zpowers x)
  · have h : (zpowers g : Set G) = zpowers x := by
      apply Set.eq_of_subset_of_ncard_le sub
      exact largest x (Finset.mem_univ _)
    have eq : zpowers g = zpowers x := SetLike.coe_injective h
    exact eq.symm ▸ mem_zpowers x

-- grp.foundations.chain-of-subgroups-cyclic.proof-largest-proper-subgroup
theorem chainIsCyclicByLargestProper [Fintype G] [Nontrivial G]
    (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H)
    (extendProper : ∀ H : Subgroup G, H ≠ ⊤ → ∃ K : Subgroup G, H ≤ K ∧ IsCoatom K) :
    ∃ g : G, zpowers g = ⊤ := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  let proper := (Finset.univ : Finset (Subgroup G)).filter (· ≠ ⊤)
  have ne : proper.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_ne_top⟩⟩
  obtain ⟨M, hM, max⟩ := Finset.exists_max_image proper (fun H => Nat.card H) ne
  have biggest (K : Subgroup G) (hK : K ≠ ⊤) : K ≤ M := by
    rcases chain K M with sub | sub
    · exact sub
    · have eq : (M : Set G) = K :=
        Set.eq_of_subset_of_ncard_le sub (max K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩))
      exact (SetLike.coe_injective eq).symm.le
  have notTop : M ≠ ⊤ := (Finset.mem_filter.mp hM).2
  have outside : ∃ g : G, g ∉ M := by
    by_contra all
    apply notTop
    apply top_le_iff.mp
    intro g _
    by_contra no
    exact all ⟨g, no⟩
  obtain ⟨g, hg⟩ := outside
  refine ⟨g, ?_⟩
  by_contra h
  obtain ⟨K, hK, cK⟩ := extendProper _ h
  exact hg (biggest K cK.1 (hK (mem_zpowers g)))

end Chains

end Arche.Lessons.Foundations.SubgroupsOfCyclic

namespace Arche.Lessons.Foundations.SubgroupsOfCyclic

-- grp.foundations.eg-subgroups-of-c24
theorem divisorsOfTwentyFour : (24 : ℕ).divisors = {1, 2, 3, 4, 6, 8, 12, 24} := by decide

theorem twoSubgroupsOfTwentyFour :
    Nat.gcd 24 9 = 3 ∧ Nat.gcd 24 20 = 4 ∧
    24 / 3 = 8 ∧ 24 / 4 = 6 ∧ Nat.gcd 8 6 = 2 ∧ Nat.lcm 8 6 = 24 ∧
    Nat.lcm 3 4 = 12 ∧ Nat.gcd 3 4 = 1 := by decide

-- grp.foundations.eg-subgroups-of-c30-and-prime-powers
theorem divisorsThirtyAndThirtyTwo :
    (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} ∧
    (32 : ℕ).divisors = {1, 2, 4, 8, 16, 32} ∧
    (∀ a b : Fin 6, (2 : ℕ) ^ (a : ℕ) ∣ 2 ^ (b : ℕ) ∨ 2 ^ (b : ℕ) ∣ 2 ^ (a : ℕ)) := by
  decide

-- grp.foundations.eg-subgroup-of-order-4-mod-13
theorem powersOfTwoModThirteen :
    (List.range 12).map (fun k => (2 : ZMod 13) ^ (k + 1)) =
      [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1] ∧
    (List.range 4).map (fun k => (8 : ZMod 13) ^ (k + 1)) = [8, 12, 5, 1] := by
  decide

theorem rootsModThirteen :
    ((Finset.univ : Finset (ZMod 13)).filter (fun x => x ^ 4 = 1)) = {1, 5, 8, 12} ∧
    ((Finset.univ : Finset (ZMod 13)).filter (fun x => x ^ 2 = 1 ∧ x ≠ 1)) = {12} := by
  decide

-- x.grp.foundations.subgroups-of-cyclic.02
theorem powersOfThreeModSeventeen :
    (List.range 16).map (fun k => (3 : ZMod 17) ^ (k + 1)) =
      [3, 9, 10, 13, 5, 15, 11, 16, 14, 8, 7, 4, 12, 2, 6, 1] ∧
    (List.range 4).map (fun k => (13 : ZMod 17) ^ (k + 1)) = [13, 16, 4, 1] ∧
    (List.range 8).map (fun k => (9 : ZMod 17) ^ (k + 1)) = [9, 13, 15, 16, 8, 4, 2, 1] ∧
    (16 : ℕ).divisors = {1, 2, 4, 8, 16} := by
  decide

-- x.grp.foundations.subgroups-of-cyclic.09
theorem countTheDivisors :
    ([60, 64, 97, 100, 120, 72, 360] : List ℕ).map (fun n => n.divisors.card) =
      [12, 7, 2, 9, 16, 12, 24] := by decide

end Arche.Lessons.Foundations.SubgroupsOfCyclic
