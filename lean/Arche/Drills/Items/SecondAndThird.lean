import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.homs.isomorphism-theorems.second-and-third`.
`G ⧸ N` is the set of cosets `aN`. `H ⊓ K` is the intersection. `H ⊔ N` is the smallest subgroup that contains
`H` and `N`; for a normal `N` it is the set `HN` of all products. `H.index` is the index of `H` in the group,
and `H.relIndex K` the index of `H ∩ K` in `K`, which is the index of `H` in `K` if `H` lies in `K`.
`N.subgroupOf H` is `H ∩ N`, seen as a subgroup of `H`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.SecondAndThird

/-! ### Fill in the diamond -/

/-- The group `ℤ/240`, written multiplicatively. -/
abbrev C240 := Multiplicative (ZMod 240)

/-- The subgroup of `ℤ/240` that the class of `n` generates. -/
abbrev gen (n : ZMod 240) : Subgroup C240 := Subgroup.zpowers (Multiplicative.ofAdd n)

theorem card_gen (n : ZMod 240) (k : ℕ) (hk : 0 < k) (h : k • n = 0)
    (h' : ∀ m, m < k → 0 < m → m • n ≠ 0) : Nat.card (gen n) = k := by
  rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
  exact (addOrderOf_eq_iff hk).2 ⟨h, h'⟩

/-- Drill `dev.grp.homs.isomorphism-theorems.second-and-third/go-round-the-diamond`. For every group `G` with
`240` elements, every normal subgroup `N` with `12` and every subgroup `H` with `10` elements such that
`H ∩ N` has `2`: the group `HN/N` has `5` elements, `HN` has `60`, `H` has index `6` in `HN`, and `HN` has
index `4` in `G`. Then the explanation: `HN` is the set of products, `HN/N` is isomorphic to `H/(H ∩ N)`, this
has `5` elements, and `H ∩ N` has index `6` in `N`. Last, the subgroups with `12` and `10` elements of
`ℤ/240` meet all the assumptions: such subgroups exist, and any two have `2` elements in common. -/
theorem go_round_the_diamond :
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal], Nat.card G = 240 → Nat.card N = 12 →
      Nat.card H = 10 → Nat.card (H ⊓ N : Subgroup G) = 2 →
      (Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) = 5 ∧
        Nat.card (H ⊔ N : Subgroup G) = 60 ∧ H.relIndex (H ⊔ N) = 6 ∧ (H ⊔ N).index = 4) ∧
      ((H ⊔ N : Subgroup G) : Set G) = {g | ∃ h ∈ H, ∃ n ∈ N, h * n = g} ∧
      Nonempty (H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) ∧
      Nat.card (H ⧸ N.subgroupOf H) = 5 ∧ (H ⊓ N).relIndex N = 6) ∧
    (Nat.card C240 = 240 ∧ (∃ N : Subgroup C240, Nat.card N = 12) ∧ (∃ H : Subgroup C240, Nat.card H = 10) ∧
      ∀ N H : Subgroup C240, Nat.card N = 12 → Nat.card H = 10 →
        Nat.card (H ⊓ N : Subgroup C240) = 2) := by
  constructor
  · intro G _ N H _ hG hN hH hi
    have e := QuotientGroup.quotientInfEquivProdNormalQuotient H N
    have a : Nat.card (H ⧸ N.subgroupOf H) = 5 := by
      have := N.relIndex_mul_card H
      rw [inf_comm, hi, hH] at this
      change N.relIndex H = 5
      omega
    have b : Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) = 5 :=
      (Nat.card_congr e.toEquiv).symm.trans a
    have c : Nat.card (H ⊔ N : Subgroup G) = 60 := by
      have := N.relIndex_mul_card (H ⊔ N)
      rw [inf_eq_left.2 le_sup_right, hN, show N.relIndex (H ⊔ N) = 5 from b] at this
      omega
    refine ⟨⟨b, c, ?_, ?_⟩, ?_, ⟨e⟩, a, ?_⟩
    · have := H.relIndex_mul_card (H ⊔ N)
      rw [inf_eq_left.2 le_sup_left, hH, c] at this
      omega
    · have := (H ⊔ N).index_mul_card
      rw [c, hG] at this
      omega
    · rw [Subgroup.mul_normal]; rfl
    · have := (H ⊓ N).relIndex_mul_card N
      rw [inf_eq_left.2 inf_le_right, hi, hN] at this
      omega
  · have n240 : Nat.card C240 = 240 := Nat.card_zmod 240
    refine ⟨n240, ⟨gen 20, card_gen _ _ (by decide) (by decide) (by decide)⟩,
      ⟨gen 24, card_gen _ _ (by decide) (by decide) (by decide)⟩, fun N H hN hH => ?_⟩
    have d1 : Nat.card (H ⊓ N : Subgroup C240) ∣ 2 := by
      have h1 := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ N ≤ H)
      have h2 := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ N ≤ N)
      rw [hH] at h1; rw [hN] at h2
      exact Nat.dvd_gcd h1 h2
    have n2 : Nat.card (gen 120) = 2 := card_gen _ _ (by decide) (by decide) (by decide)
    refine Nat.dvd_antisymm d1 ?_
    rw [← n2]
    refine Subgroup.card_dvd_of_le (le_inf ?_ ?_)
    · rw [IsCyclic.subgroup_le_iff_card_dvd, n2, hH]; decide
    · rw [IsCyclic.subgroup_le_iff_card_dvd, n2, hN]; decide

/-! ### Is anything lost? -/

/-- A subgroup `H` with `H ∩ N = {e}` and `HN = G` is a copy of `G/N`. -/
theorem copy {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (hi : H ⊓ N = ⊥)
    (hp : ∀ g : G, ∃ h ∈ H, ∃ n ∈ N, h * n = g) : Nonempty (H ≃* G ⧸ N) := by
  refine ⟨MulEquiv.ofBijective ((QuotientGroup.mk' N).comp H.subtype) ⟨?_, fun q => ?_⟩⟩
  · refine (injective_iff_map_eq_one _).2 fun a ha => ?_
    have h1 : (a : G) ∈ H ⊓ N := ⟨a.2, (QuotientGroup.eq_one_iff _).1 ha⟩
    rw [hi] at h1
    exact Subtype.ext h1
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh, n, hn, rfl⟩ := hp g
    exact ⟨⟨h, hh⟩, (QuotientGroup.mk_mul_of_mem h hn).symm⟩

/-- Drill `dev.grp.homs.isomorphism-theorems.second-and-third/a-copy-inside`. The answer is no: not for every
group `G` and every normal subgroup `N` is there a subgroup isomorphic to `G/N`. In the example, `ℤ/2ℤ` has two
elements; a subgroup of `ℤ` with an element `x ≠ 0` contains all multiples `nx`, which are different, and is
infinite; so no subgroup of `ℤ` is isomorphic to `ℤ/2ℤ`. For every group: a subgroup `H` with
`H ∩ N = {e}` and `HN = G` is isomorphic to `G/N`. In the example there is no such `H`. -/
theorem a_copy_inside :
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ N)) ∧
    (Nat.card (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) = 2 ∧
      (∀ H : AddSubgroup ℤ, ∀ x ∈ H, x ≠ 0 →
        (∀ n : ℕ, n • x ∈ H) ∧ Function.Injective (fun n : ℕ => n • x) ∧ Infinite H) ∧
      ∀ H : AddSubgroup ℤ, ¬ Nonempty (H ≃+ ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ))) ∧
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal], H ⊓ N = ⊥ →
      (∀ g : G, ∃ h ∈ H, ∃ n ∈ N, h * n = g) → Nonempty (H ≃* G ⧸ N)) ∧
    (∀ H : AddSubgroup ℤ, ¬ (H ⊓ AddSubgroup.zmultiples (2 : ℤ) = ⊥ ∧
      ∀ g : ℤ, ∃ h ∈ H, ∃ n ∈ AddSubgroup.zmultiples (2 : ℤ), h + n = g)) := by
  have two : Nat.card (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) = 2 := by
    rw [← AddSubgroup.index_eq_card, Int.index_zmultiples]; rfl
  have inj : ∀ x : ℤ, x ≠ 0 → Function.Injective (fun n : ℕ => n • x) := fun x hx m n h => by
    simpa [hx] using h
  have inf : ∀ H : AddSubgroup ℤ, ∀ x ∈ H, x ≠ 0 → Infinite H := fun H x hx h0 =>
    Infinite.of_injective (fun n : ℕ => (⟨n • x, H.nsmul_mem hx n⟩ : H))
      fun m n h => inj x h0 (congrArg Subtype.val h)
  have none : ∀ H : AddSubgroup ℤ, Nat.card H ≠ 2 := by
    intro H h
    by_cases h0 : ∃ x ∈ H, x ≠ 0
    · obtain ⟨x, hx, h0⟩ := h0
      have := inf H x hx h0
      rw [Nat.card_eq_zero_of_infinite] at h
      omega
    · push Not at h0
      rw [(AddSubgroup.eq_bot_iff_forall H).2 h0, AddSubgroup.card_bot] at h
      omega
  refine ⟨fun h => ?_, ⟨two, fun H x hx h0 => ⟨fun n => H.nsmul_mem hx n, inj x h0, inf H x hx h0⟩,
    fun H ⟨e⟩ => none H ((Nat.card_congr e.toEquiv).trans two)⟩, fun _ _ N H _ => copy N H, fun H ⟨hi, hp⟩ => ?_⟩
  · obtain ⟨H, ⟨e⟩⟩ := h (Multiplicative ℤ) (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup
    exact none (Subgroup.toAddSubgroup' H) ((Nat.card_congr e.toEquiv).trans two)
  · obtain ⟨h, hh, n, hn, e⟩ := hp 1
    have h2 : 2 * h ∈ H ⊓ AddSubgroup.zmultiples (2 : ℤ) :=
      ⟨by simpa [two_mul] using H.add_mem hh hh, Int.mem_zmultiples_iff.2 ⟨h, rfl⟩⟩
    rw [hi, AddSubgroup.mem_bot] at h2
    have := Int.mem_zmultiples_iff.1 hn
    omega

/-! ### No subgroup is normal -/

section AnyTwo

variable {G : Type*} [Group G]

/-- `HK`, the set of all products `hk`. -/
def products (H K : Subgroup G) : Set G := {g | ∃ h ∈ H, ∃ k ∈ K, h * k = g}

/-- The left cosets `gK` that lie in `HK`. -/
def cosetsInside (H K : Subgroup G) : Set (Set G) :=
  {C | (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ products H K}

/-- The left cosets of `K` that lie in `HK` are the `hK`. -/
theorem mem_cosetsInside (H K : Subgroup G) (C : Set G) :
    C ∈ cosetsInside H K ↔ ∃ h ∈ H, C = h • (K : Set G) := by
  constructor
  · rintro ⟨⟨g, rfl⟩, hC⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := hC ⟨1, K.one_mem, mul_one g⟩
    exact ⟨h, hh, ((leftCoset_eq_iff K).2 (by simpa using hk)).symm⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨h, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨h, hh, k, hk, rfl⟩

/-- `hK = h'K` says that `h` and `h'` lie in the same left coset of `H ∩ K`. -/
theorem same_coset (H K : Subgroup G) {h h' : G} (hh : h ∈ H) (hh' : h' ∈ H) :
    h • (K : Set G) = h' • (K : Set G) ↔
      h • ((H ⊓ K : Subgroup G) : Set G) = h' • ((H ⊓ K : Subgroup G) : Set G) := by
  rw [leftCoset_eq_iff, leftCoset_eq_iff, Subgroup.mem_inf]
  exact (and_iff_right (H.mul_mem (H.inv_mem hh) hh')).symm

/-- There are `[H : H ∩ K]` cosets of `K` in `HK`. -/
theorem ncard_cosetsInside (H K : Subgroup G) : (cosetsInside H K).ncard = (H ⊓ K).relIndex H := by
  rw [Subgroup.inf_relIndex_left]
  let f : H ⧸ K.subgroupOf H → cosetsInside H K := Quotient.lift
    (fun h : H => ⟨(h : G) • (K : Set G), (mem_cosetsInside H K _).2 ⟨h, h.2, rfl⟩⟩) fun a b h =>
      Subtype.ext ((leftCoset_eq_iff K).2 (QuotientGroup.leftRel_apply (s := K.subgroupOf H) |>.1 h))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨a⟩ ⟨b⟩ h
    exact QuotientGroup.eq.2 ((leftCoset_eq_iff K).1 (congrArg Subtype.val h))
  · rintro ⟨C, hC⟩
    obtain ⟨h, hh, rfl⟩ := (mem_cosetsInside H K _).1 hC
    exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩

/-- `HK` is the union of the cosets of `K` that lie in it. -/
theorem sUnion_cosetsInside (H K : Subgroup G) : ⋃₀ cosetsInside H K = products H K := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun C hC => hC.2) ?_
  rintro _ ⟨h, hh, k, hk, rfl⟩
  exact ⟨_, (mem_cosetsInside H K _).2 ⟨h, hh, rfl⟩, k, hk, rfl⟩

/-- `HK` has `[H : H ∩ K] · |K|` elements. -/
theorem ncard_products (H K : Subgroup G) :
    (products H K).ncard = (H ⊓ K).relIndex H * Nat.card K := by
  have e : products H K = QuotientGroup.mk ⁻¹' ((QuotientGroup.mk : G → G ⧸ K) '' H) := by
    ext g
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨h, hh, (QuotientGroup.mk_mul_of_mem h hk).symm⟩
    · rintro ⟨h, hh, e⟩
      exact ⟨h, hh, h⁻¹ * g, QuotientGroup.eq.1 e, by simp⟩
  have c : Nat.card ((QuotientGroup.mk : G → G ⧸ K) '' H) = (H ⊓ K).relIndex H := by
    rw [Subgroup.inf_relIndex_left]
    let f : H ⧸ K.subgroupOf H → (QuotientGroup.mk : G → G ⧸ K) '' H := Quotient.lift
      (fun h : H => ⟨QuotientGroup.mk (h : G), h, h.2, rfl⟩) fun a b h =>
        Subtype.ext (QuotientGroup.eq.2 (QuotientGroup.leftRel_apply (s := K.subgroupOf H) |>.1 h))
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · rintro ⟨a⟩ ⟨b⟩ h
      exact QuotientGroup.eq.2 (QuotientGroup.eq (s := K).1 (congrArg Subtype.val h))
    · rintro ⟨_, h, hh, rfl⟩
      exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, e, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K _),
    Nat.card_prod, c, mul_comm]

end AnyTwo

/-- The permutations of `1, 2, 3`, here called `0, 1, 2`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup of `S₃` generated by `(1 2)`. -/
abbrev A : Subgroup S3 := Subgroup.zpowers c[0, 1]

/-- The subgroup of `S₃` generated by `(1 3)`. -/
abbrev B : Subgroup S3 := Subgroup.zpowers c[0, 2]

theorem card_A : Nat.card A = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

theorem card_B : Nat.card B = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

/-- The two subgroups share only `e`. -/
theorem inf_AB : A ⊓ B = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have power : ∀ a : S3, a * a = 1 → ∀ m : ℤ, a ^ m = 1 ∨ a ^ m = a := fun a h m => by
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · left; rw [zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hx
  have h1 : x = 1 ∨ x = c[0, 1] := hm ▸ power c[0, 1] (by decide) m
  have h2 : x = 1 ∨ x = c[0, 2] := hn ▸ power c[0, 2] (by decide) n
  have key : ∀ y : S3, y = 1 ∨ y = c[0, 1] → y = 1 ∨ y = c[0, 2] → y = 1 := by decide
  exact key x h1 h2

/-- Drill `dev.grp.homs.isomorphism-theorems.second-and-third/what-always-holds`. For any two subgroups `H` and
`K` of a finite group: options 1, 2 and 4 hold. `HK` is the union of the left cosets of `K` that lie in it,
and there are `[H : H ∩ K]` of them; `|HK| = |H| · [K : H ∩ K]`; and `[H : H ∩ K] ≤ [G : K]`. Options 0 and 3 do
not always hold. Then the reasons: the left cosets of `K` in `HK` are the `hK`; `hK = h'K` says that `h` and `h'`
lie in the same left coset of `H ∩ K`; each has `|K|` elements. In `S₃`, for the subgroups of order two that
`(1 2)` and `(1 3)` generate, `HK` has four elements and is no subgroup, `[H : H ∩ K] = 2` and
`[G : K] = 3`. -/
theorem what_always_holds :
    (¬ (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), ∃ S : Subgroup G, (S : Set G) = products H K) ∧
      (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
        ⋃₀ cosetsInside H K = products H K ∧ (cosetsInside H K).ncard = (H ⊓ K).relIndex H) ∧
      (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
        (products H K).ncard = Nat.card H * (H ⊓ K).relIndex K) ∧
      ¬ (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), (H ⊓ K).relIndex H ∣ K.index) ∧
      (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G), (H ⊓ K).relIndex H ≤ K.index)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∀ C : Set G, C ∈ cosetsInside H K ↔ ∃ h ∈ H, C = h • (K : Set G)) ∧
      (∀ h ∈ H, ∀ h' ∈ H, h • (K : Set G) = h' • (K : Set G) ↔
        h • ((H ⊓ K : Subgroup G) : Set G) = h' • ((H ⊓ K : Subgroup G) : Set G)) ∧
      ∀ C ∈ cosetsInside H K, C.ncard = Nat.card K) ∧
    (Nat.card A = 2 ∧ Nat.card B = 2 ∧ (products A B).ncard = 4 ∧
      (¬ ∃ S : Subgroup S3, (S : Set S3) = products A B) ∧ (A ⊓ B).relIndex A = 2 ∧ B.index = 3 ∧
      ¬ 2 ∣ 3) := by
  have iA : (A ⊓ B).relIndex A = 2 := by rw [inf_AB, Subgroup.relIndex_bot_left, card_A]
  have iB : B.index = 3 := by
    have := B.index_mul_card
    rw [card_B, Nat.card_eq_fintype_card, show Fintype.card S3 = 6 by decide] at this
    omega
  have four : (products A B).ncard = 4 := by rw [ncard_products, iA, card_B]
  have no : ¬ ∃ S : Subgroup S3, (S : Set S3) = products A B := by
    rintro ⟨S, hS⟩
    have h1 := S.card_subgroup_dvd_card
    rw [show Nat.card S = 4 by rw [← four, ← hS]; rfl, Nat.card_eq_fintype_card,
      show Fintype.card S3 = 6 by decide] at h1
    omega
  refine ⟨⟨fun h => no (h S3 A B), fun G _ _ H K => ⟨sUnion_cosetsInside H K, ncard_cosetsInside H K⟩,
    fun G _ _ H K => ?_, fun h => ?_, fun G _ _ H K => ?_⟩, fun G _ H K => ⟨mem_cosetsInside H K,
      fun h hh h' hh' => same_coset H K hh hh', ?_⟩, card_A, card_B, four, no, iA, iB, by decide⟩
  · have h1 := (H ⊓ K).relIndex_mul_card H
    have h2 := (H ⊓ K).relIndex_mul_card K
    rw [inf_eq_left.2 inf_le_left] at h1
    rw [inf_eq_left.2 inf_le_right] at h2
    rw [ncard_products, ← h1, ← h2]
    ring
  · have := h S3 A B
    rw [iA, iB] at this
    omega
  · rw [Subgroup.inf_relIndex_left, ← K.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (Subgroup.index_ne_zero_of_finite ∘ (K.relIndex_top_right ▸ ·))
  · intro C hC
    obtain ⟨h, _, rfl⟩ := (mem_cosetsInside H K C).1 hC
    exact Set.ncard_image_of_injective _ (mul_right_injective h)

/-! ### Divide again -/

open AddSubgroup (zmultiples)

/-- The coset of `x` in `ℤ/aℤ`. -/
abbrev cls (a x : ℤ) : ℤ ⧸ zmultiples a := QuotientAddGroup.mk x

/-- `ℤ/aℤ` modulo the subgroup that the coset of `b` generates. -/
abbrev Twice (a b : ℤ) := (ℤ ⧸ zmultiples a) ⧸ zmultiples (cls a b)

/-- From `ℤ` to `ℤ/aℤ` and on to the second quotient. -/
def toTwice (a b : ℤ) : ℤ →+ Twice a b :=
  (QuotientAddGroup.mk' (zmultiples (cls a b))).comp (QuotientAddGroup.mk' (zmultiples a))

theorem toTwice_surjective (a b : ℤ) : Function.Surjective (toTwice a b) :=
  (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)

/-- The numbers that become zero are the multiples of the greatest common divisor. -/
theorem toTwice_ker (a b : ℤ) : (toTwice a b).ker = zmultiples (a.gcd b : ℤ) := by
  have e : zmultiples (cls a b) = (zmultiples b).map (QuotientAddGroup.mk' (zmultiples a)) :=
    ((QuotientAddGroup.mk' (zmultiples a)).map_zmultiples b).symm
  rw [← Int.zmultiples_sup, sup_comm, toTwice, ← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk', e,
    AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk']

/-- The second quotient is a copy of `ℤ/dℤ`, for the greatest common divisor `d`. -/
theorem twice (a b : ℤ) (d : ℕ) (hd : a.gcd b = d) :
    Nat.card (Twice a b) = d ∧ Nonempty (Twice a b ≃+ ℤ ⧸ zmultiples (d : ℤ)) ∧
      ∀ x : ℤ, toTwice a b x = 0 ↔ (d : ℤ) ∣ x := by
  subst hd
  have e : Twice a b ≃+ ℤ ⧸ zmultiples (a.gcd b : ℤ) :=
    ((QuotientAddGroup.quotientAddEquivOfEq (toTwice_ker a b).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (toTwice_surjective a b))).symm
  refine ⟨?_, ⟨e⟩, fun x => ?_⟩
  · rw [Nat.card_congr e.toEquiv, ← AddSubgroup.index_eq_card, Int.index_zmultiples, Int.natAbs_natCast]
  · rw [← AddMonoidHom.mem_ker, toTwice_ker, Int.mem_zmultiples_iff]

/-- The permutations of four things, here called `0, 1, 2, 3`. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- `V` consists of `e`, `(1 2)(3 4)`, `(1 3)(2 4)` and `(1 4)(2 3)`. -/
def V : Subgroup S4 where
  carrier := {x | x = 1 ∨ x = c[0, 1] * c[2, 3] ∨ x = c[0, 2] * c[1, 3] ∨ x = c[0, 3] * c[1, 2]}
  one_mem' := .inl rfl
  mul_mem' {a b} := by revert a b; simp only [Set.mem_ofPred_eq]; decide +kernel
  inv_mem' {a} := by revert a; simp only [Set.mem_ofPred_eq]; decide +kernel

instance V_normal : V.Normal := ⟨by
  have h : ∀ n : S4,
      (n = 1 ∨ n = c[0, 1] * c[2, 3] ∨ n = c[0, 2] * c[1, 3] ∨ n = c[0, 3] * c[1, 2]) → ∀ g : S4,
      g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = c[0, 1] * c[2, 3] ∨ g * n * g⁻¹ = c[0, 2] * c[1, 3] ∨
        g * n * g⁻¹ = c[0, 3] * c[1, 2] := by decide +kernel
  exact h⟩

/-- `V` lies in `A₄`. -/
theorem V_le : V ≤ alternatingGroup (Fin 4) := by
  rintro x (rfl | rfl | rfl | rfl) <;> rw [Equiv.Perm.mem_alternatingGroup] <;> decide

/-- Drill `dev.grp.homs.isomorphism-theorems.second-and-third/divide-twice`. The four quotients have `12`, `4`,
`3` and `2` elements. In the first line `12ℤ/60ℤ` is the image of `12ℤ` in `ℤ/60ℤ`, and in the last `A₄/V` is
the image of the group `A₄` of even permutations in `S₄/V`. Then the explanation: the quotients are copies of `ℤ/12ℤ`,
`ℤ/4ℤ`, `ℤ/3ℤ` and `S₄/A₄`, and this has two elements. In the second line exactly the multiples of `4` become
zero, in the third exactly the multiples of `3`, and these are the greatest common divisors. -/
theorem divide_twice :
    (Nat.card ((ℤ ⧸ zmultiples (60 : ℤ)) ⧸
        (zmultiples (12 : ℤ)).map (QuotientAddGroup.mk' (zmultiples (60 : ℤ)))) = 12 ∧
      Nat.card ((ℤ ⧸ zmultiples (60 : ℤ)) ⧸ zmultiples (cls 60 8)) = 4 ∧
      Nat.card ((ℤ ⧸ zmultiples (45 : ℤ)) ⧸ zmultiples (cls 45 6)) = 3 ∧
      Nat.card ((S4 ⧸ V) ⧸ (alternatingGroup (Fin 4)).map (QuotientGroup.mk' V)) = 2) ∧
    (Nonempty ((ℤ ⧸ zmultiples (60 : ℤ)) ⧸
        (zmultiples (12 : ℤ)).map (QuotientAddGroup.mk' (zmultiples (60 : ℤ))) ≃+
          ℤ ⧸ zmultiples (12 : ℤ)) ∧
      Nonempty (Twice 60 8 ≃+ ℤ ⧸ zmultiples (4 : ℤ)) ∧
      Nonempty (Twice 45 6 ≃+ ℤ ⧸ zmultiples (3 : ℤ)) ∧
      Nonempty ((S4 ⧸ V) ⧸ (alternatingGroup (Fin 4)).map (QuotientGroup.mk' V) ≃*
        S4 ⧸ alternatingGroup (Fin 4))) ∧
    ((∀ x : ℤ, toTwice 60 8 x = 0 ↔ 4 ∣ x) ∧ (∀ x : ℤ, toTwice 45 6 x = 0 ↔ 3 ∣ x) ∧
      Nat.gcd 60 8 = 4 ∧ Nat.gcd 45 6 = 3) ∧
    ((V : Set S4) = {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧
      V ≤ alternatingGroup (Fin 4) ∧
      (∀ x : S4, x ∈ alternatingGroup (Fin 4) ↔ Equiv.Perm.sign x = 1) ∧
      Nat.card (S4 ⧸ alternatingGroup (Fin 4)) = 2) := by
  obtain ⟨h1, h2, h3⟩ := twice 60 8 4 (by decide)
  obtain ⟨k1, k2, k3⟩ := twice 45 6 3 (by decide)
  have e := QuotientAddGroup.quotientQuotientEquivQuotient (zmultiples (60 : ℤ)) (zmultiples (12 : ℤ))
    (AddSubgroup.zmultiples_le_of_mem (Int.mem_zmultiples_iff.2 (by norm_num)))
  have s := QuotientGroup.quotientQuotientEquivQuotient V (alternatingGroup (Fin 4)) V_le
  have two : Nat.card (S4 ⧸ alternatingGroup (Fin 4)) = 2 := by
    rw [← Subgroup.index_eq_card]; exact alternatingGroup.index_eq_two
  refine ⟨⟨?_, h1, k1, (Nat.card_congr s.toEquiv).trans two⟩, ⟨⟨e⟩, h2, k2, ⟨s⟩⟩,
    ⟨h3, k3, by decide, by decide⟩, rfl, V_le, fun x => Equiv.Perm.mem_alternatingGroup, two⟩
  rw [Nat.card_congr e.toEquiv, ← AddSubgroup.index_eq_card, Int.index_zmultiples]; rfl

end Arche.Drills.Items.SecondAndThird
