import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.PlacementQuotients

/-!
Certificates for six drills of `library/drills/placement.yaml`: the ones on subgroups with two
cosets, on quotients, and on maps between coset spaces.

The left coset `aH` is `a • (H : Set G)`, and the right coset `Ha` is `op a • (H : Set G)`. `G ⧸ H` is
the set of left cosets, and "exactly two left cosets" is `Nat.card (G ⧸ H) = 2`. `Nat.card` of an
infinite set is `0`, so an equation with a positive number also says that the set is finite.

The symmetries of an equilateral triangle and of a square are `DihedralGroup 3` and `DihedralGroup 4`,
with rotations `r i` and reflections `sr i`. `S₃` is `Equiv.Perm (Fin 3)`; the points 1, 2, 3 are
`0, 1, 2`, and the right factor of a product acts first.
-/

/-! ### Two cosets -/

theorem compl_left {G : Type*} [Group G] (H : Subgroup G) (h2 : Nat.card (G ⧸ H) = 2) (a : G)
    (ha : a ∉ H) : a • (H : Set G) = (H : Set G)ᶜ := by
  ext x
  have := Subgroup.mul_mem_iff_of_index_two (H := H) h2 (a := a⁻¹) (b := x)
  rw [mem_leftCoset_iff, Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe, this, inv_mem_iff]
  tauto

theorem compl_right {G : Type*} [Group G] (H : Subgroup G) (h2 : Nat.card (G ⧸ H) = 2) (a : G)
    (ha : a ∉ H) : op a • (H : Set G) = (H : Set G)ᶜ := by
  ext x
  have := Subgroup.mul_mem_iff_of_index_two (H := H) h2 (a := x) (b := a⁻¹)
  rw [mem_rightCoset_iff, Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe, this, inv_mem_iff]
  tauto

/-- Drill `placement/two-cosets-only`. Let `H` have exactly two left cosets, and let `a`, `b` lie
outside `H`. In every group `ab ∈ H`, `aH = Ha`, `a² ∈ H`, every `x` with `x³ = e` lies in `H`, and
`a⁻¹ ∉ H`, so the last option is never true. The steps of the explanation: `aH` and `Ha` are both the
complement of `H`, `a⁻¹H = bH`, `x³ = e` gives `x = (x²)²`, and every square lies in `H`.
The option `a² = e` fails for the even integers among all integers, with `a = b = 1`. That example is
written additively: `a²` is `1 + 1`, and `a⁻¹` is `-1`. -/
theorem two_cosets_only :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card (G ⧸ H) = 2 →
      ∀ a b : G, a ∉ H → b ∉ H →
        a * b ∈ H ∧ a • (H : Set G) = op a • (H : Set G) ∧ a ^ 2 ∈ H ∧
        (∀ x : G, x ^ 3 = 1 → x ∈ H) ∧ a⁻¹ ∉ H ∧
        a • (H : Set G) = (H : Set G)ᶜ ∧ op a • (H : Set G) = (H : Set G)ᶜ ∧
        a⁻¹ • (H : Set G) = b • (H : Set G) ∧
        (∀ x : G, x ^ 3 = 1 → x = (x ^ 2) ^ 2) ∧ (∀ x : G, x ^ 2 ∈ H)) ∧
    (Nat.card (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) = 2 ∧
      (∀ n : ℤ, n ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even n) ∧
      (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) ∧ (1 : ℤ) + 1 ≠ 0 ∧ addOrderOf (1 : ℤ) ≠ 2 ∧
      (-1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ)) := by
  refine ⟨fun G _ H h2 a b ha hb => ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · have sq : ∀ x : G, x ^ 2 ∈ H := Subgroup.sq_mem_of_index_two h2
    have cube : ∀ x : G, x ^ 3 = 1 → x = (x ^ 2) ^ 2 := fun x hx => by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hx, one_mul]
    have ha' : a⁻¹ ∉ H := fun h => ha (inv_mem_iff.1 h)
    refine ⟨(Subgroup.mul_mem_iff_of_index_two h2).2 (by tauto),
      (compl_left H h2 a ha).trans (compl_right H h2 a ha).symm, sq a,
      fun x hx => ?_, ha', compl_left H h2 a ha, compl_right H h2 a ha,
      (compl_left H h2 _ ha').trans (compl_left H h2 b hb).symm, cube, sq⟩
    rw [cube x hx]; exact sq _
  · have := Int.index_zmultiples 2
    simpa [AddSubgroup.index] using this
  · intro n; rw [Int.mem_zmultiples_iff, even_iff_two_dvd]
  · rw [Int.mem_zmultiples_iff]; decide
  · intro h
    have := addOrderOf_nsmul_eq_zero (1 : ℤ)
    rw [h] at this; revert this; decide
  · rw [Int.mem_zmultiples_iff]; decide

/-! ### Two cosets and another subgroup -/

theorem card_zmultiples_two (n m : ℕ) [NeZero n] (h : n = 2 * m) :
    Nat.card (AddSubgroup.zmultiples (2 : ZMod n)) = m ∧
      Nat.card (ZMod n ⧸ AddSubgroup.zmultiples (2 : ZMod n)) = 2 := by
  have hn := NeZero.pos n
  have h1 : Nat.card (AddSubgroup.zmultiples (2 : ZMod n)) = m := by
    have := ZMod.addOrderOf_coe 2 (NeZero.ne n)
    rw [Nat.card_zmultiples]
    rw [Nat.cast_ofNat] at this
    rw [this, h, Nat.gcd_eq_right (Dvd.intro m rfl)]
    omega
  refine ⟨h1, ?_⟩
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (AddSubgroup.zmultiples (2 : ZMod n))
  rw [h1, Nat.card_zmod] at h2
  exact Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (h2.symm.trans h)

/-- Drill `placement/half-or-all`. If `H` has exactly two left cosets and `K` has 10 elements, then
in every group, finite or not, `H ∩ K` has 10 elements when `K ⊆ H` and 5 when not, so never 1 or 2.
For `k ∈ K` outside `H`, multiplication by `k` exchanges the elements of `K` inside `H` with those
outside. The value 10 occurs in the cyclic group with 20 elements, for `H = K` the multiples of 2; the
value 5 occurs in the cyclic group with 10 elements, for `K` the whole group and `H` the multiples
of 2. In each of these two cyclic groups the other value does *not* occur; that is the last clause
of each example. The examples are written additively. -/
theorem half_or_all :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card (G ⧸ H) = 2 → Nat.card K = 10 →
      (Nat.card (H ⊓ K : Subgroup G) = 5 ∨ Nat.card (H ⊓ K : Subgroup G) = 10) ∧
      (K ≤ H → Nat.card (H ⊓ K : Subgroup G) = 10) ∧
      (¬ K ≤ H → Nat.card (H ⊓ K : Subgroup G) = 5) ∧
      (∀ k ∈ K, k ∉ H →
        k • ((K : Set G) ∩ H) = (K : Set G) \ H ∧ k • ((K : Set G) \ H) = (K : Set G) ∩ H)) ∧
    (IsAddCyclic (ZMod 20) ∧ Nat.card (ZMod 20) = 20 ∧
      (∃ H K : AddSubgroup (ZMod 20), Nat.card (ZMod 20 ⧸ H) = 2 ∧ Nat.card K = 10 ∧
        Nat.card (H ⊓ K : AddSubgroup (ZMod 20)) = 10) ∧
      (∀ H K : AddSubgroup (ZMod 20), Nat.card (ZMod 20 ⧸ H) = 2 → Nat.card K = 10 →
        Nat.card (H ⊓ K : AddSubgroup (ZMod 20)) ≠ 5)) ∧
    (IsAddCyclic (ZMod 10) ∧ Nat.card (ZMod 10) = 10 ∧
      (∃ H K : AddSubgroup (ZMod 10), Nat.card (ZMod 10 ⧸ H) = 2 ∧ Nat.card K = 10 ∧
        Nat.card (H ⊓ K : AddSubgroup (ZMod 10)) = 5) ∧
      (∀ H K : AddSubgroup (ZMod 10), Nat.card (ZMod 10 ⧸ H) = 2 → Nat.card K = 10 →
        Nat.card (H ⊓ K : AddSubgroup (ZMod 10)) ≠ 10)) := by
  refine ⟨fun G _ H K h2 hK => ?_, ⟨inferInstance, Nat.card_zmod 20, ?_, ?_⟩,
    ⟨inferInstance, Nat.card_zmod 10, ?_, ?_⟩⟩
  · have all : K ≤ H → Nat.card (H ⊓ K : Subgroup G) = 10 := fun h => by
      rw [inf_eq_right.2 h, hK]
    have half : ¬ K ≤ H → Nat.card (H ⊓ K : Subgroup G) = 5 := fun h => by
      have : H.Normal := Subgroup.normal_of_index_eq_two h2
      have hd : H.relIndex K ∣ 2 := h2 ▸ Subgroup.relIndex_dvd_index_of_normal H K
      have h1 : H.relIndex K ≠ 1 := fun e => h (Subgroup.relIndex_eq_one.1 e)
      have e2 : H.relIndex K = 2 := ((Nat.dvd_prime Nat.prime_two).1 hd).resolve_left h1
      have := Subgroup.relIndex_mul_relIndex ⊥ (H ⊓ K) K bot_le inf_le_right
      rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.inf_relIndex_right,
        e2, hK] at this
      omega
    refine ⟨?_, all, half, fun k hk hkH => ?_⟩
    · by_cases h : K ≤ H
      · exact Or.inr (all h)
      · exact Or.inl (half h)
    · have key : ∀ x, k⁻¹ * x ∈ H ↔ x ∉ H := fun x => by
        rw [Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff]; tauto
      have key' : ∀ x, k⁻¹ * x ∈ K ↔ x ∈ K := fun x => K.mul_mem_cancel_left (K.inv_mem hk)
      constructor <;> ext x <;>
        simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_inter_iff,
          Set.mem_sdiff, SetLike.mem_coe, key, key', not_not]
  · obtain ⟨a, b⟩ := card_zmultiples_two 20 10 rfl
    exact ⟨_, _, b, a, by rw [inf_idem, a]⟩
  · intro H K h2 hK
    have hH : Nat.card H = 10 := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      rw [h2, Nat.card_zmod] at this; omega
    have e : H = K := by
      apply SetLike.coe_injective
      have sub : ∀ L : AddSubgroup (ZMod 20), Nat.card L = 10 →
          (L : Set (ZMod 20)) = {x | 10 • x = 0} := fun L hL => by
        have s : (L : Set (ZMod 20)) ⊆ {x | 10 • x = 0} := fun x hx => by
          have := card_nsmul_eq_zero' (x := (⟨x, hx⟩ : L))
          rw [hL] at this
          simpa using congrArg Subtype.val this
        refine Set.eq_of_subset_of_ncard_le s ?_ (Set.toFinite _)
        have hL' : (L : Set (ZMod 20)).ncard = 10 := hL
        rw [hL', Set.ncard_eq_toFinset_card']
        decide
      rw [sub H hH, sub K hK]
    rw [e, inf_idem, hK]; decide
  · obtain ⟨a, b⟩ := card_zmultiples_two 10 5 rfl
    refine ⟨_, ⊤, b, ?_, by rw [inf_top_eq, a]⟩
    rw [AddSubgroup.card_top, Nat.card_zmod]
  · intro H K h2 hK h
    have hH : Nat.card H = 5 := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      rw [h2, Nat.card_zmod] at this; omega
    have := AddSubgroup.card_le_of_le (inf_le_left : H ⊓ K ≤ H)
    omega

/-! ### From the quotient to the group -/

/-- The rotations of an equilateral triangle. -/
def Rot : Subgroup (DihedralGroup 3) := Subgroup.zpowers (.r 1)

theorem card_rot : Nat.card Rot = 3 := by
  rw [Rot, Nat.card_zpowers, DihedralGroup.orderOf_r_one]

theorem card_quot_rot : Nat.card (DihedralGroup 3 ⧸ Rot) = 2 := by
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup Rot
  rw [card_rot, DihedralGroup.nat_card] at this
  omega

instance : Rot.Normal := Subgroup.normal_of_index_eq_two card_quot_rot

theorem generate {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (S T : Set G)
    (hS : Subgroup.closure S = N)
    (hT : Subgroup.closure ((QuotientGroup.mk : G → G ⧸ N) '' T) = ⊤) :
    Subgroup.closure (S ∪ T) = ⊤ := by
  have hN : N ≤ Subgroup.closure (S ∪ T) := hS ▸ Subgroup.closure_mono Set.subset_union_left
  have hm : (Subgroup.closure (S ∪ T)).map (QuotientGroup.mk' N) = ⊤ := by
    rw [eq_top_iff, ← hT, MonoidHom.map_closure]
    exact Subgroup.closure_mono (Set.image_mono Set.subset_union_right)
  rw [eq_top_iff]
  intro x _
  have hx : QuotientGroup.mk' N x ∈ (Subgroup.closure (S ∪ T)).map (QuotientGroup.mk' N) :=
    hm ▸ Subgroup.mem_top _
  obtain ⟨y, hy, e⟩ := hx
  have : y⁻¹ * x ∈ N := QuotientGroup.eq.1 e
  simpa using Subgroup.mul_mem _ hy (hN this)

theorem card_product {G : Type*} [Group G] (N : Subgroup G) :
    Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, mul_comm]

/-- Drill `placement/what-passes-up`. In every group `G` with a normal subgroup `N`: if `N` and `G/N`
are finite, or have a power of 2 as number of elements (`2⁰ = 1` included), or are finitely generated,
so is `G`. `|G| = |N| · |G/N|`, read in `Nat.card`, and generators of `N` together with elements whose
cosets generate `G/N` generate `G`. For the symmetries of an equilateral triangle and `N` the three
rotations, `N` and `G/N`, with two elements, are abelian and cyclic, and `G` is neither.
"Generated by finitely many elements" is written out as a finite set that lies in no smaller
subgroup. -/
theorem what_passes_up :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      (Finite N → Finite (G ⧸ N) → Finite G) ∧
      ((∃ i : ℕ, Nat.card N = 2 ^ i) → (∃ j : ℕ, Nat.card (G ⧸ N) = 2 ^ j) →
        ∃ k : ℕ, Nat.card G = 2 ^ k) ∧
      ((∃ S : Set G, S.Finite ∧ Subgroup.closure S = N) →
        (∃ S : Set (G ⧸ N), S.Finite ∧ Subgroup.closure S = ⊤) →
        ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤) ∧
      Nat.card G = Nat.card N * Nat.card (G ⧸ N) ∧
      (∀ S T : Set G, Subgroup.closure S = N →
        Subgroup.closure ((QuotientGroup.mk : G → G ⧸ N) '' T) = ⊤ →
        Subgroup.closure (S ∪ T) = ⊤)) ∧
    ((∀ x, x ∈ Rot ↔ ∃ i, x = .r i) ∧ Nat.card Rot = 3 ∧ Nat.card (DihedralGroup 3 ⧸ Rot) = 2 ∧
      (∀ x y : Rot, x * y = y * x) ∧ (∀ x y : DihedralGroup 3 ⧸ Rot, x * y = y * x) ∧
      IsCyclic Rot ∧ IsCyclic (DihedralGroup 3 ⧸ Rot) ∧
      (¬ ∀ x y : DihedralGroup 3, x * y = y * x) ∧ ¬ IsCyclic (DihedralGroup 3)) := by
  have c1 : IsCyclic Rot := by unfold Rot; infer_instance
  have c2 : IsCyclic (DihedralGroup 3 ⧸ Rot) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card card_quot_rot
  have nc : ¬ ∀ x y : DihedralGroup 3, x * y = y * x := by decide
  refine ⟨fun G _ N _ => ⟨fun h1 h2 => ?_, ?_, ?_, card_product N, generate N⟩,
    ?_, card_rot, card_quot_rot, ?_, ?_, c1, c2, nc, ?_⟩
  · apply Nat.finite_of_card_ne_zero
    rw [card_product N]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [card_product N, hi, hj, pow_add]⟩
  · rintro ⟨S, fS, hS⟩ ⟨T, fT, hT⟩
    refine ⟨S ∪ Quotient.out '' T, fS.union (fT.image _), generate N S _ hS ?_⟩
    rw [Set.image_image]
    simpa using hT
  · intro x
    rw [Rot, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, DihedralGroup.r_one_zpow k⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by simp⟩
  · exact fun x y => (IsCyclic.commGroup (α := Rot)).mul_comm x y
  · exact fun x y => (IsCyclic.commGroup (α := DihedralGroup 3 ⧸ Rot)).mul_comm x y
  · exact fun h => nc fun x y => (IsCyclic.commGroup (α := DihedralGroup 3)).mul_comm x y

/-! ### The quotient by the centre -/

theorem cyclic_over_centre {G : Type*} [Group G] (g : G)
    (hg : ∀ x : G ⧸ Subgroup.center G, x ∈ Subgroup.zpowers (g : G ⧸ Subgroup.center G)) :
    (∀ x : G, ∃ k : ℤ, ∃ z ∈ Subgroup.center G, x = g ^ k * z) ∧ (∀ x y : G, x * y = y * x) := by
  have rep : ∀ x : G, ∃ k : ℤ, ∃ z ∈ Subgroup.center G, x = g ^ k * z := fun x => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    rw [← QuotientGroup.mk_zpow] at hk
    exact ⟨k, (g ^ k)⁻¹ * x, QuotientGroup.eq.1 hk, by group⟩
  refine ⟨rep, fun x y => ?_⟩
  obtain ⟨k, z, hz, rfl⟩ := rep x
  obtain ⟨l, w, hw, rfl⟩ := rep y
  rw [Subgroup.mem_center_iff] at hz hw
  calc g ^ k * z * (g ^ l * w) = g ^ k * (g ^ l * z) * w := by rw [hz (g ^ l)]; group
    _ = g ^ l * (g ^ k * (z * w)) := by group
    _ = g ^ l * (g ^ k * (w * z)) := by rw [hw z]
    _ = g ^ l * (g ^ k * w) * z := by group
    _ = g ^ l * w * (g ^ k * z) := by rw [hw (g ^ k)]; group

theorem centre_of_comm {G : Type*} [Group G] (h : ∀ x y : G, x * y = y * x) :
    Nat.card (G ⧸ Subgroup.center G) = 1 := by
  have : Subgroup.center G = ⊤ :=
    eq_top_iff.2 fun x _ => Subgroup.mem_center_iff.2 fun y => h y x
  exact Subgroup.index_eq_one.2 this

/-- Drill `placement/quotient-by-the-centre`. In every group, finite or not, `|G/Z(G)|` is no prime
number, so not 3, 5 or 7. It is 1 for every abelian group, 4 for the symmetries of a square and 6 for
those of an equilateral triangle. The steps of the explanation: a group with a prime number of elements
is cyclic; if the coset of `g` generates `G/Z(G)`, every element is `gᵏz` with `z` in the centre, any
two elements commute, and `G/Z(G)` has one element. The centre is that of the question: the elements
that commute with every element. -/
theorem quotient_by_the_centre :
    (∀ (G : Type*) [Group G],
      Nat.card (G ⧸ Subgroup.center G) ≠ 3 ∧ Nat.card (G ⧸ Subgroup.center G) ≠ 5 ∧
      Nat.card (G ⧸ Subgroup.center G) ≠ 7 ∧ ¬ (Nat.card (G ⧸ Subgroup.center G)).Prime ∧
      (∀ z : G, z ∈ Subgroup.center G ↔ ∀ x : G, x * z = z * x) ∧
      ((Nat.card G).Prime → IsCyclic G) ∧
      (∀ g : G,
        (∀ x : G ⧸ Subgroup.center G, x ∈ Subgroup.zpowers (g : G ⧸ Subgroup.center G)) →
        (∀ x : G, ∃ k : ℤ, ∃ z ∈ Subgroup.center G, x = g ^ k * z) ∧
        (∀ x y : G, x * y = y * x) ∧ Nat.card (G ⧸ Subgroup.center G) = 1) ∧
      ((∀ x y : G, x * y = y * x) → Nat.card (G ⧸ Subgroup.center G) = 1)) ∧
    Nat.card (Multiplicative ℤ ⧸ Subgroup.center (Multiplicative ℤ)) = 1 ∧
    Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 4 ∧
    Nat.card (DihedralGroup 3 ⧸ Subgroup.center (DihedralGroup 3)) = 6 := by
  refine ⟨fun G _ => ?_, centre_of_comm fun x y => mul_comm x y, ?_, ?_⟩
  · have np : ¬ (Nat.card (G ⧸ Subgroup.center G)).Prime := fun hp => by
      have : Fact (Nat.card (G ⧸ Subgroup.center G)).Prime := ⟨hp⟩
      obtain ⟨q, hq⟩ := (isCyclic_of_prime_card (α := G ⧸ Subgroup.center G) rfl).exists_generator
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hp.one_lt.ne' (centre_of_comm (cyclic_over_centre g hq).2)
    refine ⟨fun h => np (h ▸ by norm_num), fun h => np (h ▸ by norm_num),
      fun h => np (h ▸ by norm_num), np, fun z => Subgroup.mem_center_iff, fun hp => ?_,
      fun g hg => ?_, centre_of_comm⟩
    · have : Fact (Nat.card G).Prime := ⟨hp⟩
      exact isCyclic_of_prime_card rfl
    · obtain ⟨h1, h2⟩ := cyclic_over_centre g hg
      exact ⟨h1, h2, centre_of_comm h2⟩
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (DihedralGroup 4))
    have c : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [c, DihedralGroup.nat_card] at h
    omega
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (DihedralGroup 3))
    have c : Nat.card (Subgroup.center (DihedralGroup 3)) = 1 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [c, DihedralGroup.nat_card] at h
    omega

/-! ### Maps between coset spaces -/

/-- The maps `f : G/U → G/V` with `f(gx) = g f(x)` for all `g` in `G` and all cosets `x`. -/
abbrev Maps {G : Type*} [Group G] (U V : Subgroup G) :=
  {f : G ⧸ U → G ⧸ V // ∀ (g : G) (x : G ⧸ U), f (g • x) = g • f x}

/-- The cosets of `V` that every element of `U` leaves alone. -/
abbrev Fixed {G : Type*} [Group G] (U V : Subgroup G) :=
  {y : G ⧸ V // ∀ u ∈ U, u • y = y}

/-- The image of the coset `U` under a map, which `U` leaves alone. -/
def Maps.start {G : Type*} [Group G] {U V : Subgroup G} (f : Maps U V) : Fixed U V :=
  ⟨f.1 ((1 : G) : G ⧸ U), fun u hu => by
    have e : u • ((1 : G) : G ⧸ U) = (1 : G) := by
      rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq]
      simpa using hu
    rw [← f.2, e]⟩

/-- A map out of `G/U` is decided by the image of the coset `U`, and this may be any coset that `U`
leaves alone. -/
theorem start_bijective {G : Type*} [Group G] (U V : Subgroup G) :
    Function.Bijective (Maps.start : Maps U V → Fixed U V) := by
  constructor
  · rintro ⟨f, hf⟩ ⟨k, hk⟩ h
    have h1 : f ((1 : G) : G ⧸ U) = k ((1 : G) : G ⧸ U) := congrArg Subtype.val h
    apply Subtype.ext
    funext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have e : ((g : G) : G ⧸ U) = g • ((1 : G) : G ⧸ U) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    change f (g : G ⧸ U) = k (g : G ⧸ U)
    rw [e, hf, hk, h1]
  · rintro ⟨y, hy⟩
    refine ⟨⟨fun x => Quotient.liftOn' x (fun g => g • y) fun a b hab => ?_, fun g x => ?_⟩, ?_⟩
    · have := hy _ (QuotientGroup.leftRel_apply.1 hab)
      change a • y = b • y
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this.symm
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact mul_smul g a y
    · exact Subtype.ext (one_smul G y)

theorem card_maps {G : Type*} [Group G] (U V : Subgroup G) :
    Nat.card (Maps U V) = Nat.card (Fixed U V) :=
  Nat.card_congr (Equiv.ofBijective _ (start_bijective U V))

theorem fixed_iff {G : Type*} [Group G] (V : Subgroup G) (u g : G) :
    u • (g : G ⧸ V) = g ↔ g⁻¹ * u * g ∈ V := by
  rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, smul_eq_mul, mul_assoc]

/-- Drill `placement/maps-in-an-abelian-group`. For every abelian group `G` with 12 elements and
subgroups `H ≤ K` with 2 and 4 elements there are 3 maps `G/H → G/K`, none `G/K → G/H`, and 6 maps
`G/H → G/H`. The counts are of the functions themselves. The steps of the explanation: in every group a
map out of `G/U` is decided by the image of the coset `U`, which may be any coset that `U` leaves
alone; here `H` leaves every coset of `K` and of `H` alone, there are `12/4` and `12/2` of them, `K`
leaves no coset of `H` alone, and `K` is not inside `H`. Such `G`, `H`, `K` exist: the last clause
gives them in the cyclic group with 12 elements. -/
theorem maps_in_an_abelian_group :
    (∀ (G : Type*) [CommGroup G] (H K : Subgroup G), Nat.card G = 12 → H ≤ K →
      Nat.card H = 2 → Nat.card K = 4 →
        Nat.card (Maps H K) = 3 ∧ Nat.card (Maps K H) = 0 ∧ Nat.card (Maps H H) = 6 ∧
        IsEmpty (Maps K H) ∧
        (∀ h ∈ H, ∀ y : G ⧸ K, h • y = y) ∧ (∀ h ∈ H, ∀ y : G ⧸ H, h • y = y) ∧
        Nat.card (G ⧸ K) = 12 / 4 ∧ Nat.card (G ⧸ H) = 12 / 2 ∧
        (∀ y : G ⧸ H, ∃ k ∈ K, k • y ≠ y) ∧ ¬ K ≤ H) ∧
    (∀ (G : Type*) [Group G] (U V : Subgroup G),
      (∀ f k : Maps U V, f.1 ((1 : G) : G ⧸ U) = k.1 ((1 : G) : G ⧸ U) → f = k) ∧
      (∀ y : G ⧸ V, (∃ f : Maps U V, f.1 ((1 : G) : G ⧸ U) = y) ↔ ∀ u ∈ U, u • y = y)) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 12)), Nat.card (Multiplicative (ZMod 12)) = 12 ∧
      H ≤ K ∧ Nat.card H = 2 ∧ Nat.card K = 4) := by
  refine ⟨fun G _ H K hG hHK hH hK => ?_, fun G _ U V => ⟨fun f k h => ?_, fun y => ⟨?_, fun hy => ?_⟩⟩,
    ?_⟩
  · have fix : ∀ U V : Subgroup G, U ≤ V → ∀ u ∈ U, ∀ y : G ⧸ V, u • y = y := by
      intro U V hUV u hu y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      rw [fixed_iff, mul_right_comm, inv_mul_cancel, one_mul]
      exact hUV hu
    have all : ∀ U V : Subgroup G, U ≤ V → Nat.card (Maps U V) = Nat.card (G ⧸ V) := by
      intro U V hUV
      rw [card_maps]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y u hu => fix U V hUV u hu y)
    have qK := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have qH := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hG, hK] at qK
    rw [hG, hH] at qH
    have nle : ¬ K ≤ H := fun h => by
      have e : H = K := le_antisymm hHK h
      rw [e, hK] at hH; omega
    have move : ∀ y : G ⧸ H, ∃ k ∈ K, k • y ≠ y := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨k, hk, hk'⟩ := not_le_iff_exists_mem_notMem.1 nle
      refine ⟨k, hk, fun h => hk' ?_⟩
      rwa [fixed_iff, mul_right_comm, inv_mul_cancel, one_mul] at h
    have emp : IsEmpty (Maps K H) := ⟨fun f => by
      obtain ⟨k, hk, h⟩ := move f.start.1
      exact h (f.start.2 k hk)⟩
    refine ⟨?_, Nat.card_of_isEmpty, ?_, emp, fix H K hHK, fix H H le_rfl, by omega, by omega,
      move, nle⟩
    · rw [all H K hHK]; omega
    · rw [all H H le_rfl]; omega
  · exact (start_bijective U V).1 (Subtype.ext h)
  · rintro ⟨f, rfl⟩
    exact f.start.2
  · obtain ⟨f, hf⟩ := (start_bijective U V).2 ⟨y, hy⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · refine ⟨Subgroup.zpowers (.ofAdd 6), Subgroup.zpowers (.ofAdd 3), ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
      exact ⟨2, by decide⟩
    · rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
      decide
    · rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
      decide

abbrev S3 := Equiv.Perm (Fin 3)
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2
abbrev s23 : S3 := Equiv.swap 1 2
abbrev c123 : S3 := c[0, 1, 2]
abbrev c132 : S3 := c[0, 2, 1]

/-- The subgroup `T = {e, (1 2)}` of `S₃`. -/
def T : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = s12}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro x (rfl | rfl) <;> decide

/-- The subgroup `A₃ = {e, (1 2 3), (1 3 2)}` of `S₃`. -/
def A3 : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = c123 ∨ x = c132}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  inv_mem' := by
    rintro x (rfl | rfl | rfl) <;> decide

instance (x : S3) : Decidable (x ∈ T) := inferInstanceAs (Decidable (x = 1 ∨ x = s12))
instance (x : S3) : Decidable (x ∈ A3) :=
  inferInstanceAs (Decidable (x = 1 ∨ x = c123 ∨ x = c132))

theorem card_quot_A3 : Nat.card (S3 ⧸ A3) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A3
  have c : Nat.card A3 = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have g : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [c, g] at h
  omega

/-- Drill `placement/maps-in-s3`. In `S₃` with `T = {e, (1 2)}` and `A₃ = {e, (1 2 3), (1 3 2)}` there
is one map `G/T → G/T`, there are two maps `G/A₃ → G/A₃`, and there is none `G/T → G/A₃`. The counts are
of the functions themselves. The steps of the explanation: `(1 2)` moves the cosets `(1 3)T` and
`(2 3)T`, which with `T` are all the cosets of `T`, and `T` leaves its own coset alone; `A₃` is normal
and leaves both of its cosets alone; and `(1 2)` exchanges the two cosets `A₃` and `(1 2)A₃`. That a
map is decided by the image of the coset `U`, which may be any coset that `U` leaves alone, is proved
for every group in `maps_in_an_abelian_group`. -/
theorem maps_in_s3 :
    (Nat.card (Maps T T) = 1 ∧ Nat.card (Maps A3 A3) = 2 ∧ Nat.card (Maps T A3) = 0 ∧
      IsEmpty (Maps T A3)) ∧
    ((∀ x, x ∈ T ↔ x = 1 ∨ x = s12) ∧ (∀ x, x ∈ A3 ↔ x = 1 ∨ x = c123 ∨ x = c132)) ∧
    ((∀ y : S3 ⧸ T, y = (1 : S3) ∨ y = s13 ∨ y = s23) ∧
      s12 • (s13 : S3 ⧸ T) ≠ s13 ∧ s12 • (s23 : S3 ⧸ T) ≠ s23 ∧
      (∀ t ∈ T, t • ((1 : S3) : S3 ⧸ T) = (1 : S3))) ∧
    (A3.Normal ∧ Nat.card (S3 ⧸ A3) = 2 ∧ ∀ a ∈ A3, ∀ y : S3 ⧸ A3, a • y = y) ∧
    ((∀ y : S3 ⧸ A3, y = (1 : S3) ∨ y = s12) ∧ ((1 : S3) : S3 ⧸ A3) ≠ s12 ∧
      s12 • ((1 : S3) : S3 ⧸ A3) = s12 ∧ s12 • (s12 : S3 ⧸ A3) = (1 : S3)) := by
  have fixT : ∀ t ∈ T, t • ((1 : S3) : S3 ⧸ T) = (1 : S3) := fun t ht => by
    rw [fixed_iff]; simpa using ht
  have fixA : ∀ a ∈ A3, ∀ y : S3 ⧸ A3, a • y = y := by
    intro a ha y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [fixed_iff]
    revert a g; decide
  have emp : IsEmpty (Maps T A3) := ⟨fun f => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective f.start.1
    have h := f.start.2 s12 (by decide)
    rw [← hg, fixed_iff] at h
    clear hg
    revert g; decide⟩
  refine ⟨⟨?_, ?_, Nat.card_of_isEmpty, emp⟩, ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    ⟨?_, ?_, ?_, fixT⟩, ⟨⟨by decide⟩, card_quot_A3, fixA⟩, ?_, ?_, ?_, ?_⟩
  · rw [card_maps, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩, ⟨⟨_, fixT⟩⟩⟩
    have key : ∀ x : S3 ⧸ T, (∀ u ∈ T, u • x = x) → x = (1 : S3) := by
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have h := hx s12 (by decide)
      rw [fixed_iff] at h
      rw [eq_comm, QuotientGroup.eq]
      clear hx
      revert g; decide
    exact (key x hx).trans (key y hy).symm
  · rw [card_maps, ← card_quot_A3]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y u hu => fixA u hu y)
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    simp only [QuotientGroup.eq]
    revert g; decide
  · rw [Ne, fixed_iff]; decide
  · rw [Ne, fixed_iff]; decide
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    simp only [QuotientGroup.eq]
    revert g; decide
  · rw [Ne, QuotientGroup.eq]; decide
  · rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]; decide
  · rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]; decide

end Arche.Drills.Items.PlacementQuotients
