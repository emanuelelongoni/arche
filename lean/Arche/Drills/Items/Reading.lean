import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.Reading

/-!
Certificates for the drills of `library/drills/dev.grp.cosets.lagrange.equal-cosets.yaml`, except
the ones with purpose `what-a-coset-shares`, which are in `ReadingShare.lean`.

The left coset `aH` is `a • (H : Set G)`, and the right coset `Ha` is `op a • (H : Set G)`.
`S₃` is `Equiv.Perm (Fin 3)`; the points 1, 2, 3 are `0, 1, 2`, and the right factor of a product
acts first.
-/

/-- `S₃`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- `(1 2)`, `(1 3)`, `(2 3)`, `(1 2 3)`, `(1 3 2)`. -/
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2
abbrev s23 : S3 := Equiv.swap 1 2
abbrev c123 : S3 := c[0, 1, 2]
abbrev c132 : S3 := c[0, 2, 1]

/-- The subgroup `{e, t}` for an element with `t * t = 1`. -/
def pair (t : S3) (ht : t * t = 1) : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = t}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl ht
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left ht)

theorem mem_pair (t : S3) (ht : t * t = 1) (x : S3) : x ∈ pair t ht ↔ x = 1 ∨ x = t := Iff.rfl

instance (t : S3) (ht : t * t = 1) (x : S3) : Decidable (x ∈ pair t ht) :=
  inferInstanceAs (Decidable (x = 1 ∨ x = t))

/-- `H = {e, (1 2)}` and `K = {e, (1 3)}`. -/
abbrev H : Subgroup S3 := pair s12 (by decide)
abbrev K : Subgroup S3 := pair s13 (by decide)

theorem mem_left {G : Type*} [Group G] (L : Subgroup G) (a x : G) :
    x ∈ a • (L : Set G) ↔ a⁻¹ * x ∈ L := mem_leftCoset_iff a

theorem mem_right {G : Type*} [Group G] (L : Subgroup G) (a x : G) :
    x ∈ op a • (L : Set G) ↔ x * a⁻¹ ∈ L := mem_rightCoset_iff a

theorem left_eq {G : Type*} [Group G] (L : Subgroup G) (a b : G) :
    a • (L : Set G) = b • (L : Set G) ↔ a⁻¹ * b ∈ L := leftCoset_eq_iff L

theorem right_eq {G : Type*} [Group G] (L : Subgroup G) (a b : G) :
    op a • (L : Set G) = op b • (L : Set G) ↔ b * a⁻¹ ∈ L := rightCoset_eq_iff L

/-- Every subgroup `{e, t}` of `S₃` with `t ≠ e` has index 3. -/
theorem pair_index (t : S3) (ht : t * t = 1) (h1 : t ≠ 1) : (pair t ht).index = 3 := by
  have hc : Nat.card (pair t ht) = 2 := by
    have : ((pair t ht : Subgroup S3) : Set S3) = {1, t} := by
      ext x; simp [mem_pair]
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, this, Set.ncard_pair h1.symm]
  have h6 : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have := (pair t ht).card_mul_index
  rw [hc, h6] at this
  omega

theorem left_eq_self {G : Type*} [Group G] (L : Subgroup G) (a : G) :
    a • (L : Set G) = L ↔ a ∈ L := by
  have := left_eq L 1 a
  rw [one_smul] at this
  rw [eq_comm, this]; simp

theorem one_mem_left {G : Type*} [Group G] (L : Subgroup G) (a : G) :
    (1 : G) ∈ a • (L : Set G) ↔ a • (L : Set G) = L := by
  rw [mem_left, left_eq_self]; simp

theorem left_isSubgroup {G : Type*} [Group G] (L : Subgroup G) (a : G) :
    (∃ M : Subgroup G, (M : Set G) = a • (L : Set G)) ↔ a • (L : Set G) = L := by
  constructor
  · rintro ⟨M, hM⟩
    rw [← one_mem_left, ← hM]; exact M.one_mem
  · intro h; exact ⟨L, h.symm⟩

theorem sq_left_eq {G : Type*} [Group G] (L : Subgroup G) (g : G) :
    g ^ 2 • (L : Set G) = g • (L : Set G) ↔ g ∈ L := by
  rw [eq_comm, left_eq]; simp [pow_two]

/-- With index 2 and `g ∉ L`, not being the coset `gL` means being `L`. -/
theorem two_cosets {G : Type*} [Group G] (L : Subgroup G) (h2 : L.index = 2) (g : G) (hg : g ∉ L)
    (a : G) : a • (L : Set G) = L ∨ a • (L : Set G) = g • (L : Set G) := by
  rw [left_eq_self, left_eq, Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff]
  tauto

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/coset-by-hand`. The members of `(1 2)K` are `(1 2)`
and `(1 3 2)`, and of the six options no other; the two products are the ones in the explanation. -/
theorem coset_by_hand :
    (∀ x : S3, x ∈ K ↔ x = 1 ∨ x = s13) ∧
    s12 • (K : Set S3) = {s12, c132} ∧
    (1 : S3) ∉ s12 • (K : Set S3) ∧ s12 ∈ s12 • (K : Set S3) ∧ s13 ∉ s12 • (K : Set S3) ∧
    s23 ∉ s12 • (K : Set S3) ∧ c123 ∉ s12 • (K : Set S3) ∧ c132 ∈ s12 • (K : Set S3) ∧
    s12 * 1 = s12 ∧ s12 * s13 = c132 ∧
    (s13 0 = 2 ∧ s12 2 = 2) ∧ (s13 2 = 0 ∧ s12 0 = 1) ∧ (s13 1 = 1 ∧ s12 1 = 0) := by
  simp only [mem_left]
  refine ⟨fun x => Iff.rfl, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  ext x
  simp only [mem_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/which-is-a-subgroup`. `H = {e, (1 2)}` has three left
cosets and exactly one of them is a subgroup. In every group, each element is in exactly one left
coset, and the only coset that contains `e`, and the only one that is a subgroup, is `H`. -/
theorem which_is_a_subgroup :
    (Set.range fun a : S3 => a • (H : Set S3)).ncard = 3 ∧
    {C : Set S3 | (∃ a : S3, C = a • (H : Set S3)) ∧ ∃ L : Subgroup S3, (L : Set S3) = C}.ncard = 1 ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G),
      (∀ x : G, ∃! C : Set G, (∃ a : G, C = a • (L : Set G)) ∧ x ∈ C) ∧
      (∀ a : G, (1 : G) ∈ a • (L : Set G) ↔ a • (L : Set G) = L) ∧
      (∀ a : G, (∃ M : Subgroup G, (M : Set G) = a • (L : Set G)) ↔ a • (L : Set G) = L)) := by
  refine ⟨?_, ?_, fun G _ L => ⟨?_, one_mem_left L, left_isSubgroup L⟩⟩
  · have h : (Set.range fun a : S3 => a • (H : Set S3)) =
        {(1 : S3) • (H : Set S3), s13 • (H : Set S3), s23 • (H : Set S3)} := by
      ext C
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        simp only [left_eq]
        revert a; decide
      · rintro (h | h | h) <;> exact ⟨_, h.symm⟩
    rw [h, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, left_eq] <;> decide
  · rw [Set.ncard_eq_one]
    refine ⟨(H : Set S3), ?_⟩
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact (left_isSubgroup H a).1 h
    · rintro rfl
      exact ⟨⟨1, (one_smul _ _).symm⟩, H, rfl⟩
  · intro x
    refine ⟨x • (L : Set G), ⟨⟨x, rfl⟩, by rw [mem_left]; simp⟩, ?_⟩
    rintro C ⟨⟨a, rfl⟩, hx⟩
    rw [left_eq]; exact (mem_left L a x).1 hx

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/carry-a-left-coset`. In every group `x ↦ b a⁻¹ x`
carries `aH` onto `bH`, one to one. Each of the other three maps fails in `S₃` with `H = {e, (1 2)}`,
`a = (1 3)`, `b = (1 2)`. -/
theorem carry_a_left_coset :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G),
      Set.BijOn (fun x => b * a⁻¹ * x) (a • (L : Set G)) (b • (L : Set G)) ∧
      (∀ h : G, b * a⁻¹ * (a * h) = b * h) ∧
      (∀ h : G, (a * h) * a⁻¹ * b = a * h * a⁻¹ * b ∧ a⁻¹ * b * (a * h) = a⁻¹ * b * a * h ∧
        b * (a * h) * a⁻¹ = b * a * h * a⁻¹)) ∧
    (fun x => x * s13⁻¹ * s12) '' (s13 • (H : Set S3)) ≠ s12 • (H : Set S3) ∧
    (fun x => s13⁻¹ * s12 * x) '' (s13 • (H : Set S3)) ≠ s12 • (H : Set S3) ∧
    (fun x => s12 * x * s13⁻¹) '' (s13 • (H : Set S3)) ≠ s12 • (H : Set S3) := by
  refine ⟨fun G _ L a b => ⟨⟨?_, (mul_right_injective _).injOn, ?_⟩, fun h => by group,
    fun h => ⟨rfl, by group, by group⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_left] at hx ⊢
    simpa [mul_assoc] using hx
  · intro y hy
    rw [mem_left] at hy
    refine ⟨a * b⁻¹ * y, ?_, by simp [mul_assoc]⟩
    rw [mem_left]; simpa [mul_assoc] using hy
  all_goals
    intro h
    have hall := h.subset
    rw [Set.image_subset_iff] at hall
    have h1 := hall ((mem_left H s13 s13).2 (by decide))
    have h2 := hall ((mem_left H s13 (s13 * s12)).2 (by decide))
    rw [Set.mem_preimage, mem_left] at h1 h2
    revert h1 h2; decide

/-- What the tests of the two "make a tile" drills ask of `S` in `ℤ/12`: some four translates of `S`
are pairwise disjoint and cover the group. -/
def Tiles (S : Finset (ZMod 12)) : Prop :=
  ∃ T : Finset (ZMod 12), T.card = 4 ∧
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (S.image (t + ·)) (S.image (u + ·))) ∧
    (∀ x, ∃ t ∈ T, x ∈ S.image (t + ·))

instance (S : Finset (ZMod 12)) : Decidable (Tiles S) := by unfold Tiles; infer_instance

/-- `S` is (the set of elements of) a subgroup of `ℤ/12`. -/
def IsSub (S : Finset (ZMod 12)) : Prop := ∃ L : AddSubgroup (ZMod 12), (L : Set (ZMod 12)) = S

theorem isSub_iff (S : Finset (ZMod 12)) :
    IsSub S ↔ (0 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) := by
  constructor
  · rintro ⟨L, hL⟩
    have h : ∀ x, x ∈ S ↔ x ∈ L := fun x => by
      rw [← Finset.mem_coe, ← hL]; rfl
    simp only [h]
    exact ⟨L.zero_mem, fun a ha b hb => L.sub_mem ha hb⟩
  · rintro ⟨h0, hs⟩
    have hn : ∀ {x}, x ∈ S → -x ∈ S := fun {x} hx => by simpa using hs 0 h0 x hx
    exact ⟨{ carrier := S, zero_mem' := h0, neg_mem' := hn,
             add_mem' := fun {a b} ha hb => by simpa using hs a ha (-b) (hn hb) }, rfl⟩

instance (S : Finset (ZMod 12)) : Decidable (IsSub S) := decidable_of_iff _ (isSub_iff S).symm

/-- The property asked for in `make-a-tile`; it is decidable. -/
def TileAnswer (S : Finset (ZMod 12)) : Prop := S.card = 3 ∧ 0 ∈ S ∧ ¬ IsSub S ∧ Tiles S

/-- The property asked for in `make-no-tile`; it is decidable. -/
def NoTileAnswer (S : Finset (ZMod 12)) : Prop := S.card = 3 ∧ 0 ∈ S ∧ ¬ Tiles S

instance (S : Finset (ZMod 12)) : Decidable (TileAnswer S) := by unfold TileAnswer; infer_instance
instance (S : Finset (ZMod 12)) : Decidable (NoTileAnswer S) := by
  unfold NoTileAnswer; infer_instance

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/make-a-tile`. `{0, 1, 2}` is a right answer, with the
translates by `0, 3, 6, 9`. In every group, a set that contains `e` and of which any two left
translates are equal or disjoint is a subgroup, and a subgroup has this property. -/
theorem make_a_tile :
    TileAnswer {0, 1, 2} ∧
    ((∀ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), ∀ u ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), t ≠ u →
        Disjoint (({0, 1, 2} : Finset (ZMod 12)).image (t + ·)) (({0, 1, 2} : Finset (ZMod 12)).image (u + ·))) ∧
      ∀ x, ∃ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), x ∈ ({0, 1, 2} : Finset (ZMod 12)).image (t + ·)) ∧
    (∀ (G : Type*) [Group G] (S : Set G), (1 : G) ∈ S →
      ((∀ a b : G, a • S = b • S ∨ Disjoint (a • S) (b • S)) ↔ ∃ L : Subgroup G, (L : Set G) = S)) := by
  have ex : (∀ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), ∀ u ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), t ≠ u →
        Disjoint (({0, 1, 2} : Finset (ZMod 12)).image (t + ·)) (({0, 1, 2} : Finset (ZMod 12)).image (u + ·))) ∧
      ∀ x, ∃ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), x ∈ ({0, 1, 2} : Finset (ZMod 12)).image (t + ·) := by
    decide
  refine ⟨⟨by decide, by decide, by rw [isSub_iff]; decide, {0, 3, 6, 9}, by decide, ex⟩, ex, ?_⟩
  intro G _ S h1
  constructor
  · intro h
    have key : ∀ s ∈ S, s • S = S := by
      intro s hs
      rcases h s 1 with e | d
      · simpa using e
      · rw [one_smul] at d
        exact absurd hs (Set.disjoint_left.1 d ⟨1, h1, by simp⟩)
    refine ⟨{ carrier := S, one_mem' := h1, mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
    · intro a b ha hb
      rw [← key a ha]; exact ⟨b, hb, rfl⟩
    · intro a ha
      have : (1 : G) ∈ a • S := by rw [key a ha]; exact h1
      rw [Set.mem_smul_set_iff_inv_smul_mem] at this
      simpa using this
  · rintro ⟨L, rfl⟩ a b
    by_cases hd : Disjoint (a • (L : Set G)) (b • (L : Set G))
    · exact Or.inr hd
    · left
      obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.1 hd
      rw [mem_left] at hx hy
      rw [left_eq]
      simpa [mul_assoc] using L.mul_mem hx (L.inv_mem hy)

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/make-no-tile`. `{0, 1, 3}` is a right answer: no four
translates of it are pairwise disjoint, so none cut `ℤ/12`. -/
theorem make_no_tile :
    NoTileAnswer {0, 1, 3} ∧
    ¬ ∃ T : Finset (ZMod 12), T.card = 4 ∧ ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      Disjoint (({0, 1, 3} : Finset (ZMod 12)).image (t + ·)) (({0, 1, 3} : Finset (ZMod 12)).image (u + ·)) := by
  have hd : ∀ t u : ZMod 12, Disjoint (({0, 1, 3} : Finset (ZMod 12)).image (t + ·))
      (({0, 1, 3} : Finset (ZMod 12)).image (u + ·)) → 4 ≤ (u - t).val ∧ (u - t).val ≤ 8 := by
    decide
  have three : ∀ x : ZMod 12, (4 ≤ x.val ∧ x.val ≤ 8) → ∀ y : ZMod 12, (4 ≤ y.val ∧ y.val ≤ 8) →
      (4 ≤ (y - x).val ∧ (y - x).val ≤ 8) → ∀ z : ZMod 12, (4 ≤ z.val ∧ z.val ≤ 8) →
      (4 ≤ (z - x).val ∧ (z - x).val ≤ 8) → ¬ (4 ≤ (z - y).val ∧ (z - y).val ≤ 8) := by
    decide
  have main : ¬ ∃ T : Finset (ZMod 12), T.card = 4 ∧ ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      Disjoint (({0, 1, 3} : Finset (ZMod 12)).image (t + ·)) (({0, 1, 3} : Finset (ZMod 12)).image (u + ·)) := by
    rintro ⟨T, hT, h⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hT
    have hh : ∀ t ∈ ({a, b, c, d} : Finset (ZMod 12)), ∀ u ∈ ({a, b, c, d} : Finset (ZMod 12)),
        t ≠ u → 4 ≤ (u - t).val ∧ (u - t).val ≤ 8 := fun t ht u hu hn => hd t u (h t ht u hu hn)
    refine three (b - a) (hh a (by simp) b (by simp) hab) (c - a) (hh a (by simp) c (by simp) hac)
      ?_ (d - a) (hh a (by simp) d (by simp) had) ?_ ?_ <;> rw [sub_sub_sub_cancel_right]
    · exact hh b (by simp) c (by simp) hbc
    · exact hh b (by simp) d (by simp) hbd
    · exact hh c (by simp) d (by simp) hcd
  exact ⟨⟨by decide, by decide, fun ⟨T, h4, h, _⟩ => main ⟨T, h4, h⟩⟩, main⟩

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/fault-closed-is-not-enough`. For every set `M` in a
group that contains `e` and is closed under products the first two lines hold, and the fourth follows
from the third. The third line, and the claim, fail for `M = {0, 1, 2, …}` in `ℤ` and `h = 1`
(with `k = 0`). With inverses as well the claim holds. -/
theorem fault_closed_is_not_enough :
    (∀ (G : Type*) [Group G] (M : Set G), (1 : G) ∈ M → (∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) → ∀ h ∈ M,
      h • M ⊆ M ∧ (∀ k ∈ M, k = h * (h⁻¹ * k)) ∧
      (∀ k ∈ M, h⁻¹ * k ∈ M → k ∈ h • M) ∧ ((∀ k ∈ M, h⁻¹ * k ∈ M) → M ⊆ h • M) ∧
      ((∀ x ∈ M, x⁻¹ ∈ M) → h • M = M)) ∧
    (let M : Set ℤ := {n | 0 ≤ n}
     (0 : ℤ) ∈ M ∧ (∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) ∧ (1 : ℤ) ∈ M ∧
      (0 ∈ M ∧ -1 + 0 ∉ M) ∧ (0 : ℤ) ∉ (1 : ℤ) +ᵥ M ∧ (1 : ℤ) +ᵥ M ≠ M) := by
  constructor
  · intro G _ M _ hM h hh
    have l1 : h • M ⊆ M := by rintro _ ⟨y, hy, rfl⟩; exact hM h hh y hy
    have l3 : ∀ k ∈ M, h⁻¹ * k ∈ M → k ∈ h • M := fun k _ hk => ⟨h⁻¹ * k, hk, by simp⟩
    exact ⟨l1, fun k _ => by group, l3, fun H k hk => l3 k hk (H k hk),
      fun hi => l1.antisymm fun k hk => l3 k hk (hM _ (hi h hh) k hk)⟩
  · intro M
    have h0 : (0 : ℤ) ∉ (1 : ℤ) +ᵥ M := by
      rintro ⟨y, hy, e⟩
      simp only [M, Set.mem_ofPred_eq, vadd_eq_add] at hy e
      omega
    have m0 : (0 : ℤ) ∈ M := le_refl (0 : ℤ)
    refine ⟨m0, fun x hx y hy => (add_nonneg hx hy : (0 : ℤ) ≤ x + y), (zero_le_one : (0 : ℤ) ≤ 1), ⟨m0, ?_⟩, h0, ?_⟩
    · simp [M]
    · intro e; rw [e] at h0; exact h0 m0

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/fault-left-to-right`. In every group the first two
lines hold, and the fourth follows from the third. In `S₃` with `H = {e, (1 2)}`, `a = (1 3)`,
`b = (1 2 3)`, where `b = a(1 2)`, the third line and the claim fail. -/
theorem fault_left_to_right :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G), a • (L : Set G) = b • (L : Set G) →
      b ∈ a • (L : Set G) ∧ (∃ h ∈ L, b = a * h) ∧
      ∀ h ∈ L, b = a * h →
        op b • (L : Set G) = op (a * h) • (L : Set G) ∧ op h • (L : Set G) = L ∧
        (op (a * h) • (L : Set G) = op a • (L : Set G) → op b • (L : Set G) = op a • (L : Set G))) ∧
    s13 • (H : Set S3) = c123 • (H : Set S3) ∧
    (s12 ∈ H ∧ c123 = s13 * s12) ∧
    op (s13 * s12) • (H : Set S3) ≠ op s13 • (H : Set S3) ∧
    op s13 • (H : Set S3) ≠ op c123 • (H : Set S3) := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro G _ L a b e
    rw [left_eq] at e
    refine ⟨(mem_left L a b).2 e, ⟨a⁻¹ * b, e, by group⟩, fun h hh hb => ⟨by rw [hb], ?_, ?_⟩⟩
    · have := (right_eq L h 1).2 (by simpa using hh)
      simpa using this
    · intro e'; rw [hb]; exact e'
  · rw [left_eq]; decide
  · rw [Ne, right_eq]; decide
  · rw [Ne, right_eq]; decide

/-- The property asked for in `cube-outside`, for `H = {e, t}`; it is decidable. -/
def CubeAnswer (t g : S3) : Prop := t ≠ 1 ∧ t * t = 1 ∧ ¬ (g ^ 3 = 1 ∨ g ^ 3 = t)

instance (t g : S3) : Decidable (CubeAnswer t g) := by unfold CubeAnswer; infer_instance

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/cube-outside`. A subgroup of index 2 of any group
contains every square. In `S₃` a subgroup has index 3 exactly when it is `{e, t}` with `t` a
transposition; and for such a subgroup `g³` is outside it exactly when `g` is another transposition,
and then `g³ = g`. The pair `t = (1 2)`, `g = (1 3)` is a right answer. -/
theorem cube_outside :
    (∀ (G : Type*) [Group G] (L : Subgroup G), L.index = 2 → ∀ g : G, g ^ 2 ∈ L) ∧
    (∀ L : Subgroup S3, L.index = 3 ↔ ∃ t : S3, t.IsSwap ∧ ∀ x, x ∈ L ↔ x = 1 ∨ x = t) ∧
    (∀ L : Subgroup S3, ∀ t : S3, t.IsSwap → (∀ x, x ∈ L ↔ x = 1 ∨ x = t) → ∀ g : S3,
      (g ^ 3 ∉ L ↔ CubeAnswer t g) ∧ (g ^ 3 ∉ L ↔ g.IsSwap ∧ g ≠ t) ∧ (g.IsSwap → g ^ 3 = g)) ∧
    CubeAnswer s12 s13 := by
  have sw : ∀ t : S3, t.IsSwap ↔ t ≠ 1 ∧ t * t = 1 := by
    intro t
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      revert x y; decide
    · have : ∀ t : S3, t ≠ 1 ∧ t * t = 1 → t = s12 ∨ t = s13 ∨ t = s23 := by decide
      intro h
      rcases this t h with rfl | rfl | rfl
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨0, 2, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
  refine ⟨fun G _ L h g => ?_, fun L => ⟨fun h => ?_, ?_⟩, ?_, by decide⟩
  · by_contra hs
    have hg : g ∉ L := fun hg => hs (L.pow_mem hg 2)
    rcases two_cosets L h g hg (g ^ 2) with e | e
    · exact hs ((left_eq_self L _).1 e)
    · exact hg ((sq_left_eq L g).1 e)
  · have h6 : Nat.card S3 = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have hc := L.card_mul_index
    rw [h, h6] at hc
    have h2 : (L : Set S3).ncard = 2 := by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]; omega
    obtain ⟨a, b, hab, hL⟩ := Set.ncard_eq_two.1 h2
    have hm : ∀ x, x ∈ L ↔ x = a ∨ x = b := fun x => by
      rw [← SetLike.mem_coe, hL]; simp
    have main : ∀ t : S3, t ≠ 1 → (∀ x, x ∈ L ↔ x = 1 ∨ x = t) → t.IsSwap := by
      intro t ht hx
      refine (sw t).2 ⟨ht, ?_⟩
      have htL : t ∈ L := (hx t).2 (Or.inr rfl)
      rcases (hx _).1 (L.mul_mem htL htL) with e | e
      · exact e
      · exact absurd (mul_eq_left.1 e) ht
    rcases (hm 1).1 L.one_mem with rfl | rfl
    · exact ⟨b, main b hab.symm hm, hm⟩
    · have hm' : ∀ x, x ∈ L ↔ x = 1 ∨ x = a := fun x => (hm x).trans or_comm
      exact ⟨a, main a hab hm', hm'⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨h1, h2⟩ := (sw t).1 ht
    have : L = pair t h2 := by ext x; rw [hx, mem_pair]
    rw [this]; exact pair_index t h2 h1
  · intro L t ht hx g
    rw [sw] at ht
    rw [hx, sw]
    refine ⟨⟨fun h => ⟨ht.1, ht.2, h⟩, fun h => h.2.2⟩, ?_, ?_⟩
    · clear hx L; revert ht; revert g; revert t; decide
    · clear hx ht L t; revert g; decide

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/what-two-did`. For any index `g²H = gH` holds
exactly when `g ∈ H` (so the first option is wrong), and any two cosets are in bijection (so the third
is wrong). With index 2 and `g ∉ H` every coset is `H` or `gH`, so `g²H ≠ gH` gives `g²H = H`; with
index 3 this step fails, for `H = {e, (1 2)}` and `g = (1 2 3)` in `S₃`, and in `ℤ` for `H = 3ℤ` and
`g = 1`, where `H`, `1 + H` and `2 + H` are all different and `2 + H` is the coset `g²H`. -/
theorem what_two_did :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (g : G),
      g⁻¹ * g ^ 2 = g ∧ (g ^ 2 • (L : Set G) = g • (L : Set G) ↔ g ∈ L)) ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G), L.index = 2 → ∀ g : G,
      (g ∉ L → ∀ a : G, a • (L : Set G) = L ∨ a • (L : Set G) = g • (L : Set G)) ∧
      (g ^ 2 • (L : Set G) ≠ g • (L : Set G) → g ^ 2 • (L : Set G) = L)) ∧
    (H.index = 3 ∧ c123 ^ 2 • (H : Set S3) ≠ c123 • (H : Set S3) ∧
      c123 ^ 2 • (H : Set S3) ≠ (H : Set S3)) ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G),
      Nonempty (↥(a • (L : Set G)) ≃ ↥(b • (L : Set G)))) ∧
    ((AddSubgroup.zmultiples (3 : ℤ)).index = 3 ∧ (1 : ℤ) ∉ AddSubgroup.zmultiples (3 : ℤ) ∧
      (2 : ℕ) • (1 : ℤ) = 2 ∧
      (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ≠ (1 : ℤ) +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ∧
      (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ≠ (2 : ℤ) +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ∧
      (1 : ℤ) +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ≠
        (2 : ℤ) +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)) := by
  have z : ∀ a b : ℤ, a +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) =
      b +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ↔ (3 : ℤ) ∣ b - a := fun a b => by
    rw [leftAddCoset_eq_iff, Int.mem_zmultiples_iff, neg_add_eq_sub]
  have z0 : ∀ b : ℤ, (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) =
      b +ᵥ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ↔ (3 : ℤ) ∣ b := fun b => by
    have := z 0 b
    rwa [zero_vadd, sub_zero] at this
  refine ⟨fun G _ L g => ⟨by group, sq_left_eq L g⟩, fun G _ L h2 g => ⟨two_cosets L h2 g, fun h => ?_⟩,
    ⟨pair_index _ _ (by decide), ?_, ?_⟩, fun G _ L a b => ?_,
    by simp, by rw [Int.mem_zmultiples_iff]; decide, by decide, by rw [Ne, z0]; decide,
    by rw [Ne, z0]; decide, by rw [Ne, z]; decide⟩
  · have hg : g ∉ L := fun hg => h ((sq_left_eq L g).2 hg)
    exact (two_cosets L h2 g hg (g ^ 2)).resolve_right h
  · rw [Ne, sq_left_eq]; decide
  · rw [Ne, left_eq_self]; decide
  · exact ⟨(Subgroup.leftCosetEquivSubgroup a).trans (Subgroup.leftCosetEquivSubgroup b).symm⟩

/-- The translates of `S` by the elements of `T` cut `ℤ`: every integer is `t + s` with `t ∈ T` and
`s ∈ S` in exactly one way. -/
def CutsLine (S T : Set ℤ) : Prop := ∀ x : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ T ∧ p.2 ∈ S ∧ p.1 + p.2 = x

/-- The same in the words of the drill: the translates cover `ℤ`, and different ones do not overlap. -/
theorem cutsLine_iff (S T : Set ℤ) :
    CutsLine S T ↔ (∀ x : ℤ, ∃ t ∈ T, x ∈ t +ᵥ S) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (t +ᵥ S) (u +ᵥ S) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun t ht u hu hn => Set.disjoint_left.2 ?_⟩
    · obtain ⟨p, ⟨h1, h2, h3⟩, -⟩ := h x
      exact ⟨p.1, h1, p.2, h2, h3⟩
    · rintro x ⟨s, hs, e⟩ ⟨r, hr, e'⟩
      exact hn (congrArg Prod.fst ((h x).unique (y₁ := (t, s)) (y₂ := (u, r)) ⟨ht, hs, e⟩ ⟨hu, hr, e'⟩))
  · rintro ⟨hc, hd⟩ x
    obtain ⟨t, ht, s, hs, e⟩ := hc x
    refine ⟨(t, s), ⟨ht, hs, e⟩, ?_⟩
    rintro ⟨u, r⟩ ⟨hu, hr, e'⟩
    have e : t + s = x := e
    have e' : u + r = x := e'
    have : u = t := by
      by_contra hn
      exact Set.disjoint_left.1 (hd u hu t ht hn) ⟨r, hr, e'⟩ ⟨s, hs, e⟩
    exact Prod.ext this (by change r = s; omega)

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/tiles-of-the-line`. The translates of `{0, 1}` by the
even numbers, of `{0, 2}` by the numbers `4k` and `4k + 1`, and of `{0, 5}` by the numbers `10k + r` with
`0 ≤ r ≤ 4` cut `ℤ`; no set of translates of `{0, 1, 3}` does. The two blocks of the explanation are
covered once each. If `{0, 1, 3}` is itself a piece, a piece containing `2` is one of the three named
there, and each of them is another piece that overlaps it. -/
theorem tiles_of_the_line :
    (∀ S T : Set ℤ, CutsLine S T ↔ (∀ x : ℤ, ∃ t ∈ T, x ∈ t +ᵥ S) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (t +ᵥ S) (u +ᵥ S)) ∧
    CutsLine {0, 1} {t | t % 2 = 0} ∧
    CutsLine {0, 2} {t | t % 4 = 0 ∨ t % 4 = 1} ∧
    (¬ ∃ T : Set ℤ, CutsLine {0, 1, 3} T) ∧
    CutsLine {0, 5} {t | t % 10 ≤ 4} ∧
    ((({0, 2} : Finset ℤ).image (0 + ·)) ∪ (({0, 2} : Finset ℤ).image (1 + ·)) = Finset.Icc 0 3 ∧
      Disjoint (({0, 2} : Finset ℤ).image (0 + ·)) (({0, 2} : Finset ℤ).image (1 + ·))) ∧
    ((Finset.Icc (0 : ℤ) 4).biUnion (fun t => ({0, 5} : Finset ℤ).image (t + ·)) = Finset.Icc 0 9 ∧
      ∀ t ∈ Finset.Icc (0 : ℤ) 4, ∀ u ∈ Finset.Icc (0 : ℤ) 4, t ≠ u →
        Disjoint (({0, 5} : Finset ℤ).image (t + ·)) (({0, 5} : Finset ℤ).image (u + ·))) ∧
    (∀ t : ℤ, 2 ∈ ({0, 1, 3} : Finset ℤ).image (t + ·) →
      (({0, 1, 3} : Finset ℤ).image (t + ·) = {2, 3, 5} ∨
        ({0, 1, 3} : Finset ℤ).image (t + ·) = {1, 2, 4} ∨
        ({0, 1, 3} : Finset ℤ).image (t + ·) = {-1, 0, 2}) ∧
      t ≠ 0 ∧ ¬ Disjoint (({0, 1, 3} : Finset ℤ).image (t + ·)) {0, 1, 3}) := by
  refine ⟨cutsLine_iff, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro x
    refine ⟨(x - x % 2, x % 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · change (x - x % 2) % 2 = 0; omega
    · change x % 2 = 0 ∨ x % 2 = 1; omega
    · change x - x % 2 + x % 2 = x; omega
    · rintro ⟨t, s⟩ ⟨ht, hs, e⟩
      change t % 2 = 0 at ht
      change s = 0 ∨ s = 1 at hs
      change t + s = x at e
      refine Prod.ext ?_ ?_
      · change t = x - x % 2; omega
      · change s = x % 2; omega
  · intro x
    refine ⟨(x - x % 4 / 2 * 2, x % 4 / 2 * 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · change (x - x % 4 / 2 * 2) % 4 = 0 ∨ (x - x % 4 / 2 * 2) % 4 = 1; omega
    · change x % 4 / 2 * 2 = 0 ∨ x % 4 / 2 * 2 = 2; omega
    · change x - x % 4 / 2 * 2 + x % 4 / 2 * 2 = x; omega
    · rintro ⟨t, s⟩ ⟨ht, hs, e⟩
      change t % 4 = 0 ∨ t % 4 = 1 at ht
      change s = 0 ∨ s = 2 at hs
      change t + s = x at e
      refine Prod.ext ?_ ?_
      · change t = x - x % 4 / 2 * 2; omega
      · change s = x % 4 / 2 * 2; omega
  · rintro ⟨T, h⟩
    have two : ∀ t s u r : ℤ, t ∈ T → u ∈ T → (s = 0 ∨ s = 1 ∨ s = 3) → (r = 0 ∨ r = 1 ∨ r = 3) →
        t + s = u + r → t = u := fun t s u r ht hu hs hr e =>
      congrArg Prod.fst ((h (t + s)).unique (y₁ := (t, s)) (y₂ := (u, r)) ⟨ht, hs, rfl⟩ ⟨hu, hr, e.symm⟩)
    obtain ⟨⟨t, _⟩, ⟨ht, -, -⟩, -⟩ := h 0
    change t ∈ T at ht
    obtain ⟨⟨u, r⟩, ⟨hu, hr, e⟩, -⟩ := h (t + 2)
    change u ∈ T at hu
    change r = 0 ∨ r = 1 ∨ r = 3 at hr
    change u + r = t + 2 at e
    rcases hr with rfl | rfl | rfl
    · have := two t 3 u 1 ht hu (by omega) (by omega) (by omega); omega
    · have := two t 1 u 0 ht hu (by omega) (by omega) (by omega); omega
    · have := two t 0 u 1 ht hu (by omega) (by omega) (by omega); omega
  · intro x
    refine ⟨(x - x % 10 / 5 * 5, x % 10 / 5 * 5), ⟨?_, ?_, ?_⟩, ?_⟩
    · change (x - x % 10 / 5 * 5) % 10 ≤ 4; omega
    · change x % 10 / 5 * 5 = 0 ∨ x % 10 / 5 * 5 = 5; omega
    · change x - x % 10 / 5 * 5 + x % 10 / 5 * 5 = x; omega
    · rintro ⟨t, s⟩ ⟨ht, hs, e⟩
      change t % 10 ≤ 4 at ht
      change s = 0 ∨ s = 5 at hs
      change t + s = x at e
      refine Prod.ext ?_ ?_
      · change t = x - x % 10 / 5 * 5; omega
      · change s = x % 10 / 5 * 5; omega
  · intro t ht
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    obtain ⟨s, hs, e⟩ := ht
    have : t = 2 ∨ t = 1 ∨ t = -1 := by omega
    clear hs e
    rcases this with rfl | rfl | rfl <;> decide

end Arche.Drills.Items.Reading
