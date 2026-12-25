import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.SameSize

/-!
Certificates for the drills of `library/drills/grp.cosets.cosets-same-size.yaml`.

The left translate `gS` is `g • S`, in additive writing `g +ᵥ S`, and the right coset `Ha` is
`op a • (H : Set G)`. `S₃` is `Equiv.Perm (Fin 3)`; the points 1, 2, 3 are `0, 1, 2`.
-/

/-- `S₃`, with `(1 2)` and `(1 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
def H : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = s12}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro x (rfl | rfl) <;> decide

instance (x : S3) : Decidable (x ∈ H) := inferInstanceAs (Decidable (x = 1 ∨ x = s12))

theorem mem_left {G : Type*} [Group G] (L : Subgroup G) (a x : G) :
    x ∈ a • (L : Set G) ↔ a⁻¹ * x ∈ L := mem_leftCoset_iff a

theorem mem_right {G : Type*} [Group G] (L : Subgroup G) (a x : G) :
    x ∈ op a • (L : Set G) ↔ x * a⁻¹ ∈ L := mem_rightCoset_iff a

/-- Drill `grp.cosets.cosets-same-size/carry-a-right-coset`. In every group `x ↦ x a⁻¹ b` carries `Ha`
onto `Hb`, one to one, and `x ↦ b a⁻¹ x` carries `aH` onto `bH`. For right cosets the maps
`x ↦ b a⁻¹ x` and `x ↦ x b a⁻¹` fail in `S₃` with `H = {e, (1 2)}`, `a = (1 3)`, `b = (1 2)`. -/
theorem carry_a_right_coset :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G),
      Set.BijOn (fun x => x * a⁻¹ * b) (op a • (L : Set G)) (op b • (L : Set G)) ∧
      (∀ h : G, h * a * a⁻¹ * b = h * b) ∧
      (fun x => b * a⁻¹ * x) '' (a • (L : Set G)) = b • (L : Set G)) ∧
    (fun x => s12 * s13⁻¹ * x) '' (op s13 • (H : Set S3)) ≠ op s12 • (H : Set S3) ∧
    (fun x => x * s12 * s13⁻¹) '' (op s13 • (H : Set S3)) ≠ op s12 • (H : Set S3) := by
  refine ⟨fun G _ L a b => ⟨⟨?_, ?_, ?_⟩, fun h => by group, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_right] at hx ⊢
    simpa [mul_assoc] using hx
  · intro x _ y _ h
    exact mul_right_cancel (mul_right_cancel h)
  · intro y hy
    rw [mem_right] at hy
    refine ⟨y * b⁻¹ * a, ?_, by simp [mul_assoc]⟩
    rw [mem_right]; simpa [mul_assoc] using hy
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_left] at hx ⊢
      simpa [mul_assoc] using hx
    · intro hy
      rw [mem_left] at hy
      refine ⟨a * b⁻¹ * y, ?_, by simp [mul_assoc]⟩
      rw [mem_left]; simpa [mul_assoc] using hy
  all_goals
    intro h
    have hall := h.subset
    rw [Set.image_subset_iff] at hall
    have h1 := hall ((mem_right H s13 s13).2 (by decide))
    have h2 := hall ((mem_right H s13 (s12 * s13)).2 (by decide))
    rw [Set.mem_preimage, mem_right] at h1 h2
    revert h1 h2; decide

/-- The set `{0, 1, 2, 3, 4}` in `ℤ/20`, and its translates. -/
def S : Finset (ZMod 20) := {0, 1, 2, 3, 4}

theorem coe_translate (g : ZMod 20) :
    g +ᵥ (S : Set (ZMod 20)) = ((S.image (g + ·) : Finset (ZMod 20)) : Set (ZMod 20)) := by
  rw [Finset.coe_image]; rfl

theorem translate_injective : Function.Injective fun g : ZMod 20 => g +ᵥ (S : Set (ZMod 20)) := by
  intro g h e
  have e' : S.image (g + ·) = S.image (h + ·) := by
    apply Finset.coe_injective
    rw [← coe_translate, ← coe_translate]; exact e
  have h1 : g ∈ S.image (h + ·) := by rw [← e']; exact Finset.mem_image.2 ⟨0, by decide, by simp⟩
  have h2 : h ∈ S.image (g + ·) := by rw [e']; exact Finset.mem_image.2 ⟨0, by decide, by simp⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨t, ht, e2⟩ := Finset.mem_image.1 h2
  have : s + t = 0 := by
    have : h + (s + t) = h + 0 := by rw [← add_assoc, add_zero]; exact e2
    exact add_left_cancel this
  have key : ∀ s ∈ S, ∀ t ∈ S, s + t = 0 → s = 0 := by decide
  rw [key s hs t ht this, add_zero]

/-- Drill `grp.cosets.cosets-same-size/certain-for-any-subset`. For a set of 5 elements in any group of
20, each translate has 5 elements and the translates cover; and for non-empty sets in any group sizes
and covering hold. In the group `ℤ/20` the set `{0, 1, 2, 3, 4}` has 20 translates, not 4, and `S` and
`1 + S` are different and share the four elements `1, 2, 3, 4`. -/
theorem certain_for_any_subset :
    (∀ (G : Type*) [Group G], Nat.card G = 20 → ∀ T : Set G, T.ncard = 5 →
      (∀ g : G, (g • T).ncard = 5) ∧ (∀ x : G, ∃ g : G, x ∈ g • T)) ∧
    (∀ (G : Type*) [Group G] (T : Set G), T.Nonempty →
      (∀ g : G, Nonempty (↥T ≃ ↥(g • T))) ∧ (∀ x : G, ∃ g : G, x ∈ g • T)) ∧
    (Nat.card (ZMod 20) = 20 ∧ (S : Set (ZMod 20)).ncard = 5) ∧
    (Set.range fun g : ZMod 20 => g +ᵥ (S : Set (ZMod 20))).ncard = 20 ∧
    ((S : Set (ZMod 20)) ≠ (1 : ZMod 20) +ᵥ (S : Set (ZMod 20)) ∧
      (S : Set (ZMod 20)) ∩ ((1 : ZMod 20) +ᵥ (S : Set (ZMod 20))) = {1, 2, 3, 4} ∧
      ((S : Set (ZMod 20)) ∩ ((1 : ZMod 20) +ᵥ (S : Set (ZMod 20)))).ncard = 4) := by
  have inter : (S : Set (ZMod 20)) ∩ ((1 : ZMod 20) +ᵥ (S : Set (ZMod 20))) =
      (({1, 2, 3, 4} : Finset (ZMod 20)) : Set (ZMod 20)) := by
    rw [coe_translate, ← Finset.coe_inter]
    exact congrArg _ (by decide)
  refine ⟨fun G _ _ T hT => ⟨fun g => ?_, ?_⟩, fun G _ T hT => ⟨fun g => ?_, ?_⟩,
    ⟨by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hT, ← Set.image_smul]
    exact Set.ncard_image_of_injective T (MulAction.injective g)
  · obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by omega)
    exact fun x => ⟨x * s⁻¹, s, hs, by simp⟩
  · exact ⟨Equiv.Set.image (fun x : G => g • x) T (MulAction.injective g)⟩
  · obtain ⟨s, hs⟩ := hT
    exact fun x => ⟨x * s⁻¹, s, hs, by simp⟩
  · rw [Set.ncard_coe_finset]; decide
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ translate_injective, Set.ncard_univ]
    simp
  · intro e
    have : (0 : ZMod 20) = 1 := translate_injective (by simpa using e)
    revert this; decide
  · rw [inter]; simp
  · rw [inter, Set.ncard_coe_finset]; decide

/-- `2ℤ`. -/
abbrev Ev : AddSubgroup ℤ := AddSubgroup.zmultiples 2

/-- Drill `grp.cosets.cosets-same-size/infinite-copies`. `2ℤ` is a proper infinite subgroup of `ℤ`,
`h ↦ 1 + h` is a bijection from `2ℤ` onto `1 + 2ℤ`, and there is a bijection between `2ℤ` and `ℤ`. The
bijection between a subgroup and its coset exists in every group, finite or not. -/
theorem infinite_copies :
    (Ev ≠ ⊤ ∧ (Ev : Set ℤ).Infinite) ∧
    Set.BijOn (fun h : ℤ => 1 + h) (Ev : Set ℤ) ((1 : ℤ) +ᵥ (Ev : Set ℤ)) ∧
    Nonempty (↥Ev ≃ ℤ) ∧ Nonempty (↥((1 : ℤ) +ᵥ (Ev : Set ℤ)) ≃ ℤ) ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a : G),
      Set.BijOn (fun h => a * h) (L : Set G) (a • (L : Set G))) := by
  have b : Set.BijOn (fun h : ℤ => 1 + h) (Ev : Set ℤ) ((1 : ℤ) +ᵥ (Ev : Set ℤ)) :=
    ⟨fun h hh => ⟨h, hh, rfl⟩, (add_right_injective 1).injOn, fun _ ⟨h, hh, e⟩ => ⟨h, hh, e⟩⟩
  have e : ℤ ≃ ↥Ev := Equiv.ofBijective (fun n => ⟨2 * n, Int.mem_zmultiples_iff.2 ⟨n, rfl⟩⟩) (by
    constructor
    · intro m n h
      have : 2 * m = 2 * n := congrArg Subtype.val h
      omega
    · rintro ⟨x, hx⟩
      obtain ⟨n, rfl⟩ := Int.mem_zmultiples_iff.1 hx
      exact ⟨n, rfl⟩)
  refine ⟨⟨fun h => ?_, ?_⟩, b, ⟨e.symm⟩, ⟨(b.equiv _).symm.trans e.symm⟩, fun G _ L a =>
    ⟨fun h hh => ⟨h, hh, rfl⟩, (mul_right_injective a).injOn, fun _ ⟨h, hh, e⟩ => ⟨h, hh, e⟩⟩⟩
  · have : (1 : ℤ) ∈ Ev := by rw [h]; trivial
    rw [Int.mem_zmultiples_iff] at this; revert this; decide
  · rw [← Set.infinite_coe_iff]; exact Infinite.of_injective e e.injective

/-- Drill `grp.cosets.cosets-same-size/size-of-a-translate`. For every finite subset `S` of a group,
subgroup or not, and every `g`, the set `gS` has as many elements as `S`, so never fewer, because
`gs = gt` gives `s = t`. -/
theorem size_of_a_translate (G : Type*) [Group G] :
    (¬ ∃ (S : Set G) (g : G), S.Finite ∧ (g • S).ncard < S.ncard) ∧
    (∀ (S : Set G) (g : G), S.Finite → (g • S).Finite ∧ (g • S).ncard = S.ncard) ∧
    (∀ g s t : G, g * s = g * t → s = t) := by
  have h : ∀ (S : Set G) (g : G), (g • S).ncard = S.ncard := fun S g => by
    rw [← Set.image_smul]; exact Set.ncard_image_of_injective S (MulAction.injective g)
  exact ⟨fun ⟨S, g, _, hl⟩ => hl.ne (h S g), fun S g hS => ⟨hS.smul_set, h S g⟩,
    fun _ _ _ => mul_left_cancel⟩

/-- `a + nℤ` as a set of integers. -/
abbrev res (n a : ℤ) : Set ℤ := a +ᵥ (AddSubgroup.zmultiples n : Set ℤ)

theorem mem_res (n a x : ℤ) : x ∈ res n a ↔ n ∣ x - a := by
  rw [res, mem_leftAddCoset_iff, SetLike.mem_coe, Int.mem_zmultiples_iff, neg_add_eq_sub]

theorem res_iff (n a b : ℤ) : res n a = res n b ↔ n ∣ b - a := by
  rw [res, res, leftAddCoset_eq_iff, Int.mem_zmultiples_iff, neg_add_eq_sub]

theorem res_infinite (n a : ℤ) (hn : n ≠ 0) : (res n a).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℤ => a + n * k)
    (fun k l h => mul_left_cancel₀ hn (add_left_cancel h))
    (fun k => (mem_res n a _).2 ⟨k, by ring⟩)

/-- Drill `grp.cosets.cosets-same-size/two-infinite-subgroups`. `2ℤ` has two cosets, the even and the
odd numbers, and `3ℤ` has three, one for each remainder. All these cosets are infinite, and there is a
bijection between any coset of `2ℤ` and any coset of `3ℤ`, so the sizes do not tell the numbers. -/
theorem two_infinite_subgroups :
    (Set.range (res 2)).ncard = 2 ∧ (Set.range (res 3)).ncard = 3 ∧
    Set.range (res 2) = {{x | Even x}, {x | Odd x}} ∧
    Set.range (res 3) = {{x | x % 3 = 0}, {x | x % 3 = 1}, {x | x % 3 = 2}} ∧
    ((AddSubgroup.zmultiples (2 : ℤ) : Set ℤ).Infinite ∧
      (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ).Infinite) ∧
    (∀ a : ℤ, (res 2 a).Infinite ∧ (res 3 a).Infinite) ∧
    (∀ a b : ℤ, Nonempty (↥(res 2 a) ≃ ↥(res 3 b))) := by
  have r2 : Set.range (res 2) = {res 2 0, res 2 1} := by
    ext C
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      simp only [res_iff]; omega
    · rintro (h | h) <;> exact ⟨_, h.symm⟩
  have r3 : Set.range (res 3) = {res 3 0, res 3 1, res 3 2} := by
    ext C
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      simp only [res_iff]; omega
    · rintro (h | h | h) <;> exact ⟨_, h.symm⟩
  have e0 : res 2 0 = {x | Even x} := by
    ext x; rw [mem_res, Set.mem_ofPred_eq, Int.even_iff]; omega
  have e1 : res 2 1 = {x | Odd x} := by
    ext x; rw [mem_res, Set.mem_ofPred_eq, Int.odd_iff]; omega
  have t : ∀ r : ℤ, 0 ≤ r → r < 3 → res 3 r = {x | x % 3 = r} := by
    intro r h0 h1
    ext x; rw [mem_res, Set.mem_ofPred_eq]; omega
  have i2 : ∀ a, (res 2 a).Infinite := fun a => res_infinite 2 a (by decide)
  have i3 : ∀ a, (res 3 a).Infinite := fun a => res_infinite 3 a (by decide)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun a => ⟨i2 a, i3 a⟩, fun a b => ?_⟩
  · rw [r2, Set.ncard_pair]; rw [Ne, res_iff]; decide
  · rw [r3, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, res_iff] <;> decide
  · rw [r2, e0, e1]
  · rw [r3, t 0 (by decide) (by decide), t 1 (by decide) (by decide), t 2 (by decide) (by decide)]
  · simpa [res] using i2 0
  · simpa [res] using i3 0
  · have := (i2 a).to_subtype
    have := (i3 b).to_subtype
    exact nonempty_equiv_of_countable

end Arche.Drills.Items.SameSize
