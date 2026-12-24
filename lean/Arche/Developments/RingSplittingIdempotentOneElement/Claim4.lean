import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Ring.Prod

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.splitting.idempotent.one-element`, stated in the sections
"How much choice is left?" and "What did we use?".

`V₄` is any group with `IsKleinFour`, that is, with four elements whose squares are `1`. The letters
`a` and `b` stand for two different elements other than `1`. A complement of a subgroup `H` is a
subgroup `K` with `Subgroup.IsComplement' H K`: every element is a product `h * k` in exactly one way.

One theorem about `V₄`, in its multiplicative and its additive form, serves for the group, for the
ring `ℤ/2 × ℤ/2` and for the group with zero products. A subgroup `K` that completes `{1, a}` contains
`b` or `ab`, because `b` is `1 * b` or `a * (ab)`. It does not contain `a`, so it has no further element.
-/

universe u

section Klein
variable {G : Type u} [Group G] [IsKleinFour G]

/-- The subgroup `{1, x}` of `V₄`. -/
@[to_additive addTwo /-- The subgroup `{0, x}` of `V₄`, written with addition. -/]
def two (x : G) : Subgroup G where
  carrier := {1, x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    exacts [Or.inl (one_mul 1), Or.inr (one_mul _), Or.inr (mul_one _),
      Or.inl (IsKleinFour.mul_self _)]
  inv_mem' := by
    rintro _ (rfl | rfl)
    exacts [Or.inl inv_one, Or.inr (IsKleinFour.inv_eq_self _)]

/-- `V₄ = {1, a, b, ab}`. -/
@[to_additive add_four]
theorem four {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (g : G) :
    g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
  by_cases h1 : g = 1
  · exact Or.inl h1
  by_cases h2 : g = a
  · exact Or.inr (Or.inl h2)
  by_cases h3 : g = b
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr (IsKleinFour.eq_mul_of_ne_all ha hb hab h1 h2 h3)))

/-- For each `c` other than `1` and `a`, the subgroup `{1, c}` completes `{1, a}`. -/
@[to_additive add_completes]
theorem completes {a c : G} (ha : a ≠ 1) (hc : c ≠ 1) (hac : a ≠ c) :
    Subgroup.IsComplement' (two a) (two c) := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
    have h' : x * y = x' * y' := h
    -- `x'⁻¹ x = y' y⁻¹` lies in both subgroups, so it is `1`
    have e : x'⁻¹ * x = y' * y⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h']
    have h1 : x'⁻¹ * x = 1 := by
      have m1 : x'⁻¹ * x ∈ two a := (two a).mul_mem ((two a).inv_mem hx') hx
      have m2 : x'⁻¹ * x ∈ two c := e ▸ (two c).mul_mem hy' ((two c).inv_mem hy)
      rcases m1 with m | m
      · exact m
      · exact m2.resolve_right fun m' => hac (m.symm.trans m')
    have ex : x' = x := inv_mul_eq_one.mp h1
    have ey : y' = y := mul_inv_eq_one.mp (e.symm.trans h1)
    subst ex ey
    rfl
  · intro g
    rcases four ha hc hac g with rfl | rfl | rfl | rfl
    · exact ⟨(⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩), one_mul 1⟩
    · exact ⟨(⟨_, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩), mul_one _⟩
    · exact ⟨(⟨1, Or.inl rfl⟩, ⟨_, Or.inr rfl⟩), one_mul _⟩
    · exact ⟨(⟨_, Or.inr rfl⟩, ⟨_, Or.inr rfl⟩), rfl⟩

/-- A subgroup that contains `c` and not `a` is `{1, c}`. -/
@[to_additive eq_addTwo]
theorem eq_two {a c : G} (ha : a ≠ 1) (hc : c ≠ 1) (hac : a ≠ c) {K : Subgroup G} (hcK : c ∈ K)
    (haK : a ∉ K) : K = two c := by
  ext g
  constructor
  · intro hg
    rcases four ha hc hac g with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hg haK
    · exact Or.inr rfl
    · exact absurd ((K.mul_mem_cancel_right hcK).mp hg) haK
  · rintro (rfl | rfl)
    exacts [K.one_mem, hcK]

/-- The subgroup `{1, a}` has exactly the complements `{1, b}` and `{1, ab}`. -/
@[to_additive add_complements]
theorem complements {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (K : Subgroup G) :
    Subgroup.IsComplement' (two a) K ↔ K = two b ∨ K = two (a * b) := by
  have h1 : a * b ≠ 1 := fun h =>
    hab ((eq_inv_of_mul_eq_one_left h).trans (IsKleinFour.inv_eq_self b))
  have h2 : a ≠ a * b := fun h => hb (mul_eq_left.mp h.symm)
  constructor
  · intro h
    -- otherwise `a = a * 1 = 1 * a` in two ways
    have haK : a ∉ K := fun hK => by
      have e := @h.1 (⟨a, Or.inr rfl⟩, ⟨1, K.one_mem⟩) (⟨1, Or.inl rfl⟩, ⟨a, hK⟩)
        ((mul_one a).trans (one_mul a).symm)
      exact ha (congrArg Subtype.val (Prod.mk.inj e).1)
    obtain ⟨⟨⟨x, hx⟩, ⟨k, hk⟩⟩, e⟩ := h.2 b
    have e' : x * k = b := e
    rcases hx with rfl | rfl
    · rw [one_mul] at e'
      exact Or.inl (eq_two ha hb hab (e' ▸ hk) haK)
    · have hk' : k = x * b := by
        rw [← e', ← mul_assoc, IsKleinFour.mul_self, one_mul]
      exact Or.inr (eq_two ha h1 h2 (hk' ▸ hk) haK)
  · rintro (rfl | rfl)
    exacts [completes ha hb hab, completes ha h1 h2]

@[to_additive addTwo_ne]
theorem two_ne {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : two b ≠ two (a * b) := by
  intro h
  have hm : b ∈ two (a * b) := h ▸ (Or.inr rfl : b ∈ two b)
  rcases hm with h | h
  · exact hb h
  · exact ha (mul_eq_right.mp h.symm)

end Klein

/-! ### The ring `ℤ/2 × ℤ/2` -/

/-- The ring `ℤ/2 × ℤ/2`, whose additive group is `V₄`. -/
abbrev F := ZMod 2 × ZMod 2

/-- The ideal of the pairs `(a, 0)`. -/
def first : Ideal F := RingHom.ker (RingHom.snd (ZMod 2) (ZMod 2))

/-- The ideal of the pairs `(0, b)`. -/
def second : Ideal F := RingHom.ker (RingHom.fst (ZMod 2) (ZMod 2))

theorem mem_first (x : F) : x ∈ first ↔ ∃ a, x = (a, 0) :=
  ⟨fun h => ⟨x.1, Prod.ext rfl h⟩, by rintro ⟨a, rfl⟩; exact RingHom.mem_ker.mpr rfl⟩

theorem mem_second (x : F) : x ∈ second ↔ ∃ b, x = (0, b) :=
  ⟨fun h => ⟨x.2, Prod.ext h rfl⟩, by rintro ⟨b, rfl⟩; exact RingHom.mem_ker.mpr rfl⟩

theorem first_eq : first.toAddSubgroup = addTwo (1, 0) := by
  ext x
  change x ∈ first ↔ x = 0 ∨ x = (1, 0)
  rw [mem_first]
  revert x
  decide

theorem second_eq : second.toAddSubgroup = addTwo (0, 1) := by
  ext x
  change x ∈ second ↔ x = 0 ∨ x = (0, 1)
  rw [mem_second]
  revert x
  decide

/-- Exactly two additive subgroups complete the ideal of the pairs `(a, 0)`. -/
theorem ring_complements (K : AddSubgroup F) :
    AddSubgroup.IsComplement' first.toAddSubgroup K ↔
      K = second.toAddSubgroup ∨ K = addTwo (1, 1) := by
  rw [first_eq, second_eq]
  exact add_complements (a := ((1, 0) : F)) (b := (0, 1)) (by decide) (by decide) (by decide) K

/-- `(1, 1)` is in the second subgroup, and `(1, 1)(1, 0) = (1, 0)` is not. -/
theorem diagonal_not_ideal : ¬ ∃ L : Ideal F, L.toAddSubgroup = addTwo (1, 1) := by
  rintro ⟨L, hL⟩
  have mem (x : F) : x ∈ L ↔ x = 0 ∨ x = (1, 1) := by
    change x ∈ L.toAddSubgroup ↔ _
    rw [hL]
    rfl
  have h := (mem _).mp (L.mul_mem_right (1, 0) ((mem (1, 1)).mpr (Or.inr rfl)))
  exact absurd h (by decide)

/-! ### Zero products -/

/-- The additive group `V₄`, in which every product is `0`. -/
@[instance_reducible] def zeroProducts : NonUnitalRing F where
  __ : AddCommGroup F := inferInstance
  mul _ _ := 0
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl

/-- The claim `m4`. -/
theorem certificate :
    -- the group `V₄ = {1, a, b, ab}`: the complements of `{1, a}` are `{1, b}` and `{1, ab}`
    (∀ (G : Type u) [Group G] [IsKleinFour G] (a b : G), a ≠ 1 → b ≠ 1 → a ≠ b →
      (Set.univ : Set G) = {1, a, b, a * b} ∧
      (∀ x : G, (two x : Set G) = {1, x}) ∧
      (∀ K : Subgroup G, Subgroup.IsComplement' (two a) K ↔ K = two b ∨ K = two (a * b)) ∧
      two b ≠ two (a * b)) ∧
    -- the ring `ℤ/2 × ℤ/2`: the ideals of the pairs `(a, 0)` and of the pairs `(0, b)`
    ((∀ x, x ∈ first ↔ ∃ a, x = (a, 0)) ∧ (∀ x, x ∈ second ↔ ∃ b, x = (0, b)) ∧
      ((addTwo (1, 1) : AddSubgroup F) : Set F) = {(0, 0), (1, 1)} ∧
      (∀ K : AddSubgroup F, AddSubgroup.IsComplement' first.toAddSubgroup K ↔
        K = second.toAddSubgroup ∨ K = addTwo (1, 1)) ∧
      second.toAddSubgroup ≠ addTwo (1, 1) ∧
      ¬ ∃ L : Ideal F, L.toAddSubgroup = addTwo (1, 1)) ∧
    -- if all products are `0`, every subgroup absorbs products from both sides,
    (∀ (V : Type u) [NonUnitalRing V], (∀ x y : V, x * y = 0) →
      ∀ K : AddSubgroup V, ∀ k ∈ K, ∀ r : V, r * k ∈ K ∧ k * r ∈ K) ∧
    -- there is such a multiplication on `V₄`, written with addition,
    (∃ (V : Type) (_ : NonUnitalRing V), IsAddKleinFour V ∧ ∀ x y : V, x * y = 0) ∧
    -- and `{0, a}` is completed by `{0, b}` and by `{0, a + b}`, which are different
    (∀ (V : Type u) [AddGroup V] [IsAddKleinFour V] (a b : V), a ≠ 0 → b ≠ 0 → a ≠ b →
      (∀ K : AddSubgroup V,
        AddSubgroup.IsComplement' (addTwo a) K ↔ K = addTwo b ∨ K = addTwo (a + b)) ∧
      addTwo b ≠ addTwo (a + b)) := by
  refine ⟨fun G _ _ a b ha hb hab => ⟨?_, fun _ => rfl, complements ha hb hab, two_ne ha hb⟩,
    ⟨mem_first, mem_second, rfl, ring_complements, ?_, diagonal_not_ideal⟩,
    fun V _ h K k _ r => ?_, ⟨F, zeroProducts, ?_, fun _ _ => rfl⟩,
    fun V _ _ a b ha hb hab => ⟨add_complements ha hb hab, addTwo_ne ha hb⟩⟩
  · exact (Set.eq_univ_of_forall (four ha hb hab)).symm
  · rw [second_eq]
    exact addTwo_ne (a := ((1, 0) : F)) (b := (0, 1)) (by decide) (by decide)
  · rw [h, h]
    exact ⟨K.zero_mem, K.zero_mem⟩
  · exact (inferInstance : IsAddKleinFour F)

end Arche.Developments.RingSplittingIdempotentOneElement.Claim4
