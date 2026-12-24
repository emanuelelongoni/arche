import Arche.Developments.LagrangeEqualCosets.Shared

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim1

open Pointwise Shared

/-!
Certificate for the claim `m1` of `dev.grp.cosets.lagrange.equal-cosets`, stated in the opening and
in the note on choices in the section "When the group is infinite".

`a +ᵥ threeZ` is the translate `a + 3ℤ`. An integer lies in it exactly when it differs from `a` by a
multiple of 3, and everything follows by division with remainder.
-/

/-- The subgroup `3ℤ` of `ℤ`, as a set. -/
abbrev threeZ : Set ℤ := (AddSubgroup.zmultiples (3 : ℤ) : AddSubgroup ℤ)

theorem mem_threeZ (x : ℤ) : x ∈ threeZ ↔ 3 ∣ x := mem_multiples 3 x

theorem mem_shift (a x : ℤ) : x ∈ a +ᵥ threeZ ↔ 3 ∣ x - a := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_threeZ, vadd_eq_add, neg_add_eq_sub]

theorem translate_eq_iff (a b : ℤ) : a +ᵥ threeZ = b +ᵥ threeZ ↔ 3 ∣ a - b := by
  constructor
  · intro e
    rw [← mem_shift, ← e, mem_shift, sub_self]
    exact ⟨0, rfl⟩
  · intro d
    ext x
    rw [mem_shift, mem_shift]
    omega

/-- The claim `m1`. -/
theorem certificate :
    -- the translates are these three sets
    Set.range (fun a : ℤ => a +ᵥ threeZ) = {threeZ, (1 : ℤ) +ᵥ threeZ, (2 : ℤ) +ᵥ threeZ} ∧
    -- they are different
    (threeZ ≠ (1 : ℤ) +ᵥ threeZ ∧ threeZ ≠ (2 : ℤ) +ᵥ threeZ ∧
      (1 : ℤ) +ᵥ threeZ ≠ (2 : ℤ) +ᵥ threeZ) ∧
    -- no two of them overlap
    (threeZ ∩ ((1 : ℤ) +ᵥ threeZ) = ∅ ∧ threeZ ∩ ((2 : ℤ) +ᵥ threeZ) = ∅ ∧
      ((1 : ℤ) +ᵥ threeZ) ∩ ((2 : ℤ) +ᵥ threeZ) = ∅) ∧
    -- together they are `ℤ`
    threeZ ∪ ((1 : ℤ) +ᵥ threeZ) ∪ ((2 : ℤ) +ᵥ threeZ) = Set.univ ∧
    ∀ C ∈ ({threeZ, (1 : ℤ) +ᵥ threeZ, (2 : ℤ) +ᵥ threeZ} : Set (Set ℤ)),
      -- translation by 3 leaves each of them as it is
      (3 : ℤ) +ᵥ C = C ∧
      -- and both sets of choices contain exactly one element of each
      (∃! t : ℤ, t ∈ ({0, 1, 2} : Set ℤ) ∧ t ∈ C) ∧
      (∃! t : ℤ, t ∈ ({0, 1, -1} : Set ℤ) ∧ t ∈ C) := by
  have zero : threeZ = (0 : ℤ) +ᵥ threeZ := (zero_vadd ℤ threeZ).symm
  have apart (a b : ℤ) (hab : ¬ 3 ∣ a - b) : (a +ᵥ threeZ) ∩ (b +ᵥ threeZ) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => hab ?_
    have h := hx.1
    have h' := hx.2
    rw [mem_shift] at h h'
    omega
  have each (a : ℤ) : (3 : ℤ) +ᵥ (a +ᵥ threeZ) = a +ᵥ threeZ ∧
      (∃! t : ℤ, t ∈ ({0, 1, 2} : Set ℤ) ∧ t ∈ a +ᵥ threeZ) ∧
      (∃! t : ℤ, t ∈ ({0, 1, -1} : Set ℤ) ∧ t ∈ a +ᵥ threeZ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [vadd_vadd, translate_eq_iff]
      show 3 ∣ 3 + a - a
      omega
    · simp only [mem_shift, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨a % 3, ⟨by omega, by omega⟩, fun t ht => by omega⟩
    · simp only [mem_shift, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨(a + 1) % 3 - 1, ⟨by omega, by omega⟩, fun t ht => by omega⟩
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext C
    constructor
    · rintro ⟨a, rfl⟩
      have cases : 3 ∣ a - 0 ∨ 3 ∣ a - 1 ∨ 3 ∣ a - 2 := by omega
      rcases cases with d | d | d
      · exact Or.inl (((translate_eq_iff _ _).2 d).trans zero.symm)
      · exact Or.inr (Or.inl ((translate_eq_iff _ _).2 d))
      · exact Or.inr (Or.inr ((translate_eq_iff _ _).2 d))
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, zero.symm⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · intro e
    exact absurd ((translate_eq_iff 0 1).1 (zero.symm.trans e)) (by decide)
  · intro e
    exact absurd ((translate_eq_iff 0 2).1 (zero.symm.trans e)) (by decide)
  · intro e
    exact absurd ((translate_eq_iff 1 2).1 e) (by decide)
  · have := apart 0 1 (by decide)
    rwa [← zero] at this
  · have := apart 0 2 (by decide)
    rwa [← zero] at this
  · exact apart 1 2 (by decide)
  · refine Set.eq_univ_of_forall fun x => ?_
    rw [Set.mem_union, Set.mem_union, mem_threeZ, mem_shift, mem_shift]
    omega
  · rintro C (rfl | rfl | rfl)
    · have := each 0
      rwa [← zero] at this
    · exact each 1
    · exact each 2

end Arche.Developments.LagrangeEqualCosets.Claim1
