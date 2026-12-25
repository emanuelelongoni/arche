import Arche.Lessons.First.W2Sequences.Splice

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim3

open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Splice Finset

/-!
Certificate for the claim `m3` of `dev.mod.sequences.short.lock-and-counter`, stated in the section
"Long sequences are chains of short ones".

The modules `M_1, …, M_n` are the terms `M 1, …, M n` of a family, with `M 0 = 0` and `M (n + 1) = 0`, and
`f i` is the map from `M i` to `M (i + 1)`. `ExactSeq M f n` says that the sequence is exact at
`M 1, …, M n`. `three` is the map `1 ↦ 3`, `mul 12 8` is `x ↦ 8x`, and `rem4` is the remainder modulo `4`.
-/

/-- The sizes at the odd places and at the even places have the same product. For one module, and for
none, this is true as well. -/
theorem sizes_all {R : Type*} [Ring R] (M : ℕ → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (f : ∀ i, M i →ₗ[R] M (i + 1)) (n : ℕ) [Subsingleton (M 0)]
    [Subsingleton (M (n + 1))] (h : ExactSeq M f n) (fin : ∀ i, 1 ≤ i → i ≤ n → Finite (M i)) :
    ∏ i ∈ Icc 1 n with Odd i, Nat.card (M i) = ∏ i ∈ Icc 1 n with Even i, Nat.card (M i) := by
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · have e : LinearMap.range (f 0) = LinearMap.ker (f 1) := h 0 (by omega)
    have z : ∀ x : M 1, x = 0 := by
      intro x
      have hx : x ∈ LinearMap.range (f 0) := e ▸ LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      obtain ⟨y, rfl⟩ := hx
      rw [Subsingleton.elim y 0, map_zero]
    have : Unique (M 1) := ⟨⟨0⟩, z⟩
    simp [filter_singleton]
  · obtain ⟨o, e⟩ := sizes M f n hn h fin
    exact o.trans e.symm

/-- The claim `m3`. -/
theorem certificate :
    -- the sequence `0 → ℤ/4 → ℤ/12 → ℤ/12 → ℤ/4 → 0`, its maps, and its exactness at the four places
    ((three 1 = 3 ∧ (∀ x, mul 12 8 x = 8 * x) ∧
        (∀ x : ZMod 12, rem4 x = ((x.val % 4 : ℕ) : ZMod 4))) ∧
      (ExactAt (fromZero ℤ (ZMod 4)) three ∧ ExactAt three (mul 12 8) ∧
        ExactAt (mul 12 8) rem4 ∧ ExactAt rem4 (toZero ℤ (ZMod 4))) ∧
      (LinearMap.ker (mul 12 8) : Set (ZMod 12)) = {0, 3, 6, 9} ∧
      (LinearMap.range (mul 12 8) : Set (ZMod 12)) = {0, 4, 8}) ∧
    -- the two pieces `0 → ℤ/4 → ℤ/12 → Z → 0` and `0 → Z → ℤ/12 → ℤ/4 → 0` with `Z = {0, 4, 8}`
    (ShortExact three (mul 12 8).rangeRestrict ∧
      ShortExact (LinearMap.range (mul 12 8)).subtype rem4) ∧
    -- the products of the sizes, for every exact sequence `0 → M_1 → ⋯ → M_n → 0` of finite modules
    (∀ (R : Type*) [Ring R] (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      (f : ∀ i, M i →ₗ[R] M (i + 1)) (n : ℕ), Subsingleton (M 0) → Subsingleton (M (n + 1)) →
      ExactSeq M f n → (∀ i, 1 ≤ i → i ≤ n → Finite (M i)) →
      ∏ i ∈ Icc 1 n with Odd i, Nat.card (M i) =
        ∏ i ∈ Icc 1 n with Even i, Nat.card (M i)) := by
  obtain ⟨e0, e1, e2, e3⟩ := exact_eight
  refine ⟨⟨⟨by decide, fun _ => rfl, by decide⟩, exact_eight, ker_eq_of _ _ (by decide),
    range_eq_of _ _ (by decide)⟩, ⟨⟨e0, ?_, ?_⟩, ⟨?_, ?_, e3⟩⟩, ?_⟩
  · exact e1.trans (LinearMap.ker_rangeRestrict _).symm
  · exact (exact_right _).mpr (LinearMap.surjective_rangeRestrict _)
  · exact (exact_left _).mpr Subtype.val_injective
  · exact (Submodule.range_subtype _).trans e2
  · intro R _ M _ _ f n _ _ h fin
    exact sizes_all M f n h fin

end Arche.Developments.LockAndCounter.Claim3
