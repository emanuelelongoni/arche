import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Even numbers modulo two

Certificate for `mod.scalars.false-inclusion.witness`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.FalseInclusion

open TensorProduct

noncomputable section

/-- The claim of `mod.scalars.false-inclusion`: for a submodule `A` of `B` the map
`M ⊗ A → M ⊗ B`, `m ⊗ a ↦ m ⊗ a`, is injective. -/
def Claim : Prop :=
  ∀ (R B M : Type) [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
    (A : Submodule R B), Function.Injective (A.subtype.lTensor M)

/-- The even numbers `2ℤ`, a submodule of `ℤ`. -/
def evens : Submodule ℤ ℤ where
  carrier := {n | ∃ k : ℤ, n = 2 * k}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by ring⟩
  smul_mem' := by
    rintro c _ ⟨k, rfl⟩
    exact ⟨c * k, by rw [smul_eq_mul]; ring⟩

theorem mem_evens {n : ℤ} : n ∈ evens ↔ ∃ k : ℤ, n = 2 * k := Iff.rfl

/-- The number `2k` as an element of `2ℤ`. -/
def twice (k : ℤ) : evens := ⟨2 * k, k, rfl⟩

/-- Step 1: in `ℤ/2 ⊗ ℤ` the factor `2` crosses to the left:
`1 ⊗ 2 = 1 ⊗ 2 · 1 = 2 ⊗ 1 = 0 ⊗ 1 = 0`. -/
theorem zero_among_all : (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) = 0 :=
  calc (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) = (1 : ZMod 2) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) := by
        rw [smul_eq_mul, mul_one]
    _ = ((2 : ℤ) • (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) := (smul_tmul _ _ _).symm
    _ = (0 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) := by rw [show (2 : ℤ) • (1 : ZMod 2) = 0 by decide]
    _ = 0 := zero_tmul _ _

/-- The number `k` for an even number `2k`. -/
def half (a : evens) : ℤ := (a : ℤ) / 2

/-- `k` is determined by `2k`, so the map of Step 2 is well defined. -/
theorem half_twice (k : ℤ) : half (twice k) = k :=
  Int.mul_ediv_cancel_left k two_ne_zero

theorem eq_twice (a : evens) : ∃ k : ℤ, a = twice k := by
  obtain ⟨_, k, rfl⟩ := a
  exact ⟨k, rfl⟩

theorem half_add (a b : evens) : half (a + b) = half a + half b := by
  obtain ⟨k, rfl⟩ := eq_twice a
  obtain ⟨l, rfl⟩ := eq_twice b
  rw [show twice k + twice l = twice (k + l) from Subtype.ext (mul_add 2 k l).symm]
  simp only [half_twice]

theorem half_smul (c : ℤ) (a : evens) : half (c • a) = c * half a := by
  obtain ⟨k, rfl⟩ := eq_twice a
  rw [show c • twice k = twice (c * k) from Subtype.ext (mul_left_comm c 2 k)]
  simp only [half_twice]

/-- The map `ℤ/2 × 2ℤ → ℤ/2`, `(m, 2k) ↦ k m`, additive in both arguments. -/
def pairing : ZMod 2 →ₗ[ℤ] evens →ₗ[ℤ] ZMod 2 :=
  LinearMap.mk₂ ℤ (fun m a => (half a : ZMod 2) * m)
    (fun m n a => mul_add _ m n)
    (fun c m a => by simp only [zsmul_eq_mul]; ring)
    (fun m a b => by rw [half_add]; push_cast; ring)
    (fun c m a => by rw [half_smul]; push_cast; rw [zsmul_eq_mul]; ring)

/-- The homomorphism on the tensor product, `m ⊗ 2k ↦ k m`. -/
def value : ZMod 2 ⊗[ℤ] evens →ₗ[ℤ] ZMod 2 := TensorProduct.lift pairing

theorem value_tmul (m : ZMod 2) (k : ℤ) : value (m ⊗ₜ twice k) = (k : ZMod 2) * m := by
  have h : value (m ⊗ₜ twice k) = (half (twice k) : ZMod 2) * m := rfl
  rw [h, half_twice]

/-- Step 2: in `ℤ/2 ⊗ 2ℤ` the tensor `1 ⊗ 2` is not `0`, as its image is `1`. -/
theorem not_zero_among_even : (1 : ZMod 2) ⊗ₜ[ℤ] twice 1 ≠ 0 := by
  intro h
  have e : value ((1 : ZMod 2) ⊗ₜ twice 1) = 1 := by rw [value_tmul]; decide
  rw [h, map_zero] at e
  exact absurd e (by decide)

/-- **`mod.scalars.false-inclusion.witness`.**  The claim is false.  In `ℤ/2 ⊗ ℤ` the tensor
`1 ⊗ 2` is `0`; there is a homomorphism `ℤ/2 ⊗ 2ℤ → ℤ/2` with `m ⊗ 2k ↦ k m`, which sends `1 ⊗ 2`
to `1`, so there `1 ⊗ 2` is not `0`; and the inclusion sends the second tensor to the first.
Also, `1` is not in `2ℤ`. -/
theorem false_inclusion :
    ¬ Claim ∧
    (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) = 0 ∧
    (∃ g : ZMod 2 ⊗[ℤ] evens →+ ZMod 2, (∀ m k, g (m ⊗ₜ twice k) = (k : ZMod 2) * m) ∧
      g (1 ⊗ₜ twice 1) = 1) ∧
    (1 : ZMod 2) ⊗ₜ[ℤ] twice 1 ≠ 0 ∧
    evens.subtype.lTensor (ZMod 2) (1 ⊗ₜ twice 1) = (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) ∧
    (1 : ℤ) ∉ evens := by
  have image : evens.subtype.lTensor (ZMod 2) (1 ⊗ₜ twice 1) = (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) := rfl
  refine ⟨fun h => not_zero_among_even ?_, zero_among_all,
    ⟨value.toAddMonoidHom, value_tmul, ?_⟩, not_zero_among_even, image, ?_⟩
  · apply h ℤ ℤ (ZMod 2) evens
    rw [image, zero_among_all, map_zero]
  · exact (value_tmul 1 1).trans (by decide)
  · rintro ⟨k, hk⟩
    omega

end

end Arche.Lessons.Next.N9Scalars.FalseInclusion
