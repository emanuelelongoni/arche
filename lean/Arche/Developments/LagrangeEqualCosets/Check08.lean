import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check08

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-08`.

In `G = ℤ` with `H = 2ℤ`: the map `n ↦ 2n` is a bijection `ℤ → 2ℤ` although `2ℤ` is a
proper subgroup (so A is false); every coset of `2ℤ` is in bijection with `2ℤ` (B); `ℤ` is in
bijection with `(ℤ/2ℤ) × 2ℤ` (C); and `2ℤ` is in bijection with `3ℤ` although the indices
are `2` and `3`, so two subgroups in bijection need not have the same index (D is false).
-/

/-- For `c ≠ 0` the map `n ↦ c * n` into `cℤ` is bijective. -/
theorem mul_map_bijective (c : ℤ) (hc : c ≠ 0) :
    Function.Bijective
      (fun n : ℤ => (⟨c * n, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [mul_comm]⟩⟩ :
        ↥(AddSubgroup.zmultiples c))) := by
  constructor
  · intro a b h
    have h' : c * a = c * b := congrArg Subtype.val h
    exact mul_left_cancel₀ hc h'
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨n, Subtype.ext (by simpa [mul_comm] using hn)⟩

/-- `ℤ` is in bijection with `cℤ` for `c ≠ 0`. -/
theorem int_equiv_zmultiples (c : ℤ) (hc : c ≠ 0) :
    Nonempty (ℤ ≃ ↥(AddSubgroup.zmultiples c)) :=
  ⟨Equiv.ofBijective _ (mul_map_bijective c hc)⟩

/-- `2ℤ` is a proper subgroup of `ℤ`. -/
theorem two_zmultiples_ne_top : AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ := by
  intro h
  have : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := by rw [h]; trivial
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp this
  rw [zsmul_eq_mul] at hn
  omega

/-- Every coset of `2ℤ` is in bijection with `2ℤ`. -/
theorem coset_equiv (a : ℤ) :
    Nonempty (↥(a +ᵥ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)) ≃
      ↥(AddSubgroup.zmultiples (2 : ℤ))) := by
  have h : a +ᵥ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) =
      (fun x : ℤ => a + x) '' (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
    rw [← Set.image_vadd]; rfl
  rw [h]
  exact ⟨(Equiv.Set.image _ _ (add_right_injective a)).symm⟩

/-- `ℤ` is in bijection with `(ℤ/2ℤ) × 2ℤ`. -/
theorem int_equiv_quotient_prod :
    Nonempty (ℤ ≃ (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) × ↥(AddSubgroup.zmultiples (2 : ℤ))) :=
  ⟨AddSubgroup.addGroupEquivQuotientProdAddSubgroup⟩

/-- `2ℤ` and `3ℤ` are in bijection. -/
theorem two_equiv_three :
    Nonempty (↥(AddSubgroup.zmultiples (2 : ℤ)) ≃ ↥(AddSubgroup.zmultiples (3 : ℤ))) := by
  obtain ⟨e2⟩ := int_equiv_zmultiples 2 (by norm_num)
  obtain ⟨e3⟩ := int_equiv_zmultiples 3 (by norm_num)
  exact ⟨e2.symm.trans e3⟩

/-- Index of `2ℤ` is `2`. -/
theorem index_two : (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := by
  simp

/-- Index of `3ℤ` is `3`. -/
theorem index_three : (AddSubgroup.zmultiples (3 : ℤ)).index = 3 := by
  simp

/-- All parts of the check together. -/
theorem certificate :
    (Function.Bijective
      (fun n : ℤ => (⟨2 * n, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [mul_comm]⟩⟩ :
        ↥(AddSubgroup.zmultiples (2 : ℤ)))) ∧
      Nonempty (ℤ ≃ ↥(AddSubgroup.zmultiples (2 : ℤ))) ∧
      AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤) ∧
    (∀ a : ℤ, Nonempty (↥(a +ᵥ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)) ≃
      ↥(AddSubgroup.zmultiples (2 : ℤ)))) ∧
    Nonempty (ℤ ≃ (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) × ↥(AddSubgroup.zmultiples (2 : ℤ))) ∧
    (Nonempty (↥(AddSubgroup.zmultiples (2 : ℤ)) ≃ ↥(AddSubgroup.zmultiples (3 : ℤ))) ∧
      (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
      (AddSubgroup.zmultiples (3 : ℤ)).index = 3 ∧
      ¬ ∀ A B : AddSubgroup ℤ, Nonempty (↥A ≃ ↥B) → A.index = B.index) := by
  refine ⟨⟨mul_map_bijective 2 (by norm_num), int_equiv_zmultiples 2 (by norm_num),
    two_zmultiples_ne_top⟩, coset_equiv, int_equiv_quotient_prod,
    two_equiv_three, index_two, index_three, ?_⟩
  intro h
  have := h _ _ two_equiv_three
  rw [index_two, index_three] at this
  omega

end Arche.Developments.LagrangeEqualCosets.Check08
