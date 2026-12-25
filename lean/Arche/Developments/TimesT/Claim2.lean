import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Developments.TimesT.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.annihilate.module.times-t`, stated in the sections "One
generator" and "The dictionary".
-/

/-- The claim `m2`, for every abelian group `A`. -/
theorem certificate {A : Type*} [AddCommGroup A] :
    -- the multiples of an element of order `n ≥ 1` are a copy of `ℤ/n`, with `m x` going to `m`
    (∀ (x : A) (n : ℕ), IsLeast {k : ℕ | 1 ≤ k ∧ k • x = 0} n →
      ∃ e : AddSubgroup.zmultiples x ≃+ ZMod n,
        ∀ m : ℤ, e ⟨m • x, AddSubgroup.zsmul_mem_zmultiples x m⟩ = m) ∧
    -- in a finite group the smallest `n ≥ 1` that sends all elements to 0 exists, and it divides
    -- the number of elements
    (Finite A → ∃ n : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : A, k • x = 0} n ∧ n ∣ Nat.card A) ∧
    -- finite means: finitely generated, and one `n ≥ 1` sends all elements to 0
    (Finite A ↔ AddGroup.FG A ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ x : A, n • x = 0) := by
  refine ⟨fun x n hn => ?_, fun _ => ?_, fun _ => ⟨inferInstance, ?_⟩, ?_⟩
  · have hord : addOrderOf x = n :=
      le_antisymm (addOrderOf_le_of_nsmul_eq_zero hn.1.1 hn.1.2)
        (hn.2 ⟨addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn.1.1, hn.1.2⟩),
          addOrderOf_nsmul_eq_zero x⟩)
    let g : AddSubgroup.zmultiples x := ⟨x, AddSubgroup.mem_zmultiples x⟩
    have hg : ∀ y, y ∈ AddSubgroup.zmultiples g := by
      rintro ⟨_, k, rfl⟩
      exact ⟨k, Subtype.ext rfl⟩
    have hcard : Nat.card (AddSubgroup.zmultiples x) = n := by rw [Nat.card_zmultiples, hord]
    refine ⟨(zmodAddEquivOfGenerator hg hcard).symm, fun m => ?_⟩
    exact zmodAddEquivOfGenerator_symm_apply_zsmul hg hcard m
  · refine ⟨AddMonoid.exponent A, ⟨⟨?_, AddMonoid.exponent_nsmul_eq_zero⟩, ?_⟩,
      AddGroup.exponent_dvd_nat_card⟩
    · exact Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
    · rintro k ⟨hk, h⟩
      exact AddMonoid.exponent_min' k hk h
  · exact ⟨Nat.card A, Nat.card_pos, fun x => card_nsmul_eq_zero'⟩
  · rintro ⟨hfg, n, hn, h⟩
    exact AddCommGroup.finite_of_fg_isAddTorsion A fun x =>
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h x⟩

end Arche.Developments.TimesT.Claim2
