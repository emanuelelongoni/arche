import Mathlib.GroupTheory.Exponent

set_option autoImplicit false

namespace Arche.Developments.TimesT.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.annihilate.module.times-t`, stated in the opening.
-/

/-- The claim `m1`, for every finite abelian group. The number `m` runs through all integers. -/
theorem certificate {A : Type*} [AddCommGroup A] [Finite A] :
    -- every element has a smallest `n ≥ 1` with `n x = 0`, and `m x = 0` exactly if `n` divides `m`
    (∀ x : A, ∃ n : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ k • x = 0} n ∧
      ∀ m : ℤ, m • x = 0 ↔ (n : ℤ) ∣ m) ∧
    -- some element `x` is such that every `m` with `m x = 0` sends all elements to 0
    ∃ x : A, ∀ m : ℤ, m • x = 0 → ∀ y : A, m • y = 0 := by
  refine ⟨fun x => ⟨addOrderOf x, ⟨⟨addOrderOf_pos x, addOrderOf_nsmul_eq_zero x⟩, ?_⟩,
    fun m => addOrderOf_dvd_iff_zsmul_eq_zero.symm⟩, ?_⟩
  · rintro k ⟨hk, hkx⟩
    exact addOrderOf_le_of_nsmul_eq_zero hk hkx
  · obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
      (AddMonoid.ExponentExists.of_finite (G := A))
    refine ⟨x, fun m hm y => ?_⟩
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero] at hm ⊢
    rw [hx] at hm
    exact (Int.natCast_dvd_natCast.2 (AddMonoid.addOrder_dvd_exponent y)).trans hm

end Arche.Developments.TimesT.Claim1
