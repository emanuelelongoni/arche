import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Images

open AddSubgroup Function

theorem only_images :
    StrictAnti (fun n : ℕ => zmultiples ((2 : ℚ)^n)) ∧
    (∀ f : ℚ →+ ℚ, (∀ x, f x = x * f 1) ∧
      (f.range = ⊥ ∨ f.range = ⊤) ∧
      (Injective f → f 1 ≠ 0 ∧ Surjective f)) ∧
    (∃ f : ℕ → ℕ, Injective f ∧ ¬ Surjective f) := by
  refine ⟨strictAnti_nat_of_succ_lt (fun n => ?_), ?_, Nat.succ, Nat.succ_injective, ?_⟩
  · rw [lt_iff_le_not_ge, zmultiples_le, zmultiples_le, mem_zmultiples_iff,
      mem_zmultiples_iff, pow_succ]
    refine ⟨⟨2, by simp [zsmul_eq_mul, mul_comm]⟩, ?_⟩
    rintro ⟨k,h⟩
    rw [zsmul_eq_mul] at h
    have hk : (k : ℚ) * 2 = 1 := by
      apply mul_right_cancel₀ (show (2:ℚ)^n ≠ 0 by positivity)
      linear_combination h
    have hi : k * 2 = 1 := by exact_mod_cast hk
    omega
  · intro f
    have rule (x : ℚ) : f x = x * f 1 := by simpa using map_rat_smul f x (1:ℚ)
    have onto (h : f 1 ≠ 0) : Surjective f :=
      fun y => ⟨y / f 1, by rw [rule, div_mul_cancel₀ _ h]⟩
    refine ⟨rule, ?_, fun hi => ?_⟩
    · by_cases h : f 1 = 0
      · left
        apply bot_unique
        rintro _ ⟨x,rfl⟩
        simp [rule x,h]
      · exact Or.inr (AddMonoidHom.range_eq_top.mpr (onto h))
    · have h : f 1 ≠ 0 := fun e => one_ne_zero (hi (e.trans (map_zero f).symm))
      exact ⟨h, onto h⟩
  · intro h
    obtain ⟨k,hk⟩ := h 0
    exact Nat.succ_ne_zero k hk

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Images
