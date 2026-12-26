import Mathlib
import Arche.Lessons.Next.C4Numeric.SmallPivot


namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Grid

open Arche.Lessons.Next.C4Numeric.Digits

lemma decade (e : ℤ) (x : ℝ) (lo : 100*(10:ℝ)^e ≤ x) (hi : x ≤ 1000*(10:ℝ)^e) :
    x ∈ Fl 10 3 ↔ ∃ k : ℤ, x = k*(10:ℝ)^e := by
  constructor
  · intro hx
    rcases grid (by decide : 2 ≤ 10) (by decide : 1 ≤ 3) e hx with h|h
    · norm_num at h
      exact ⟨100,by norm_num; linarith⟩
    · simpa using h
  · rintro ⟨k,rfl⟩
    have l : (100:ℝ) ≤ k := le_of_mul_le_mul_right lo (by positivity)
    have u : (k:ℝ) ≤ 1000 := le_of_mul_le_mul_right hi (by positivity)
    have kl : (100:ℤ) ≤ k := by exact_mod_cast l
    have ku : k ≤ 1000 := by exact_mod_cast u
    rcases ku.eq_or_lt with rfl|hs
    · apply mem3 100 (e+1) (by decide) (by decide)
      rw [zpow_add_one₀ (by norm_num : (10:ℝ) ≠ 0)]
      norm_num
      ring
    · apply mem3 k.toNat e (by omega) (by omega)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

theorem m3 :
    (∀ x ∈ Set.Icc (1:ℝ) 10, x ∈ Fl 10 3 ↔ ∃ k : ℤ, x = k*0.01) ∧
    (∀ x ∈ Set.Icc (1000:ℝ) 10000, x ∈ Fl 10 3 ↔ ∃ k : ℤ, x = k*10) := by
  constructor
  · rintro x ⟨l,u⟩
    simpa only [show (10:ℝ)^(-2:ℤ) = 0.01 by norm_num] using decade (-2) x (by norm_num; linarith) (by norm_num; linarith)
  · rintro x ⟨l,u⟩
    simpa using decade 1 x (by norm_num; linarith) (by norm_num; linarith)

theorem m4 :
    (2:ℝ)^59 ∈ Fl 2 53 ∧
    IsLeast {x ∈ Fl 2 53 | (2:ℝ)^59 < x} (2^59+128) ∧
    IsGreatest {x ∈ Fl 2 53 | x < (2:ℝ)^59} (2^59-64) := by
  refine ⟨Or.inr ⟨2^52,7,by norm_num,by norm_num,Or.inl (by norm_num)⟩,
    ⟨⟨Or.inr ⟨2^52+1,7,by norm_num,by norm_num,Or.inl (by norm_num)⟩,by norm_num⟩,?_⟩,
    ⟨⟨Or.inr ⟨2^53-1,6,by norm_num,by norm_num,Or.inl (by norm_num)⟩,by norm_num⟩,?_⟩⟩
  · rintro x ⟨hx,h⟩
    rcases grid (by decide : 2 ≤ 2) (by decide : 1 ≤ 53) 7 hx with l|⟨k,rfl⟩
    · norm_num at *; linarith
    · norm_num at h ⊢
      have hk : (2:ℤ)^52 < k := by exact_mod_cast (show (2:ℝ)^52 < k by linarith)
      have : (2:ℝ)^52+1 ≤ k := by exact_mod_cast hk
      linarith
  · rintro x ⟨hx,h⟩
    rcases grid (by decide : 2 ≤ 2) (by decide : 1 ≤ 53) 6 hx with l|⟨k,rfl⟩
    · norm_num at *; linarith
    · norm_num at h ⊢
      have hk : k < (2:ℤ)^53 := by exact_mod_cast (show (k:ℝ) < 2^53 by linarith)
      have : (k:ℝ)+1 ≤ 2^53 := by exact_mod_cast hk
      linarith

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Grid
