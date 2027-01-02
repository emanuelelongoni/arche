import Mathlib

open Complex Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Ideals

noncomputable section

def coord (a b : ℤ) : ℂ := (a : ℂ) + (b : ℂ)*(I * (Real.sqrt 5 : ℝ))

def ring5 : Set ℂ := {z | ∃ a b : ℤ, coord a b = z}

def ideal5 : Set ℂ := {z | ∃ x ∈ ring5, ∃ y ∈ ring5, 2*x + (1 + coord 0 1)*y = z}

private theorem ncoord (a b : ℤ) : normSq (coord a b) = ((a^2 + 5*b^2 : ℤ) : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  simp only [coord, normSq_apply, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im,
    I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
    one_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  linear_combination (b : ℝ)^2 * h

private theorem ideal_parity {z : ℂ} (hz : z ∈ ideal5) :
    ∃ a b : ℤ, coord a b = z ∧ Even (a+b) := by
  rcases hz with ⟨x, ⟨a,b,rfl⟩, y, ⟨c,d,rfl⟩, rfl⟩
  refine ⟨2*a+c-5*d, 2*b+c+d, ?_, ?_⟩
  · have hs : (I*(Real.sqrt 5 : ℝ))^2 = (-5 : ℂ) := by
      rw [mul_pow, pow_two I, I_mul_I, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    unfold coord
    push_cast
    linear_combination -(d : ℂ)*hs
  · refine ⟨a+b+c-2*d, ?_⟩
    ring

theorem no_number_outside :
    ¬ ∃ α : ℂ, ideal5 = (fun r : ℂ => α*r) '' ring5 := by
  rintro ⟨α, hα⟩
  have h1 : (1 : ℂ) ∈ ring5 := ⟨1, 0, by simp [coord]⟩
  have h0 : (0 : ℂ) ∈ ring5 := ⟨0, 0, by simp [coord]⟩
  have hαI : α ∈ ideal5 := hα ▸ ⟨1, h1, mul_one _⟩
  obtain ⟨a,b,ha,hpar⟩ := ideal_parity hαI
  have h2 : (2 : ℂ) ∈ ideal5 := ⟨1,h1,0,h0,by simp⟩
  have hδ : 1 + coord 0 1 ∈ ideal5 := ⟨0,h0,1,h1,by simp⟩
  rw [hα] at h2 hδ
  rcases h2 with ⟨_,⟨c,d,rfl⟩,h2⟩
  rcases hδ with ⟨_,⟨u,v,rfl⟩,hδ⟩
  have hnorm2 := congrArg normSq h2
  have hnormδ := congrArg normSq hδ
  rw [← ha, normSq_mul, ncoord, ncoord] at hnorm2
  rw [← ha, normSq_mul, ncoord, ncoord, show 1+coord 0 1 = coord 1 1 by simp [coord], ncoord] at hnormδ
  have h₂ : (a^2+5*b^2)*(c^2+5*d^2) = 4 := by
    rw [← Int.cast_mul, show normSq (2 : ℂ) = 4 by norm_num [normSq_apply]] at hnorm2
    exact_mod_cast hnorm2
  have h₆ : (a^2+5*b^2)*(u^2+5*v^2) = 6 := by exact_mod_cast (show
    (((a^2+5*b^2)*(u^2+5*v^2) : ℤ) : ℝ) = 6 by push_cast; norm_num at hnormδ ⊢; exact hnormδ)
  have hn : 0 < a^2+5*b^2 := by
    have hz : a^2+5*b^2 ≠ 0 := by intro hz; rw [hz, zero_mul] at h₂; norm_num at h₂
    exact lt_of_le_of_ne (by positivity) hz.symm
  have hdvd : a^2+5*b^2 ∣ 2 := by
    have hh := dvd_sub (show a^2+5*b^2 ∣ 6 from ⟨_,h₆.symm⟩)
      (show a^2+5*b^2 ∣ 4 from ⟨_,h₂.symm⟩)
    exact hh
  have hb : b = 0 := by
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hdvd
    by_contra hb
    have hh : 1 ≤ b^2 := by
      rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    nlinarith
  subst b
  simp at hpar hn hdvd
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hdvd
  have ha' : a = 1 ∨ a = -1 := by
    have hl : -1 ≤ a := by
      by_contra! h
      have hh : (2 : ℤ) ≤ -a := by omega
      nlinarith [pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) hh 2]
    have hu : a ≤ 1 := by
      by_contra! h
      have hh : (2 : ℤ) ≤ a := by omega
      nlinarith [pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) hh 2]
    have hne : a ≠ 0 := by rintro rfl; norm_num at hn
    omega
  rcases ha' with rfl | rfl <;> norm_num at hpar

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Ideals
