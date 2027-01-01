import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevSetNumbersUniqueThreeBooks1.Squares

theorem compare (a b c d : ℚ)
    (h : (a:ℝ)+(b:ℝ)*Real.sqrt 2 = (c:ℝ)+(d:ℝ)*Real.sqrt 2) :
    a=c ∧ b=d := by
  have hb : b = d := by
    by_contra hne
    apply irrational_sqrt_two
    refine ⟨(c-a)/(b-d), ?_⟩
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast hne : (b:ℝ) ≠ (d:ℝ)))).mpr
    linarith
  rw [hb] at h
  exact ⟨by exact_mod_cast add_right_cancel h, hb⟩



theorem integral (r : ℚ) (z : ℤ) (h : 2 * r^2 = (z : ℚ)) : ∃ k : ℤ, r = (k : ℚ) := by
  have he : r^2 = (z : ℚ) * (1/2) := by linarith
  have hd : r.den^2 ∣ 2 := by
    rw [← Rat.den_pow, he]
    simpa using Rat.mul_den_dvd (z : ℚ) (1/2)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp := r.den_pos
  have ho : r.den = 1 := by nlinarith
  exact ⟨r.num, (Rat.intCast_num_of_den_eq_one ho).symm⟩


open Real

lemma nz (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (a:ℝ) + (b:ℝ)*√2 ≠ 0 := by
  intro he
  obtain ⟨ha,hb⟩ := compare (a:ℚ) (b:ℚ) 0 0 (by simpa using he)
  norm_cast at ha hb
  simp [ha,hb] at h

lemma splitSquare (a b : ℤ) (c d : ℚ)
    (h : (a:ℝ) + (b:ℝ)*√2 = ((c:ℝ)+(d:ℝ)*√2)^2) :
    (a:ℚ) = c^2+2*d^2 ∧ (b:ℚ) = 2*c*d := by
  apply compare
  push_cast
  rw [h]
  linear_combination (d:ℝ)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem roots (a b : ℤ) (c d : ℚ) (hne : a ≠ 0 ∨ b ≠ 0)
    (h : (a:ℝ) + (b:ℝ)*√2 = ((c:ℝ)+(d:ℝ)*√2)^2) :
    (∃ i : ℤ, c = (i:ℚ)) ∧ (∃ j : ℤ, d = (j:ℚ)) ∧
    0 < (a:ℝ)+(b:ℝ)*√2 ∧ 0 < (a:ℝ)-(b:ℝ)*√2 := by
  obtain ⟨ha,hb⟩ := splitSquare a b c d h
  have norm : 2*(c^2-2*d^2)^2 = ((2*(a^2-2*b^2) : ℤ):ℚ) := by
    push_cast
    rw [ha,hb]
    ring
  obtain ⟨k,hk⟩ := integral _ _ norm
  obtain ⟨i,hi⟩ := integral c (a+k) (by push_cast; linarith)
  obtain ⟨j,hj⟩ := integral d (a-i^2) (by push_cast; rw [ha,hi]; ring)
  refine ⟨⟨i,hi⟩,⟨j,hj⟩, lt_of_le_of_ne ?_ (nz a b hne).symm, ?_⟩
  · rw [h]
    positivity
  have ne := nz a (-b) (by simpa using hne)
  push_cast at ne
  rw [neg_mul, ← sub_eq_add_neg] at ne
  refine lt_of_le_of_ne ?_ ne.symm
  have e : (b:ℝ) = 2*(c:ℝ)*d := by exact_mod_cast hb
  have hc : (a:ℝ)-(b:ℝ)*√2 = ((c:ℝ)-(d:ℝ)*√2)^2 := by
    rw [e] at h ⊢
    linear_combination h
  rw [hc]
  positivity

theorem certificate :
    (∀ (a b : ℤ) (c d : ℚ), (a ≠ 0 ∨ b ≠ 0) →
      (a:ℝ)+(b:ℝ)*√2 = ((c:ℝ)+(d:ℝ)*√2)^2 →
      (∃ i : ℤ, c = (i:ℚ)) ∧ (∃ j : ℤ, d = (j:ℚ)) ∧
      0 < (a:ℝ)+(b:ℝ)*√2 ∧ 0 < (a:ℝ)-(b:ℝ)*√2) ∧
    0 < 3+√2 ∧ 0 < 3-√2 ∧ ¬ ∃ c d : ℚ, 3+√2 = ((c:ℝ)+(d:ℝ)*√2)^2 := by
  refine ⟨roots, by positivity, by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)], ?_⟩
  rintro ⟨c,d,h⟩
  have e : ((3:ℤ):ℝ) + ((1:ℤ):ℝ)*√2 = ((c:ℝ)+(d:ℝ)*√2)^2 := by simpa using h
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,_⟩ := roots 3 1 c d (by norm_num) e
  have hb := (splitSquare 3 1 i j e).2
  have hi : (1:ℤ) = 2*i*j := by exact_mod_cast hb
  rw [mul_assoc] at hi
  omega

end Arche.Lessons.Astra.ClaimsDevSetNumbersUniqueThreeBooks1.Squares
