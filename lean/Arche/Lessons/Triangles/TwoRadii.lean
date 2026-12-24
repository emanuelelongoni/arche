import Arche.Lessons.Triangles.EulerDistance

/-! `x.geo.triangles.two-radii.solution`: one is impossible, and one is not alone. -/

noncomputable section
namespace Arche.Lessons.Triangles.TwoRadii
open Complex ComplexConjugate Centres EulerDistance

/-- The sides `a b` and `a c` are perpendicular. -/
def RightAt (a b c : ℂ) : Prop := ((b - a) * conj (c - a)).re = 0

def RightAngled (a b c : ℂ) : Prop := RightAt a b c ∨ RightAt b c a ∨ RightAt c a b

variable {a b c o i : ℂ} {R r : ℝ}

/-- If the triangle has a right angle, the opposite side is a diameter of the circumcircle. -/
lemma diameter (T : Triangle a b c) (C : IsCircumcircle a b c o R) (h : RightAt a b c) :
    o = (b + c)/2 ∧ R = dist b c / 2 := by
  have hh : (b.re-a.re)*(c.re-a.re) + (b.im-a.im)*(c.im-a.im) = 0 := by
    unfold RightAt at h
    simp only [mul_re, conj_re, conj_im, sub_re, sub_im] at h
    linear_combination h
  have hd := dist_sq b c
  have n : ∀ z : ℂ, dist z ((b+c)/2) ^ 2 = (dist b c / 2)^2 → dist z ((b+c)/2) = dist b c / 2 :=
    fun z hz => (sq_eq_sq₀ dist_nonneg (by positivity)).1 hz
  refine C.unique T ⟨n _ ?_, n _ ?_, n _ ?_⟩ <;> rw [div_pow, hd, dist_sq] <;> simp
  · linear_combination hh
  · ring
  · ring

/-- A distance from a line, checked by its square. -/
lemma lineDist_of_sq {x y z : ℂ} (h : x ≠ y) (hr : 0 ≤ r)
    (e : det x y z ^ 2 = r^2 * dist x y ^ 2) : lineDist z x y = r := by
  have hd := dist_pos.2 h
  rw [lineDist_eq h, div_eq_iff hd.ne', ← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, e]
  ring

/-- Step 1: there is no triangle with `R = 3` and `r = 2`. -/
lemma step1 (T : Triangle a b c) (C : IsCircumcircle a b c o 3) (h : IsIncentre a b c i 2) :
    False := by
  obtain ⟨-, ja, -, -, -, ra, -, -, -, h2, -⟩ := four_centres T
  have := (euler_distance a b c o i ja 3 2 ra T C h ((h2 _ _).2 ⟨rfl, rfl⟩)).2.2.1
  norm_num at this

/-- Step 2 in the coordinates of the prose (and their mirror image, `σ = -1`): the right angle at
`0`, the other vertices `6` and `8i`, the incentre `2 + 2i`. -/
lemma step2_coord {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Triangle 0 6 (8*σ*I) ∧ IsIncentre 0 6 (8*σ*I) (2 + 2*σ*I) 2 ∧ RightAt 0 6 (8*σ*I) := by
  have h2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have T : Triangle 0 6 (8*σ*I) := by
    rw [triangle_iff]
    have : det 0 6 (8*σ*I) = 48*σ := by simp [det]; ring
    rw [this]; rcases hσ with rfl | rfl <;> norm_num
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [inside_iff T]
    simp only [det, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, re_ofNat, im_ofNat, zero_re, zero_im]
    refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> rw [pow_two, h2] <;> norm_num
  · apply lineDist_of_sq T.rot.ne (by norm_num)
    rw [dist_sq]; simp [det]; linear_combination 144 * h2
  · apply lineDist_of_sq T.rot.rot.ne (by norm_num)
    rw [dist_sq]; simp [det]; ring
  · apply lineDist_of_sq T.ne (by norm_num)
    rw [dist_sq]; simp [det]; linear_combination 144 * h2
  · simp [RightAt]

/-- Step 2, for every triangle with the sides 6, 8, 10. -/
lemma step2 (h1 : dist a b = 6) (h2 : dist a c = 8) (h3 : dist b c = 10) :
    Triangle a b c ∧ RightAt a b c ∧
      ∀ o i R r, IsCircumcircle a b c o R → IsIncentre a b c i r →
        R = 5 ∧ r = 2 ∧ dist o i = Real.sqrt 5 := by
  -- the coordinates
  obtain ⟨k, σ, hk, hσ, eb, ec⟩ : ∃ k : ℂ, ∃ σ : ℝ, ‖k‖ = 1 ∧ (σ = 1 ∨ σ = -1) ∧
      b = k * 6 + a ∧ c = k * (8*σ*I) + a := by
    have hba : b - a ≠ 0 := by
      intro h; rw [sub_eq_zero.1 h, dist_self] at h1; norm_num at h1
    set y := (c - a)/(b - a) with hy
    have hc : c - a = y * (b - a) := (div_mul_cancel₀ _ hba).symm
    have n0 : ‖b - a‖ = 6 := by rw [← dist_eq, dist_comm, h1]
    have n1 : ‖y‖ = 8/6 := by rw [hy, norm_div, n0, ← dist_eq, dist_comm, h2]
    have n2 : ‖y - 1‖ = 10/6 := by
      have : y - 1 = (c - b)/(b - a) := by rw [eq_div_iff hba]; linear_combination -hc
      rw [this, norm_div, n0, ← dist_eq, dist_comm, h3]
    have s1 := Complex.sq_norm y
    have s2 := Complex.sq_norm (y - 1)
    rw [n1, normSq_apply] at s1
    rw [n2, normSq_apply] at s2
    simp only [sub_re, sub_im, one_re, one_im] at s2
    have hre : y.re = 0 := by linarith
    have him : (y.im - 8/6) * (y.im + 8/6) = 0 := by rw [hre] at s1; linarith
    refine ⟨(b - a)/6, y.im * (6/8), by rw [norm_div, n0]; norm_num, ?_, by ring, ?_⟩
    · rcases mul_eq_zero.1 him with h | h
      · left; linarith
      · right; linarith
    · have : y = y.im * I := by apply Complex.ext <;> simp [hre]
      push_cast
      linear_combination hc + (b - a) * this
  have k0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨T, I2, RA⟩ := step2_coord hσ
  have T' := T.sim a k0
  have I' := I2.sim a k0 T
  rw [mul_zero, zero_add, ← eb, ← ec] at T' I'
  have RA' : RightAt a b c := by
    unfold RightAt at *
    rw [eb, ec, add_sub_cancel_right, add_sub_cancel_right, map_mul,
      show k * 6 * (conj k * conj (8*σ*I : ℂ)) = (normSq k : ℂ) * (6 * conj (8*σ*I : ℂ)) by
        rw [← mul_conj]; ring, re_ofReal_mul]
    rw [sub_zero, sub_zero] at RA
    rw [RA, mul_zero]
  refine ⟨T', RA', fun o i R r C J => ?_⟩
  have hR : R = 5 := by rw [(diameter T' C RA').2, h3]; norm_num
  have hr : r = 2 := by rw [(J.unique T' I').2, hk]; norm_num
  obtain ⟨-, ja, -, -, -, ra, -, -, -, h2, -⟩ := four_centres T'
  have E := (euler_distance a b c o i ja R r ra T' C J ((h2 _ _).2 ⟨rfl, rfl⟩)).1
  refine ⟨hR, hr, ?_⟩
  rw [← Real.sqrt_sq (dist_nonneg (x := o) (y := i)), E, hR, hr]; norm_num

/-- The number `d = √(16 + 4√5)` of step 3. -/
def d : ℝ := Real.sqrt (16 + 4 * Real.sqrt 5)

def A : ℂ := ⟨0, 5⟩
def B : ℂ := ⟨-d, Real.sqrt 5 - 2⟩
def C : ℂ := ⟨d, Real.sqrt 5 - 2⟩
def J : ℂ := ⟨0, Real.sqrt 5⟩

lemma s_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma d_pos : 0 < d := Real.sqrt_pos.2 (by positivity)
lemma d_sq : d ^ 2 = 16 + 4 * Real.sqrt 5 := Real.sq_sqrt (by positivity)

/-- Step 3: the isosceles triangle has the circumradius 5 and the inradius 2. -/
lemma step3 : Triangle A B C ∧ IsCircumcircle A B C 0 5 ∧ IsIncentre A B C J 2 ∧
    dist A B = dist A C := by
  have s2 := s_sq
  have s3 := s_lt
  have d0 := d_pos
  have d2 := d_sq
  have T : Triangle A B C := by
    rw [triangle_iff]
    have : det A B C = 2*d*(7 - Real.sqrt 5) := by simp [det, A, B, C]; ring
    rw [this]; have : 0 < 7 - Real.sqrt 5 := by linarith
    positivity
  have n : ∀ z : ℂ, z.re^2 + z.im^2 = 25 → dist z 0 = 5 := by
    intro z hz
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]; simp; linarith
  refine ⟨T, ⟨n _ ?_, n _ ?_, n _ ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [A]; norm_num
  · simp only [B]; linear_combination d2 + s2
  · simp only [C]; linear_combination d2 + s2
  · rw [inside_iff T]
    have e0 : det A B C = 2*d*(7 - Real.sqrt 5) := by simp [det, A, B, C]; ring
    have e1 : det B C J = 4*d := by simp [det, J, B, C]; ring
    have e2 : det C A J = d*(5 - Real.sqrt 5) := by simp [det, A, J, C]; ring
    have e3 : det A B J = d*(5 - Real.sqrt 5) := by simp [det, A, B, J]; ring
    have : 0 < 7 - Real.sqrt 5 := by linarith
    have : 0 < 5 - Real.sqrt 5 := by linarith
    rw [e0, e1, e2, e3]
    exact ⟨by positivity, by positivity, by positivity⟩
  · apply lineDist_of_sq T.rot.ne (by norm_num)
    rw [dist_sq]; simp [det, B, C, J]; ring
  · -- `d² (5-√5)² = 4 (70 - 10√5)`
    apply lineDist_of_sq T.rot.rot.ne (by norm_num)
    rw [dist_sq]; simp only [det, A, C, J, sub_re, sub_im]
    linear_combination ((5 - Real.sqrt 5)^2 - 4) * d2 + (4 * Real.sqrt 5 - 28) * s2
  · apply lineDist_of_sq T.ne (by norm_num)
    rw [dist_sq]; simp only [det, A, B, J, sub_re, sub_im]
    linear_combination ((5 - Real.sqrt 5)^2 - 4) * d2 + (4 * Real.sqrt 5 - 28) * s2
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]; simp [A, B, C]

/-- Step 4: this triangle has no right angle, because `0` is not the midpoint of a side. -/
lemma step4 : ¬ RightAngled A B C := by
  obtain ⟨T, K, -⟩ := step3
  have d0 := d_pos
  rintro (h | h | h)
  · have := congrArg Complex.im (diameter T K h).1
    simp [B, C] at this
    nlinarith [s_sq]
  · have := congrArg Complex.re (diameter T.rot K.rot h).1
    simp [A, C] at this
    linarith
  · have := congrArg Complex.re (diameter T.rot.rot K.rot.rot h).1
    simp [A, B] at this
    linarith

/-- `x.geo.triangles.two-radii.solution`: (a) no; (b) `√5`; (c) no. -/
theorem two_radii :
    (¬ ∃ a b c o i, Triangle a b c ∧ IsCircumcircle a b c o 3 ∧ IsIncentre a b c i 2) ∧
    (∀ a b c : ℂ, dist a b = 6 → dist a c = 8 → dist b c = 10 →
      Triangle a b c ∧ RightAt a b c ∧
      ∀ o i R r, IsCircumcircle a b c o R → IsIncentre a b c i r →
        R = 5 ∧ r = 2 ∧ dist o i = Real.sqrt 5) ∧
    (Triangle A B C ∧ IsCircumcircle A B C 0 5 ∧ IsIncentre A B C J 2 ∧ dist A B = dist A C ∧
      ¬ RightAngled A B C) ∧
    ¬ ∀ a b c o i, Triangle a b c → IsCircumcircle a b c o 5 → IsIncentre a b c i 2 →
      RightAngled a b c := by
  obtain ⟨T, K, L, iso⟩ := step3
  exact ⟨fun ⟨_, _, _, _, _, t, k, l⟩ => step1 t k l, fun a b c h1 h2 h3 => step2 h1 h2 h3,
    ⟨T, K, L, iso, step4⟩, fun h => step4 (h _ _ _ _ _ T K L)⟩

end Arche.Lessons.Triangles.TwoRadii
