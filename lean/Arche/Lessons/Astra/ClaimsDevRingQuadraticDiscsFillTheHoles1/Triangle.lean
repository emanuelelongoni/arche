import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Triangle

/-- Points strictly closer to c than to z form a convex set.
The quadratic terms cancel in the difference of squared distances. -/
private lemma closer (c z : ℂ) :
    Convex ℝ {p : ℂ | dist c p ^ 2 < dist z p ^ 2} := by
  let f (p : ℂ) := dist z p ^ 2 - dist c p ^ 2
  intro p hp q hq a b ha hb hab
  have h : f (a • p + b • q) = a * f p + b * f q := by
    simp only [f,dist_eq_norm,norm_sub_sq_real,inner_add_right,real_inner_smul_right]
    linear_combination (‖c‖^2 - ‖z‖^2) * hab
  have u : 0 < f p := sub_pos.mpr hp
  have v : 0 < f q := sub_pos.mpr hq
  simp only [Set.mem_ofPred_eq]
  apply sub_pos.mp
  change 0 < f _
  rw [h]
  rcases ha.eq_or_lt with e|e
  · rw [← e] at hab ⊢
    simpa [show b = 1 by linarith] using v
  · exact add_pos_of_pos_of_nonneg (mul_pos e u) (mul_nonneg hb v.le)

theorem certificate (n : ℝ) (hn : 3 ≤ n) :
    let w : ℂ := ⟨1/2,Real.sqrt n / 2⟩
    let c : ℂ := ⟨1/2,(n-1)/(4*Real.sqrt n)⟩
    let r := (n+1)/(4*Real.sqrt n)
    let S : Set ℂ := {0,1,w}
    (∀ z ∈ convexHull ℝ S, ∃ p ∈ S, dist z p ≤ r) ∧
    c ∈ convexHull ℝ S ∧ ∀ p ∈ S, dist c p = r := by
  intro w c r S
  have h : 0 < n := by linarith
  have t : 0 < Real.sqrt n := Real.sqrt_pos.mpr h
  have hr : 0 < r := by unfold r; positivity
  have ht := Real.sq_sqrt h.le
  have same : ∀ p ∈ S, dist c p = r := by
    intro p hp
    apply (sq_eq_sq₀ dist_nonneg hr.le).mp
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    rcases hp with rfl|rfl|hwp
    · simp [c,r]
      field_simp
      nlinarith
    · simp [c,r]
      field_simp
      nlinarith
    · change p = w at hwp
      rw [hwp]
      simp [c,w,r]
      field_simp
      rw [ht]
      ring
  refine ⟨?_,?_,same⟩
  · intro z hz
    by_contra! far
    have sub : S ⊆ {p : ℂ | dist c p ^ 2 < dist z p ^ 2} := by
      intro p hp
      change dist c p ^ 2 < _
      rw [same p hp]
      exact pow_lt_pow_left₀ (far p hp) hr.le (by decide)
    have bad : dist c z ^ 2 < dist z z ^ 2 := convexHull_min sub (closer c z) hz
    rw [dist_self] at bad
    nlinarith [sq_nonneg (dist c z)]
  · have cv := convex_convexHull ℝ S
    have inc := subset_convexHull ℝ S
    have mid : (⟨1/2,0⟩ : ℂ) ∈ convexHull ℝ S := by
      have hm := cv (inc (show (0 : ℂ) ∈ S by simp [S])) (inc (show (1 : ℂ) ∈ S by simp [S]))
        (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
      suffices (⟨1/2,0⟩ : ℂ) = (1/2 : ℝ) • (0 : ℂ) + (1/2 : ℝ) • (1 : ℂ) by rw [this]; exact hm
      apply Complex.ext <;> simp
    let b := (n-1)/(2*n)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have ha : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith))
    have hc := cv mid (inc (show w ∈ S by simp [S])) ha hb (by ring)
    suffices c = (1-b) • (⟨1/2,0⟩ : ℂ) + b • w by rw [this]; exact hc
    apply Complex.ext <;> simp only [w,c,b,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_zero,zero_add]
    · ring
    · field_simp
      rw [ht]
      ring

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Triangle
