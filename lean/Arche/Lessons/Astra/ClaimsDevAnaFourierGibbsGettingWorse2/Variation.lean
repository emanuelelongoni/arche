import Arche.Lessons.FourierPointwise.Jordan

open Set Real
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Variation

private lemma cut (f : ℝ → ℝ) {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    eVariationOn f (Icc a c) = eVariationOn f (Icc a b) + eVariationOn f (Icc b c) := by
  simpa using (eVariationOn.Icc_add_Icc f h k (mem_univ b)).symm

private lemma up {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f b - f a) := by
  simpa using hf.eVariationOn_eq (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)

private lemma down {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f a - f b) := by
  have he : eVariationOn f (Icc a b) = eVariationOn (fun t => -f t) (Icc a b) := by
    simp only [eVariationOn, edist_neg_neg]
  rw [he, up h (fun _ hx _ hy hxy => neg_le_neg (hf hx hy hxy)), neg_sub_neg]

private lemma wave : eVariationOn (fun x => sin (2*π*x)) (Icc 0 1) = 4 := by
  let f := fun x => sin (2*π*x)
  have inc : MonotoneOn f (Icc 0 (1/4)) := by
    rintro x ⟨hx, _⟩ y ⟨_, hy⟩ h
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos])
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have dec : AntitoneOn f (Icc (1/4) (3/4)) := by
    rintro x ⟨hx, _⟩ y ⟨_, hy⟩ h
    unfold f
    rw [← sin_pi_sub (2*π*x), ← sin_pi_sub (2*π*y)]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith [pi_pos]
  have inc' : MonotoneOn f (Icc (3/4) 1) := by
    rintro x ⟨hx, _⟩ y ⟨_, hy⟩ h
    unfold f
    rw [← sin_sub_two_pi (2*π*x), ← sin_sub_two_pi (2*π*y)]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith [pi_pos]
  have h1 : f (1/4) = 1 := by unfold f; rw [show 2*π*(1/4) = π/2 by ring, sin_pi_div_two]
  have h2 : f (3/4) = -1 := by
    unfold f
    rw [show 2*π*(3/4) = 2*π - π/2 by ring, sin_two_pi_sub, sin_pi_div_two]
  change eVariationOn f _ = _
  rw [cut f (b := 1/4) (by norm_num) (by norm_num), cut f (a := 1/4) (b := 3/4)
    (by norm_num) (by norm_num), up (by norm_num) inc, down (by norm_num) dec,
    up (by norm_num) inc', h1, h2, show f 0 = 0 by simp [f], show f 1 = 0 by simp [f]]
  norm_num

theorem total_way :
    eVariationOn (fun x => sin (2*π*x)) (Icc 0 1) = 4 ∧
    eVariationOn (fun x : ℝ => x^2-x) (Icc 0 1) = ENNReal.ofReal (1/2) ∧
    eVariationOn (fun x : ℝ => x^10) (Icc 0 1) = 1 := by
  refine ⟨wave, ?_, ?_⟩
  · have l : AntitoneOn (fun x : ℝ => x^2-x) (Icc 0 (1/2)) := by
      rintro x ⟨_, hx⟩ y ⟨_, hy⟩ h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-y by linarith)]
    have r : MonotoneOn (fun x : ℝ => x^2-x) (Icc (1/2) 1) := by
      rintro x ⟨hx, _⟩ y ⟨hy, _⟩ h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y-1 by linarith)]
    rw [cut _ (b := 1/2) (by norm_num) (by norm_num), down (by norm_num) l, up (by norm_num) r,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · rw [up zero_le_one (fun _ hx _ _ h => pow_le_pow_left₀ hx.1 h _)]
    norm_num
