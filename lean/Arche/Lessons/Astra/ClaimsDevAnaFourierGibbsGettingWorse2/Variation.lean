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

private def seg := Icc (-1/2 : ℝ) (1/2)
private def x (n : ℕ) : ℝ := 1 / (π/2 + (n+1 : ℕ)*π)
private def swing (t : ℝ) := t * sin (1/t)

private lemma xpos (n : ℕ) : 0 < x n := by unfold x; positivity

private lemma anti : Antitone x := by
  intro n m h
  unfold x
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ h)) pi_pos.le))

private lemma mem (n : ℕ) : x n ∈ seg := by
  refine ⟨by linarith [xpos n], (anti (Nat.zero_le n)).trans ?_⟩
  unfold x
  norm_num
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  linarith [pi_gt_three]

private lemma peak (n : ℕ) : swing (x n) = (-1 : ℝ)^(n+1) * x n := by
  rw [swing, show 1 / x n = π/2 + (n+1 : ℕ)*π by simp [x],
    sin_add_nat_mul_pi, sin_pi_div_two, mul_one, mul_comm]

private lemma height (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ 2*π * |swing (x n) - swing (x (n+1))| := by
  have eq : swing (x n) - swing (x (n+1)) =
      (-1 : ℝ)^(n+1) * (x n + x (n+1)) := by
    rw [peak, peak, pow_succ _ (n+1)]
    ring
  rw [eq, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (add_pos (xpos _) (xpos _))]
  calc
    _ ≤ 2*π * x n := by
      unfold x
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      push_cast
      nlinarith [pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (xpos _).le

private lemma drops (v : ℝ → ℝ) (hv : MonotoneOn v seg) :
    Summable (fun k => v (x k) - v (x (k+1))) := by
  refine summable_of_sum_range_le (c := v (x 0) - v (-1/2))
    (fun k => sub_nonneg.mpr (hv (mem _) (mem _) (anti (Nat.le_succ k)))) ?_
  intro m
  rw [Finset.sum_range_sub' (fun k => v (x k))]
  exact sub_le_sub_left (hv ⟨le_rfl, by norm_num⟩ (mem m) (mem m).1) _

private lemma unbounded : ¬ BoundedVariationOn swing seg := by
  intro h
  obtain ⟨v, w, hv, hw, he⟩ := Arche.Lessons.FourierPointwise.Jordan.split (by norm_num) h
  have hd : Summable (fun k => swing (x k) - swing (x (k+1))) := by
    refine ((drops v hv).sub (drops w hw)).congr ?_
    intro k
    rw [he, he]
    ring
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hd.norm.mul_left (2*π))
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs] using height k

private lemma smoothBound : LipschitzOnWith 2 (fun t => t^2 * sin (1/t)) seg := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have small (t : ℝ) (ht : t ∈ seg) : |swing t| ≤ 1/2 := by
    rw [swing, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  have h : |a*b*(sin (1/a) - sin (1/b))| ≤ |a-b| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (abs_nonneg _)).trans ?_
    rw [← abs_mul]
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    rw [show a*b*(1/a-1/b) = b-a by field_simp, abs_sub_comm]
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have he : a^2 * sin (1/a) - b^2 * sin (1/b) =
      (a-b)*(swing a + swing b) + a*b*(sin (1/a)-sin (1/b)) := by unfold swing; ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have ht : |swing a + swing b| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith [small a ha, small b hb])
  linarith [mul_le_of_le_one_right (abs_nonneg (a-b)) ht]

theorem which_have_bounded_variation :
    BoundedVariationOn (fun t => √|t|) (Icc (-1/2 : ℝ) (1/2)) ∧
    ¬ BoundedVariationOn (fun t => t * sin (1/t)) (Icc (-1/2 : ℝ) (1/2)) ∧
    BoundedVariationOn (fun t => t^2 * sin (1/t)) (Icc (-1/2 : ℝ) (1/2)) ∧
    ¬ BoundedVariationOn (fun t => sin (1/t)) (Icc (-1/2 : ℝ) (1/2)) := by
  refine ⟨?_, unbounded, smoothBound.comp_boundedVariationOn (fun _ h => h)
    (BoundedVariationOn.id_Icc _ _), fun h => unbounded ((BoundedVariationOn.id_Icc _ _).mul h)⟩
  have l : AntitoneOn (fun t => √|t|) (Icc (-1/2 : ℝ) 0) := by
    intro a ha b hb h
    dsimp
    rw [abs_of_nonpos ha.2, abs_of_nonpos hb.2]
    exact Real.sqrt_le_sqrt (neg_le_neg h)
  have r : MonotoneOn (fun t => √|t|) (Icc (0 : ℝ) (1/2)) := by
    intro a ha b hb h
    dsimp
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    exact Real.sqrt_le_sqrt h
  rw [BoundedVariationOn, cut _ (b := 0) (by norm_num) (by norm_num),
    down (by norm_num) l, up (by norm_num) r]
  finiteness

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Variation
