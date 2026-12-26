import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Factors
open Matrix Real
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev V := Fin 2 → ℝ

def len (x : V) := √(x 0 ^ 2 + x 1 ^ 2)
def stretches (A : Mat) := {r : ℝ | ∃ x, 0 < len x ∧ len (A *ᵥ x) / len x = r}
def gains (A : Mat) := {r : ℝ | ∃ x y b e : V, A *ᵥ x = b ∧ A *ᵥ y = b + e ∧
  0 < len b ∧ 0 < len e ∧ (len (y-x) / len x) / (len e / len b) = r}

def Sharp (A : Mat) (lo hi cond : ℝ) : Prop :=
  IsUnit A ∧ IsLeast (stretches A) lo ∧ IsGreatest (stretches A) hi ∧
    hi/lo = cond ∧ IsGreatest (gains A) cond

lemma ls (x : V) : len x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)

lemma lp {x : V} (hx : x ≠ 0) : 0 < len x := by
  unfold len
  have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (by ext i; fin_cases i <;> simp [h])
  rcases this with h|h <;> positivity

lemma sharp (A : Mat) (l u c : ℝ) (hl : 0 < l) (hu : 0 < u) (hc : u/l = c)
    (hd : A.det ≠ 0)
    (bounds : ∀ x : V, l^2 * len x ^ 2 ≤ len (A *ᵥ x)^2 ∧
      len (A *ᵥ x)^2 ≤ u^2 * len x ^ 2)
    (v w : V) (hv : 0 < len v) (hw : 0 < len w)
    (ev : len (A *ᵥ v)^2 = l^2 * len v^2)
    (ew : len (A *ᵥ w)^2 = u^2 * len w^2) :
    Sharp A l u c := by
  have nn (x : V) : 0 ≤ len x := Real.sqrt_nonneg _
  have lo (x : V) : l * len x ≤ len (A *ᵥ x) :=
    le_of_sq_le_sq (by rw [mul_pow]; exact (bounds x).1) (nn _)
  have hi (x : V) : len (A *ᵥ x) ≤ u * len x :=
    le_of_sq_le_sq (by rw [mul_pow]; exact (bounds x).2) (mul_nonneg hu.le (nn _))
  have low : len (A *ᵥ v) = l * len v :=
    (pow_left_inj₀ (nn _) (mul_nonneg hl.le hv.le) two_ne_zero).mp (by rw [ev, mul_pow])
  have high : len (A *ᵥ w) = u * len w :=
    (pow_left_inj₀ (nn _) (mul_nonneg hu.le hw.le) two_ne_zero).mp (by rw [ew, mul_pow])
  refine ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd),
    ⟨⟨v, hv, (div_eq_iff hv.ne').mpr low⟩, ?_⟩,
    ⟨⟨w, hw, (div_eq_iff hw.ne').mpr high⟩, ?_⟩, hc,
    ⟨⟨w, w+v, A *ᵥ w, A *ᵥ v, rfl, mulVec_add _ _ _,
       by rw [high]; positivity, by rw [low]; positivity, ?_⟩, ?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ hx).mpr (lo x)
  · rintro _ ⟨x,hx,rfl⟩
    exact (div_le_iff₀ hx).mpr (hi x)
  · rw [add_sub_cancel_left, low, high, ← hc]
    field_simp
  · rintro _ ⟨x,y,_,e,rfl,hy,hb,he,rfl⟩
    have hx : 0 < len x := lp (fun h => by simp [h, len] at hb)
    have lower := lo (y-x)
    rw [Matrix.mulVec_sub, hy, add_sub_cancel_left] at lower
    rw [← hc, div_le_iff₀ (div_pos he hb), div_le_iff₀ hx]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right lower hb.le,
      mul_le_mul_of_nonneg_left (hi x) he.le]

def diag (a b : ℝ) : Mat := !![a,0;0,b]
def rot (t : ℝ) : Mat := !![cos t,-sin t;sin t,cos t]
def B : Mat := !![2,1;1,2]

lemma diagonal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Sharp (diag a b) (min a b) (max a b) (max a b / min a b) := by
  have eq (x : V) : len (diag a b *ᵥ x)^2 = a^2 * x 0^2 + b^2 * x 1^2 := by
    simp [ls, diag, dotProduct, Fin.sum_univ_two, mul_pow]
  have bd (x : V) : (min a b)^2 * len x^2 ≤ len (diag a b *ᵥ x)^2 ∧
      len (diag a b *ᵥ x)^2 ≤ (max a b)^2 * len x^2 := by
    rw [eq, ls, mul_add, mul_add]
    constructor <;> gcongr <;> first | exact min_le_left a b | exact min_le_right a b | exact le_max_left a b | exact le_max_right a b
  have det : (diag a b).det ≠ 0 := by simp [diag, det_fin_two, ha.ne', hb.ne']
  rcases le_total a b with h|h
  · apply sharp _ _ _ _ (by positivity) (by positivity) rfl det bd ![1,0] ![0,1]
    all_goals first | rw [eq, ls]; simp [min_eq_left h, max_eq_right h] | norm_num [len]
  · apply sharp _ _ _ _ (by positivity) (by positivity) rfl det bd ![0,1] ![1,0]
    all_goals first | rw [eq, ls]; simp [min_eq_right h, max_eq_left h] | norm_num [len]

lemma rot_det (t : ℝ) : (rot t).det = 1 := by
  simp [rot, det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma rotation (t : ℝ) : Sharp (rot t) 1 1 1 := by
  have eq (x : V) : len (rot t *ᵥ x)^2 = len x^2 := by
    simp [ls, rot, dotProduct, Fin.sum_univ_two]
    linear_combination (x 0^2 + x 1^2) * Real.sin_sq_add_cos_sq t
  apply sharp _ _ _ _ zero_lt_one zero_lt_one (by norm_num) (by rw [rot_det]; norm_num)
    (by intro x; rw [eq]; simp) ![1,0] ![1,0]
  all_goals first | rw [eq]; simp | norm_num [len]

lemma symmetric : Sharp B 1 3 3 := by
  have bd (x : V) : 1^2 * len x^2 ≤ len (B *ᵥ x)^2 ∧ len (B *ᵥ x)^2 ≤ 3^2 * len x^2 := by
    simp [ls, B, dotProduct, Fin.sum_univ_two]
    constructor <;> nlinarith [sq_nonneg (x 0+x 1), sq_nonneg (x 0-x 1)]
  apply sharp _ _ _ _ zero_lt_one (by norm_num) (by norm_num)
    (by norm_num [B,det_fin_two]) bd ![1,-1] ![1,1]
  all_goals norm_num [len, B, Real.sq_sqrt, dotProduct, Fin.sum_univ_two]

theorem three_matrices :
    Sharp (diag 2 50) 2 50 25 ∧ Sharp (rot (30*π/180)) 1 1 1 ∧
    Sharp (diag 7 7) 7 7 1 ∧ Sharp B 1 3 3 ∧
    B *ᵥ ![1,1] = (3:ℝ) • ![1,1] ∧ B *ᵥ ![1,-1] = ![1,-1] ∧
    (![1,1] : V) ⬝ᵥ ![1,-1] = 0 := by
  refine ⟨?_, rotation _, ?_, symmetric, ?_, ?_, ?_⟩
  · convert diagonal 2 50 (by norm_num) (by norm_num) using 1 <;> norm_num [min_def,max_def]
  · convert diagonal 7 7 (by norm_num) (by norm_num) using 1 <;> norm_num
  · ext i
    fin_cases i <;> norm_num [B,dotProduct,Fin.sum_univ_two]
  · ext i
    fin_cases i <;> norm_num [B,dotProduct,Fin.sum_univ_two]
  · norm_num [dotProduct,Fin.sum_univ_two]

theorem which_is_hardest :
    Sharp (diag (1/1000000) (1/1000000)) (1/1000000) (1/1000000) 1 ∧
    Sharp (diag 1000 (1/1000)) (1/1000) 1000 (10^6) ∧
    Sharp (diag (1/10) (1/100)) (1/100) (1/10) 10 ∧
    Sharp (rot (π/180)) 1 1 1 ∧ (1:ℝ) < 10 ∧ (10:ℝ) < 10^6 ∧
    (diag (1/1000000) (1/1000000)).det = 1/10^12 ∧
    (diag 1000 (1/1000)).det = 1 ∧ (diag (1/10) (1/100)).det = 1/1000 ∧
    (rot (π/180)).det = 1 ∧ (1:ℝ)/10^12 < 1/1000 ∧ (1:ℝ)/1000 < 1 := by
  refine ⟨?_, ?_, ?_, rotation _, ?_⟩
  · convert diagonal (1/1000000) (1/1000000) (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert diagonal 1000 (1/1000) (by norm_num) (by norm_num) using 1 <;> norm_num [min_def,max_def]
  · convert diagonal (1/10) (1/100) (by norm_num) (by norm_num) using 1 <;> norm_num [min_def,max_def]
  · rw [rot_det]
    norm_num [diag,det_fin_two]

end
end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Factors
