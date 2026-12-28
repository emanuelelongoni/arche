import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

open Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Hilbert

/-- Coordinate i has the positive label i+1. -/
abbrev H := lp (fun _ : ℕ => ℝ) 2

lemma product_bound (x y : H) (i : ℕ) : ‖x i * y i‖ ≤ ‖(‖x‖ • y) i‖ := by
  simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x i) (norm_nonneg _)

def B : H →L[ℝ] H →L[ℝ] H :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun x y : H => (⟨fun i => x i * y i, (lp.memℓp (‖x‖ • y)).mono' (product_bound x y)⟩ : H))
    (by intros; ext i; simp [add_mul]) (by intros; ext i; simp [mul_assoc])
    (by intros; ext i; simp [mul_add]) (by intros; ext i; simp [mul_left_comm]))
    1 fun x y => by
      rw [one_mul,← norm_norm x,← norm_smul]
      exact lp.norm_mono (by norm_num) (product_bound x y)

lemma diag_bound (x : H) (i : ℕ) : ‖x i / ((i:ℝ)+1)‖ ≤ ‖x i‖ := by
  rw [norm_div,Real.norm_eq_abs ((i:ℝ)+1),abs_of_pos (by positivity)]
  exact div_le_self (norm_nonneg _) (by simp)

def D : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => x i / ((i:ℝ)+1), (lp.memℓp x).mono' (diag_bound x)⟩
      map_add' := by intros; ext i; simp [add_div]
      map_smul' := by intros; ext i; simp [mul_div_assoc] }
    1 fun x => by rw [one_mul]; exact lp.norm_mono (by norm_num) (diag_bound x)

def f (x : H) := inner ℝ x (D x - B x x)

lemma series (x : H) : HasSum (fun i : ℕ => (x i)^2 / ((i:ℝ)+1) - (x i)^3) (f x) := by
  apply (lp.hasSum_inner (𝕜 := ℝ) x (D x - B x x)).congr_fun
  intro i
  symm
  change inner ℝ (x i) (x i / ((i:ℝ)+1) - x i * x i) = _
  rw [Real.inner_apply]
  ring

lemma smooth : ContDiff ℝ 2 f := by exact contDiff_id.inner ℝ (by fun_prop : ContDiff ℝ 2 (fun x => D x - B x x))

lemma line (h : H) (t : ℝ) : f (t • h) =
    t^2 * inner ℝ h (D h) - t^3 * inner ℝ h (B h h) := by
  simp only [f,map_smul,smul_apply,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

lemma path (h : H) (t : ℝ) : HasDerivAt (fun s : ℝ => s • h) h t := by
  simpa using (hasDerivAt_id' t).smul_const h

lemma first (h : H) (t : ℝ) : fderiv ℝ f (t • h) h =
    2*t * inner ℝ h (D h) - 3*t^2 * inner ℝ h (B h h) := by
  have d := ((smooth.differentiable (by norm_num) (t • h)).hasFDerivAt.comp_hasDerivAt t (path h t))
  simp only [Function.comp_def,line] at d
  apply d.unique
  simpa using! ((hasDerivAt_pow 2 t).mul_const (inner ℝ h (D h))).sub
    ((hasDerivAt_pow 3 t).mul_const (inner ℝ h (B h h)))

lemma df : Differentiable ℝ (fderiv ℝ f) :=
  (smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

def Q (h : H) := fderiv ℝ (fderiv ℝ f) 0 h h

set_option maxHeartbeats 700000 in
lemma second (h : H) : Q h = 2 * inner ℝ h (D h) := by
  have d := ((df ((0:ℝ) • h)).hasFDerivAt.comp_hasDerivAt 0 (path h 0)).clm_apply
    (hasDerivAt_const (0:ℝ) h)
  simp only [Function.comp_apply,first,zero_smul,map_zero,add_zero] at d
  apply d.unique
  simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (inner ℝ h (D h))).sub
    (((hasDerivAt_pow 2 (0:ℝ)).const_mul 3).mul_const (inner ℝ h (B h h)))

lemma quad (h : H) : HasSum (fun i : ℕ => 2*(h i)^2/((i:ℝ)+1)) (Q h) := by
  rw [second]
  apply ((lp.hasSum_inner (𝕜 := ℝ) h (D h)).mul_left 2).congr_fun
  intro i
  change _ = 2 * inner ℝ (h i) (h i / ((i:ℝ)+1))
  rw [Real.inner_apply]
  ring

lemma positive (h : H) (hh : h ≠ 0) : 0 < Q h := by
  obtain ⟨i,hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra! he
    exact hh (by ext i; exact he i)
  rw [← (quad h).tsum_eq]
  exact (quad h).summable.tsum_pos (fun i => by positivity) i (by positivity)

def e (i : ℕ) : H := lp.single 2 i 1

lemma unit (i : ℕ) : ‖e i‖ = 1 := by
  rw [e,lp.norm_single (by norm_num),norm_one]

lemma along (i : ℕ) (t : ℝ) : f (t • e i) = t^2 / ((i:ℝ)+1) - t^3 := by
  rw [line]
  unfold e
  rw [lp.inner_single_left,lp.inner_single_left]
  change t^2 * inner ℝ (1:ℝ) (e i i / ((i:ℝ)+1)) - t^3 * inner ℝ (1:ℝ) (e i i * e i i) = _
  simp [e]
  ring

def v (i : ℕ) := (2 / ((i:ℝ)+1)) • e i

lemma below (i : ℕ) : f (v i) = -4 / ((i:ℝ)+1)^3 := by
  rw [v,along]
  field_simp
  ring

lemma approach : Tendsto v atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have pos (i : ℕ) : 0 < (2:ℝ) / (i+1) := by positivity
  simp only [v,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos (pos _)]
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

lemma noMin : ¬ IsLocalMin f 0 := by
  intro hm
  obtain ⟨i,hi⟩ := (approach.eventually hm).exists
  change f 0 ≤ f (v i) at hi
  rw [below,show f 0 = 0 by simp [f]] at hi
  exact hi.not_gt (div_neg_of_neg_of_pos (by norm_num) (by positivity))

theorem certificate :
    (∀ x : H, HasSum (fun i : ℕ => (x i)^2/((i:ℝ)+1) - (x i)^3) (f x)) ∧
    Differentiable ℝ f ∧ fderiv ℝ f 0 = 0 ∧ DifferentiableAt ℝ (fderiv ℝ f) 0 ∧
    (∀ h : H, HasSum (fun i : ℕ => 2*(h i)^2/((i:ℝ)+1)) (Q h)) ∧
    (∀ h, h ≠ 0 → 0 < Q h) ∧
    (∀ i, f (v i) = -4 / ((i:ℝ)+1)^3) ∧ Tendsto v atTop (𝓝 0) ∧ ¬ IsLocalMin f 0 := by
  refine ⟨series,smooth.differentiable (by norm_num),?_,df 0,quad,positive,below,approach,noMin⟩
  ext h
  simpa using first h 0

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Hilbert
