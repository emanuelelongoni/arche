import Arche.Lessons.Astra.ProbFamilies1.Shared

namespace Arche.Lessons.Astra.ProbFamilies1.Moments

open Shared MeasureTheory Filter Real
open scoped Topology ContDiff
noncomputable section

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {μ : Measure X} {T : X → Fin d → ℝ}
  {η : Fin d → ℝ}

private def F (T : X → Fin d → ℝ) (l : List (Fin d)) (u : Fin d → ℝ) (x : X) :=
  (l.map (T x)).prod * weight T u x

private lemma meas (hT : Measurable T) (l : List (Fin d)) (u : Fin d → ℝ) :
    Measurable (F T l u) := by
  have hm : Measurable (fun x => (l.map (T x)).prod) := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons]; exact ((measurable_pi_apply i).comp hT).mul ih
  unfold F weight dotProduct
  exact hm.mul (by fun_prop)

private lemma product_bound (v : Fin d → ℝ) (l : List (Fin d)) {δ : ℝ} (hd : 0 < δ) :
    |(l.map v).prod| ≤ (l.length.factorial : ℝ) / δ ^ l.length *
      exp (δ * ∑ i, |v i|) := by
  have h : |(l.map v).prod| ≤ (∑ i, |v i|) ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul (Finset.single_le_sum (f := fun j => |v j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) ih (abs_nonneg _) (by positivity)
  apply h.trans
  have e := Real.pow_div_factorial_le_exp _ (show 0 ≤ δ * ∑ i, |v i| by positivity) l.length
  rw [mul_pow] at e
  have p : 0 < (l.length.factorial : ℝ) := by positivity
  rw [div_le_iff₀ p] at e
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using e

private def corner (η : Fin d → ℝ) (δ : ℝ) (ε : Fin d → Bool) (i : Fin d) :=
  η i + (if ε i then 2 * δ else -(2 * δ))

private lemma majorant (he : η ∈ interior (H μ T)) :
    ∃ s ∈ 𝓝 η, ∀ l : List (Fin d), ∃ b : X → ℝ, Integrable b μ ∧
      ∀ u ∈ s, ∀ x, ‖F T l u x‖ ≤ b x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let δ := r / 3
  have hd : 0 < δ := by unfold δ; positivity
  have hi (ε : Fin d → Bool) : Integrable (weight T (corner η δ ε)) μ := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ (show 2 * δ < r by unfold δ; linarith)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simp only [Pi.sub_apply, corner, Real.norm_eq_abs]
    split <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨Metric.ball η δ, Metric.ball_mem_nhds _ hd, fun l => ?_⟩
  let c := (l.length.factorial : ℝ) / δ ^ l.length
  refine ⟨fun x => c * ∑ ε : Fin d → Bool, weight T (corner η δ ε) x,
    (integrable_finsetSum _ fun ε _ => hi ε).const_mul c, fun u hu x => ?_⟩
  let ε := fun i => decide (0 ≤ T x i)
  have he' : δ * (∑ i, |T x i|) + u ⬝ᵥ T x ≤ corner η δ ε ⬝ᵥ T x := by
    rw [Finset.mul_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (norm_le_pi_norm (u - η) i).trans_lt (show ‖u - η‖ < δ by
      rwa [Metric.mem_ball, dist_eq_norm] at hu)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h
    by_cases p : 0 ≤ T x i
    · simp [corner, ε, p, abs_of_nonneg p]
      nlinarith [mul_le_mul_of_nonneg_right h.2.le p]
    · simp [corner, ε, p, abs_of_neg (not_le.mp p)]
      nlinarith [mul_le_mul_of_nonpos_right h.1.le (not_le.mp p).le]
  rw [F, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight T u x from exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (product_bound (T x) l hd) (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he').trans ?_) (by positivity)
  exact Finset.single_le_sum (f := fun e => weight T (corner η δ e) x)
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ ε)

lemma integrable_moment (hT : Measurable T) (l : List (Fin d)) {η : Fin d → ℝ}
    (he : η ∈ interior (H μ T)) :
    Integrable (fun x => (l.map (T x)).prod * weight T η x) μ := by
  obtain ⟨_, hs, bound⟩ := majorant he
  obtain ⟨_, hb, h⟩ := bound l
  exact hb.mono' (meas hT l η).aestronglyMeasurable (.of_forall (h η (mem_of_mem_nhds hs)))

private abbrev pr (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def grad (T : X → Fin d → ℝ) (l : List (Fin d)) (u : Fin d → ℝ) (x : X) :=
  ∑ i, F T (i :: l) u x • pr i

omit [MeasurableSpace X] in
private lemma pointwise (l : List (Fin d)) (u : Fin d → ℝ) (x : X) :
    HasFDerivAt (fun v => F T l v x) (grad T l u x) u := by
  have hd : HasFDerivAt (fun v => v ⬝ᵥ T x) (∑ i, T x i • pr i) u := by
    simp only [dotProduct, mul_comm]
    exact HasFDerivAt.fun_sum fun i _ => (pr i).hasFDerivAt.const_mul _
  refine (hd.exp.const_mul (l.map (T x)).prod).congr_fderiv ?_
  rw [Finset.smul_sum, Finset.smul_sum, grad]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, F, weight, List.map_cons, List.prod_cons]
  congr 1
  ring


private lemma int_component (hT : Measurable T) (l : List (Fin d)) (he : η ∈ interior (H μ T))
    (i : Fin d) : Integrable (fun x => F T (i :: l) η x • pr i) μ :=
  (show Integrable (F T (i :: l) η) μ from integrable_moment hT (i :: l) he).smul_const (pr i)

private lemma grad_meas (hT : Measurable T) (l : List (Fin d)) (η : Fin d → ℝ) :
    AEStronglyMeasurable (grad T l η) μ := by
  have ig : Measurable (grad T l η) := by
    unfold grad
    exact Finset.measurable_fun_sum _ fun i _ =>
      (meas hT (i :: l) η).smul measurable_const
  exact ig.aestronglyMeasurable

private lemma grad_int (hT : Measurable T) (l : List (Fin d)) (he : η ∈ interior (H μ T)) :
    (∫ x, grad T l η x ∂μ) = ∑ i, M μ T (i :: l) η • pr i := by
  unfold grad
  rw [integral_finsetSum _ fun i _ => int_component hT l he i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_smul_const (F T (i :: l) η) (pr i)

private lemma bound_grad (l : List (Fin d)) (he : η ∈ interior (H μ T)) :
    ∃ s ∈ 𝓝 η, ∃ B : X → ℝ, Integrable B μ ∧ ∀ x, ∀ u ∈ s, ‖grad T l u x‖ ≤ B x := by
  obtain ⟨s, hs, hb⟩ := majorant he
  choose b ib bound using hb
  refine ⟨s, hs, fun x => ∑ i, b (i :: l) x * ‖pr i‖,
    integrable_finsetSum _ (fun i _ => (ib (i :: l)).mul_const (‖pr i‖)), fun x u hu => ?_⟩
  unfold grad
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (bound (i :: l) u hu x) (norm_nonneg _)

lemma derivative (hT : Measurable T) (l : List (Fin d)) {η : Fin d → ℝ}
    (he : η ∈ interior (H μ T)) :
    HasFDerivAt (M μ T l) (∑ i, M μ T (i :: l) η •
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) η := by
  obtain ⟨s, hs, B, ib, bound⟩ := bound_grad l he
  refine HasFDerivAt.congr_fderiv ?_ (grad_int hT l he)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
    (F := F T l) (F' := grad T l) (bound := B) hs
    (.of_forall fun u => (meas hT l u).aestronglyMeasurable)
    (integrable_moment hT l he) (grad_meas hT l η) (.of_forall bound) ib
    (.of_forall fun x u _ => pointwise l u x)

lemma smooth (hT : Measurable T) (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (M μ T l) (interior (H μ T)) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ h => (derivative hT l h).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      isOpen_interior.uniqueDiffOn]
    refine ⟨by simp, fun u => ∑ i, M μ T (i :: l) u • pr i, ?_,
      fun _ h => (derivative hT l h).hasFDerivWithinAt⟩
    exact ContDiffOn.sum fun i _ => (ih (i :: l)).smul contDiffOn_const

end
end Arche.Lessons.Astra.ProbFamilies1.Moments
