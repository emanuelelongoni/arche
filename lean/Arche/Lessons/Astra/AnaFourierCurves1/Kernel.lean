import Arche.Lessons.Astra.AnaFourierCurves1.Shared

namespace Arche.Lessons.Astra.AnaFourierCurves1.Kernel
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries

variable {d : ℕ}

/-- The nonnegative product kernel on the torus. -/
def K (N : ℕ) (x : T d) := ∏ i, Fejer.W N (x i)

/-- The product with one factor replaced by 1. Its mass is still 1. -/
def others (N : ℕ) (i : Fin d) (x : T d) :=
  ∏ j, if i = j then 1 else Fejer.W N (x j)

lemma pos (N : ℕ) (x : UnitAddCircle) : 0 ≤ Fejer.W N x := by unfold Fejer.W; positivity

lemma nn (N : ℕ) (x : T d) : 0 ≤ K N x :=
  Finset.prod_nonneg (fun _ _ => pos _ _)

lemma other_nn (N : ℕ) (i : Fin d) (x : T d) : 0 ≤ others N i x :=
  Finset.prod_nonneg (fun _ _ => by split <;> first | exact pos _ _ | exact zero_le_one)

@[fun_prop] lemma cont (N : ℕ) : Continuous (K (d := d) N) :=
  continuous_finsetProd _ fun i _ => (Fejer.contW N).comp (continuous_apply i)

@[fun_prop] lemma other_cont (N : ℕ) (i : Fin d) : Continuous (others N i) := by
  refine continuous_finsetProd _ fun j _ => ?_
  by_cases e : i = j
  · simp only [ite_eq_left e]; exact continuous_const
  simp only [ite_eq_right e]
  exact (Fejer.contW N).comp (continuous_apply j)

lemma factor (N : ℕ) (i : Fin d) (x : T d) :
    K N x = Fejer.W N (x i) * others N i x := by
  have e : (∏ j, if i = j then Fejer.W N (x j) else 1) = Fejer.W N (x i) := by
    rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [← e,others,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by split <;> simp

lemma mass1 {N : ℕ} (p : 0 < N) : (∫ x : UnitAddCircle, Fejer.W N x) = 1 := by
  exact Fejer.mass p

lemma mass {N : ℕ} (p : 0 < N) : (∫ x : T d, K N x) = 1 := by
  unfold K
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin d => Fejer.W N)]
  simp [mass1 p]

lemma other_mass {N : ℕ} (p : 0 < N) (i : Fin d) :
    (∫ x, others N i x) = 1 := by
  unfold others
  rw [integral_fintype_prod_volume_eq_prod (fun j : Fin d => fun x : UnitAddCircle =>
    if i = j then 1 else Fejer.W N x)]
  apply Finset.prod_eq_one
  intro j _
  by_cases e : i = j
  · simp [e,probReal_univ]
  simp only [ite_eq_right e,mass1 p]

lemma expansion (N : ℕ) (x : T d) :
    (K N x : ℂ) = ∑ n ∈ box d N, wt N n * mFourier n x := by
  simp only [K,Complex.ofReal_prod,← Fejer.square, Fejer.K,Bessel.poly,sum_apply,smul_apply,
    smul_eq_mul, Bessel.e]
  rw [Finset.prod_univ_sum (fun _ : Fin d => Fejer.band N)
    (fun i n => Fejer.w N n * AddCircle.fourier n (x i))]
  simp only [box, wt, Finset.prod_mul_distrib, mFourier, ContinuousMap.coe_mk]

lemma convolution (f : CSpace d) (N : ℕ) (x : T d) :
    (∫ t, (K N t : ℂ) * f (x-t)) = avg (mFourierCoeff f) N x := by
  have : (volume : Measure (T d)).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [expansion,sub_sub_cancel,Finset.sum_mul,avg,poly_apply]
  rw [integral_finsetSum _ (fun n _ => integ (by fun_prop))]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [character,mFourierCoeff,smul_eq_mul,← integral_const_mul]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  ring
lemma sum_nonneg (N : ℕ) (t : T d) : 0 ≤ ∑ j, others N j t :=
  Finset.sum_nonneg fun _ _ => other_nn _ _ _

lemma total {N : ℕ} (p : 0 < N) : (∫ t : T d, ∑ j, others N j t) = (d:ℝ) := by
  rw [integral_finsetSum _ (fun j _ => integ (other_cont _ _))]
  simp [other_mass p]

/-- At least one coordinate lies outside the small cube. Drop that
factor and bound what remains by the sum of all the omitted products. -/
lemma tail {δ : ℝ} (p : 0 < δ) (q : δ ≤ 1/2) (N : ℕ) (t : T d) (h : ¬ ‖t‖ < δ) :
    K N t ≤ ((1 / Real.sin (π*δ))^2 / (N:ℝ)) * ∑ j, others N j t := by
  rw [pi_norm_lt_iff p] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [factor N i t]
  exact mul_le_mul (Fejer.tail p q N (t i) hi)
    (Finset.single_le_sum (f := fun j => others N j t)
      (fun j _ => other_nn _ _ _) (Finset.mem_univ i)) (other_nn _ _ _) (by positivity)

/-- Step 1. Product Fejér means converge in the uniform norm. -/
theorem uniform (f : CSpace d) :
    Tendsto (avg (mFourierCoeff f)) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨r,hr,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos he)
  let δ := min r (1/2)
  have p : 0 < δ := lt_min hr (by norm_num)
  let C := (1 / Real.sin (π*δ))^2
  have sm : Tendsto (fun N : ℕ => C / (N:ℝ) * (2*‖f‖) * d) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := C)).div_atTop
      tendsto_natCast_atTop_atTop).mul_const (2*‖f‖)).mul_const (d:ℝ)
  filter_upwards [eventually_gt_atTop 0, sm.eventually (gt_mem_nhds (half_pos he))] with N hn hn' x
  let R := C / (N:ℝ) * (2*‖f‖)
  have rp : 0 ≤ R := by unfold R C; positivity
  have estimate (t : T d) : ‖(K N t : ℂ) * (f (x-t) - f x)‖ ≤
      K N t * (ε/2) + R * ∑ j, others N j t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn _ _)]
    by_cases h : ‖t‖ < δ
    · have l : dist (x-t) x < r := by
        simpa [dist_eq_norm] using h.trans_le (min_le_left r (1/2))
      have a := hf l
      rw [dist_eq_norm] at a
      exact (mul_le_mul_of_nonneg_left a.le (nn _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg rp (sum_nonneg _ _)))
    apply le_add_of_nonneg_of_le (mul_nonneg (nn _ _) (half_pos he).le)
    have b : ‖f (x-t) - f x‖ ≤ 2*‖f‖ :=
      (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (x-t),f.norm_coe_le_norm x])
    refine (mul_le_mul_of_nonneg_left b (nn _ _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (tail p (min_le_right _ _) N t h)
      (by positivity : 0 ≤ 2*‖f‖)).trans_eq ?_
    unfold R C
    ring
  have id : (∫ t : T d, (K N t : ℂ) * f x) = f x := by
    rw [integral_mul_const,integral_complex_ofReal,mass hn,Complex.ofReal_one,one_mul]
  rw [dist_comm,dist_eq_norm,← convolution]
  conv_lhs => arg 1; rhs; rw [← id]
  rw [← integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
  simp_rw [← mul_sub]
  have sums : Continuous (fun t : T d => ∑ j, others N j t) := by fun_prop
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
    (integ (by fun_prop)) (integ (by fun_prop)) estimate).trans_lt ?_)
  rw [integral_add (integ (by fun_prop)) (integ (by fun_prop)),integral_mul_const,
    integral_const_mul,mass hn,total hn,one_mul]
  change R * d < ε/2 at hn'
  linarith

end
end Arche.Lessons.Astra.AnaFourierCurves1.Kernel

