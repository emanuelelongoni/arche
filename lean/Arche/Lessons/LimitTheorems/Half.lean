import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Half

open scoped NNReal
open Finset

lemma moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℕ} (h : HasLaw Y (poissonMeasure 1) P) :
    (∫ ω, (Y ω : ℝ) ∂P) = 1 ∧ (∫ ω, (Y ω : ℝ)^2 ∂P) = 2 := by
  let p (k : ℕ) := Real.exp (-1) / k.factorial
  have hp : HasSum p 1 := by simpa [p] using hasSum_one_poissonMeasure 1
  have first : HasSum (fun k : ℕ => p k * k) 1 := by
    have e : (fun k : ℕ => p (k+1) * (k+1 : ℕ)) = p := by
      funext k
      simp only [p, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    have q := (hasSum_nat_add_iff (f := fun k : ℕ => p k * k) 1 (g := 1)).mp (e.symm ▸ hp)
    simpa using q
  have second : HasSum (fun k : ℕ => p k * ((k:ℝ)*(k-1 : ℝ))) 1 := by
    have e : HasSum (fun k : ℕ => p (k+2) * (((k+2 : ℕ):ℝ)*(((k+2 : ℕ):ℝ)-1))) 1 := by
      convert hp using 1
      funext k
      simp only [p, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [show (k:ℝ)+2-1 = k+1 by ring]
      field_simp
      ring
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff (f := fun k : ℕ => p k * ((k:ℝ)*(k-1 : ℝ))) 2).mp e
  have sq : HasSum (fun k : ℕ => p k * (k:ℝ)^2) 2 := by
    convert second.add first using 1
    · funext k; ring
    · norm_num
  constructor
  · have e := h.integral_comp (f := fun k => (k:ℝ)) (by fun_prop)
    rw [integral_poissonMeasure] at e
    simpa [Function.comp_def, smul_eq_mul,p] using e.trans (by simpa [p,smul_eq_mul] using first.tsum_eq)
  · have e := h.integral_comp (f := fun k => (k:ℝ)^2) (by fun_prop)
    rw [integral_poissonMeasure] at e
    simpa [Function.comp_def, smul_eq_mul,p] using e.trans (by simpa [p,smul_eq_mul] using sq.tsum_eq)

lemma symmetry : (gaussianReal 0 1).real (Iic 0) = 1/2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have e := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0:ℝ)))
  rw [compl_Iic,measureReal_congr Ioi_ae_eq_Ici] at e
  have h := congrArg (fun μ : Measure ℝ => μ.real (Iic 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
  simp only [neg_zero, Measure.real, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -x))
    measurableSet_Iic, show (fun x : ℝ => -x) ⁻¹' Iic 0 = Set.Ici 0 by ext; simp] at h
  unfold Measure.real at *
  linarith

/-- x.prob.limits.half.solution. Poisson addition and the CLT at the mean. -/
theorem half : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)) *
    ∑ k ∈ range (n+1), (n:ℝ)^k / k.factorial) atTop (𝓝 (1/2)) := by
  obtain ⟨Ω,m,P,Y,hm,hl,hi,hP⟩ := exists_iid ℕ (poissonMeasure 1)
  have sums (n : ℕ) : HasLaw (∑ i ∈ range (n+1), Y i) (poissonMeasure (n+1)) P := by
    induction n with
    | zero => simpa using hl 0
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      exact (hi.indepFun_finsetSum_of_notMem hm (by simp)).hasLaw_add_poissonMeasure ih (hl _)
  let X (i : ℕ) (ω : Ω) : ℝ := Y i ω
  have mx (i : ℕ) : Measurable (X i) := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (hm i)
  have ind : iIndepFun X P := hi.comp (fun _ k => (k:ℝ)) (by fun_prop)
  have ident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ((hl i).identDistrib (hl 0)).comp (u := fun k : ℕ => (k:ℝ)) (by fun_prop)
  obtain ⟨mean,sq⟩ := moments (hl 0)
  change P[X 0] = 1 at mean
  change P[X 0 ^ 2] = 2 at sq
  have lp : MemLp (X 0) 2 P := by
    apply (memLp_two_iff_integrable_sq (mx 0).aestronglyMeasurable).mpr
    by_contra hn
    have z : P[X 0 ^ 2] = 0 := integral_undef hn
    linarith
  have var : Var[X 0; P] = 1 := by rw [variance_eq_sub lp,mean,sq]; norm_num
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (Y := id) (P' := gaussianReal 0 1) (by rw [var]; exact HasLaw.id) lp ind ident
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    clt.tendsto (E := Iic 0) (by simp)
  change Tendsto (fun n : ℕ => P.map (fun ω => (Real.sqrt n)⁻¹ * (∑ i ∈ range n, X i ω - n * P[X 0])) (Iic 0)) atTop (𝓝 ((gaussianReal 0 1).map id (Iic 0))) at h
  rw [Measure.map_id] at h
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  simp only [Function.comp_def, mean] at ht
  rw [← symmetry]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : HasLaw (∑ i ∈ range n, Y i) (poissonMeasure n) P := by
    cases n with
    | zero => omega
    | succ j => simpa using sums j
  have aux := hs.measureReal_eq (p := fun k => k ≤ n) (by measurability)
  rw [show {k : ℕ | k ≤ n} = ↑(range (n+1)) by ext; simp, ← sum_measureReal_singleton] at aux
  simp only [poissonMeasure_real_singleton, NNReal.coe_natCast, mul_div_assoc, ← mul_sum] at aux
  rw [← aux]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  unfold Measure.real
  congr 2
  ext ω
  simp [X, ← Nat.cast_sum]
  rw [← mul_zero (Real.sqrt (n:ℝ))⁻¹, mul_le_mul_iff_right₀ (by positivity), sub_nonpos]
  norm_cast

end Arche.Lessons.LimitTheorems.Half
