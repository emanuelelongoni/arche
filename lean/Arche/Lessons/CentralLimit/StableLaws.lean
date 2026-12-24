import Mathlib
import Arche.Lessons.LimitTheorems.Levy
import Arche.Lessons.CentralLimit.PowerTail

/-! The existence of the symmetric stable laws, step 5 of `prob.central-limit.stable.proof`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.StableLaws

open Arche.Lessons.LimitTheorems
open Arche.Lessons.CentralLimit.PowerTail
open scoped Real NNReal Nat

/-- The characteristic function of a sum of independent variables with one law. -/
lemma sumChar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X P) {f : ℝ → ℂ}
    (h : ∀ i, charFun (P.map (X i)) = f) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i ∈ Finset.range n, X i ω)) t = f t^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have i : IndepFun (fun ω => ∑ i ∈ Finset.range n, X i ω) (X n) P := by
      convert ind.indepFun_finsetSum_of_notMem mx (s := Finset.range n) (i := n) (by simp) using 1
      funext ω; simp
    have e : (fun ω => ∑ i ∈ Finset.range (n+1), X i ω) =
        (fun ω => ∑ i ∈ Finset.range n, X i ω) + X n := by
      funext ω; simp [Finset.sum_range_succ]
    rw [e, Levy.product (by fun_prop) (mx n) i, Pi.mul_apply, ih, h, pow_succ]

/-- The compound Poisson law: a sum of a Poisson number `N` of independent variables. -/
lemma compound (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ t, charFun ρ t = Complex.exp (r * (charFun μ t - 1)) := by
  obtain ⟨D, d, Q, Q', mQ, lQ, iQ, pQ⟩ := exists_iid ℕ μ
  let R (p : D × ℕ) : ℝ := ∑ i ∈ Finset.range p.2, Q' i p.1
  have mR : Measurable R := measurable_from_prod_countable_left fun n =>
    show Measurable (fun ω => ∑ i ∈ Finset.range n, Q' i ω) by fun_prop
  refine ⟨(Q.prod (poissonMeasure r)).map R,
    ⟨by rw [Measure.map_apply mR MeasurableSet.univ]; simp⟩, fun t => ?_⟩
  have inner (n : ℕ) : (∫ ω, Complex.exp (t * (R (ω, n) : ℝ) * Complex.I) ∂Q) =
      charFun μ t^n := by
    rw [← sumChar mQ iQ (f := charFun μ) (fun i => by rw [(lQ i).map_eq]) n t,
      charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  rw [charFun_apply_real, integral_map mR.aemeasurable (by fun_prop), integral_prod_symm _
    (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
      simp [Complex.norm_exp]))]
  simp_rw [inner]
  rw [integral_poissonMeasure]
  have s := (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ) * charFun μ t)).mul_left
    (Complex.exp (-(r:ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at s
  rw [show (r:ℂ) * (charFun μ t - 1) = -(r:ℂ) + r * charFun μ t by ring, ← s.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul]
  push_cast
  ring

variable {α : ℝ}

/-- The function under the integral `C`. -/
def k (α x : ℝ) := (1 - Real.cos x) * |x|^(-1-α)

lemma kNonneg (x : ℝ) : 0 ≤ k α x := mul_nonneg (cosBounds x).1 (by positivity)

lemma kInt (h0 : 0 < α) (h2 : α < 2) : Integrable (k α) := by
  have near : IntegrableOn (fun u : ℝ => (1 - Real.cos u) * u^(-1-α)) (Ioc 0 1) := by
    have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1-α) (by linarith))
    refine i.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cosBounds u).1,
      abs_of_nonneg (Real.rpow_nonneg hu.1.le _), show 1-α = 2+(-1-α) by ring,
      Real.rpow_add hu.1, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (cosBounds u).2.2 (Real.rpow_nonneg hu.1.le _)
  have far : IntegrableOn (fun u : ℝ => (1 - Real.cos u) * u^(-1-α)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).bdd_mul (by fun_prop)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cosBounds u).1]; exact (cosBounds u).2.1)
  have all := near.union far
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at all
  exact (evenInt all).congr (Eventually.of_forall fun x => by simp [k])

/-- The constant `C`. -/
def C (α : ℝ) := ∫ x, k α x

lemma Cpos (h0 : 0 < α) (h2 : α < 2) : 0 < C α := by
  refine (integral_pos_iff_support_of_nonneg kNonneg (kInt h0 h2)).mpr ?_
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (1:ℝ) 2 ⊆ Function.support (k α) from ?_))
  · simp
  · intro x hx
    have p : 0 < x := by linarith [hx.1]
    have n : Real.cos x ≠ 1 := fun h => p.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three, hx.2])).mp h)
    exact mul_ne_zero (sub_ne_zero.mpr n.symm) (Real.rpow_pos_of_pos (abs_pos.mpr p.ne') _).ne'

lemma kScale (t x : ℝ) (ht : t ≠ 0) :
    (1 - Real.cos (t*x)) * |x|^(-1-α) = |t|^(1+α) * k α (t*x) := by
  have p := abs_pos.mpr ht
  rw [k, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    show -1-α = -(1+α) by ring, Real.rpow_neg p.le]
  have := (Real.rpow_pos_of_pos p (1+α)).ne'
  field_simp

/-- The substitution `y = |t| x`. -/
lemma whole (h0 : 0 < α) (h2 : α < 2) (t : ℝ) :
    Integrable (fun x => (1 - Real.cos (t*x)) * |x|^(-1-α)) ∧
      (∫ x, (1 - Real.cos (t*x)) * |x|^(-1-α)) = C α * |t|^α := by
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow h0.ne']
  simp_rw [kScale t _ ht]
  refine ⟨((kInt h0 h2).comp_mul_left' ht).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, smul_eq_mul,
    Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]
  have := abs_ne_zero.mpr ht
  unfold C
  field_simp

/-- For `δ → 0` the integrals over `|x| ≥ δ` tend to the integral over the line. -/
lemma approach (h0 : 0 < α) (h2 : α < 2) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, (1 - Real.cos (t*x)) * w α (1/((n:ℝ)+1)) x) atTop
      (𝓝 (C α * |t|^α)) := by
  obtain ⟨i, e⟩ := whole h0 h2 t
  rw [← e]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (gapInt h0 (by positivity) t).aestronglyMeasurable) i
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cosBounds _).1 (wNonneg x))]
    refine mul_le_mul_of_nonneg_left ?_ (cosBounds _).1
    unfold w; split_ifs
    · exact le_rfl
    · positivity
  · by_cases hx : x = 0
    · simp [hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds (abs_pos.mpr hx))] with n hn
    simp only [w]
    rw [ite_eq_left hn]

/-- Part (b), existence. -/
theorem existence {α γ : ℝ} (h0 : 0 < α) (h2 : α ≤ 2) (hγ : 0 < γ) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ t, charFun ρ t = (Real.exp (-γ * |t|^α) : ℝ) := by
  rcases h2.eq_or_lt with rfl | h2
  · refine ⟨gaussianReal 0 (2*γ).toNNReal, inferInstance, fun t => ?_⟩
    rw [charFun_gaussianReal]
    push_cast
    rw [Real.rpow_two, sq_abs]
    congr 1
    rw [show (((2*γ).toNNReal : ℝ) : ℂ) = ((2*γ : ℝ) : ℂ) by rw [Real.coe_toNNReal _ (by positivity)]]
    push_cast
    ring
  have approx (n : ℕ) : ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ∀ t, charFun ρ t =
      (Real.exp (-∫ x, (1 - Real.cos (t*x)) * w α (1/((n:ℝ)+1)) x) : ℝ) := by
    have hδ : 0 < 1/((n:ℝ)+1) := by positivity
    have := lawProb h0 hδ
    have p := massPos h0 hδ
    obtain ⟨ρ, pr, h⟩ := compound (law α (1/((n:ℝ)+1))) (M α (1/((n:ℝ)+1))).toNNReal
    refine ⟨ρ, pr, fun t => ?_⟩
    rw [h, lawChar h0 hδ, Complex.ofReal_exp]
    congr 1
    rw [Real.coe_toNNReal _ p.le]
    have p' : ((M α (1/((n:ℝ)+1)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    push_cast at p' ⊢
    field_simp
    ring
  choose ρ pr h using approx
  obtain ⟨σ, pσ, hσ, _⟩ := Levy.continuity ρ
    (f := fun t => ((Real.exp (-(C α * |t|^α)) : ℝ) : ℂ))
    (fun t => by
      simp_rw [h]
      exact (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (approach h0 h2 t).neg))
    (Continuous.continuousAt (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr h0.le)).neg)))
  have hC := Cpos h0 h2
  let c := (γ / C α)^(1/α)
  have c0 : 0 ≤ c := by unfold c; positivity
  refine ⟨σ.map (fun x => c*x), ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩,
    fun t => ?_⟩
  rw [charFun_map_mul, hσ]
  simp only []
  rw [abs_mul, abs_of_nonneg c0, Real.mul_rpow c0 (abs_nonneg t)]
  unfold c
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h0.ne', Real.rpow_one]
  congr 2
  field_simp

end Arche.Lessons.CentralLimit.StableLaws
