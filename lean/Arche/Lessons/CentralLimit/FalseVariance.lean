import Mathlib
import Arche.Lessons.LimitTheorems.Levy
import Arche.Lessons.CentralLimit.PowerTail
import Arche.Lessons.CentralLimit.Stable

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.FalseVariance

open Arche.Lessons.LimitTheorems
open Arche.Lessons.CentralLimit.PowerTail
open Arche.Lessons.CentralLimit.Moments (γ)
open scoped Real

/-- The law with the density `|x|^(-3)` for `|x| ≥ 1` and `0` for `|x| < 1`. -/
def ρ : Measure ℝ := volume.withDensity fun x =>
  ENNReal.ofReal (if 1 ≤ |x| then 1/|x|^3 else 0)

lemma massOne : M 2 1 = 1 := by rw [mass two_pos one_pos]; norm_num

lemma cube {x : ℝ} (hx : 0 < x) : x^(-1-2 : ℝ) = 1/x^3 := by
  rw [show (-1-2 : ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, one_div]

lemma asLaw : ρ = law 2 1 := by
  unfold ρ law
  congr 1
  funext x
  rw [massOne, div_one, w]
  split_ifs with h
  · rw [cube (one_pos.trans_le h)]
  · rfl

instance : IsProbabilityMeasure ρ := asLaw ▸ lawProb two_pos one_pos

lemma mean (f : ℝ → ℝ) : (∫ x, f x ∂ρ) = ∫ x, f x * w 2 1 x := by
  rw [asLaw, lawMean two_pos one_pos]
  simp [massOne, mul_comm]

lemma integrable (f : ℝ → ℝ) : Integrable f ρ ↔ Integrable (fun x => f x * w 2 1 x) := by
  rw [asLaw, lawIntegrable two_pos one_pos]
  simp [massOne]

lemma absInt : Integrable (fun x => |x| * w 2 1 x) := by
  refine (wInt (α := 1) one_pos one_pos).congr (Eventually.of_forall fun x => ?_)
  simp only [w]
  split_ifs with h
  · have p : 0 < |x| := one_pos.trans_le h
    rw [show (-1-1 : ℝ) = 1 + (-1-2) by norm_num, Real.rpow_add p, Real.rpow_one]
  · simp

/-- `E|X| = 2`. -/
lemma absMean : (∫ x, |x| ∂ρ) = 2 := by
  have h : (∫ x, |x| * w 2 1 x) = M 1 1 := integral_congr_ae (Eventually.of_forall fun x => by
    simp only [w]
    split_ifs with h
    · have p : 0 < |x| := one_pos.trans_le h
      rw [show (-1-1 : ℝ) = 1 + (-1-2) by norm_num, Real.rpow_add p, Real.rpow_one]
    · simp)
  rw [mean, h, mass one_pos one_pos]; norm_num

lemma idInt : Integrable (fun x => x) ρ := by
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  exact (integrable _).mpr absInt

lemma meanZero : (∫ x, x ∂ρ) = 0 := by
  rw [mean]
  exact oddMean fun x => by rw [wEven]; ring

/-- The variance is infinite. -/
lemma noVariance : ¬ Integrable (fun x : ℝ => x^2) ρ := by
  intro h
  have i := ((integrable _).mp h).integrableOn (s := Ioi 1)
  refine not_integrableOn_Ioi_inv (a := (1:ℝ)) (i.congr_fun (fun x hx => ?_) measurableSet_Ioi)
  have p : 0 < x := one_pos.trans hx
  simp only [w]
  rw [abs_of_pos p, ite_eq_left (le_of_lt hx), cube p]
  field_simp

/-- The gap `1 - φ(t)`. -/
def g (t : ℝ) := ∫ x, (1 - Real.cos (t*x)) * w 2 1 x

lemma char (t : ℝ) : charFun ρ t = ((1 - g t : ℝ) : ℂ) := by
  rw [asLaw, lawChar two_pos one_pos, massOne, div_one, g]

lemma gEven (t : ℝ) : g |t| = g t := by
  rcases abs_choice t with e | e <;> rw [e]
  unfold g
  simp_rw [neg_mul, Real.cos_neg]

lemma gNonneg (t : ℝ) : 0 ≤ g t :=
  integral_nonneg fun x => mul_nonneg (cosBounds _).1 (wNonneg x)

lemma gHalf (t : ℝ) : g t = 2 * ∫ x in Ioi 1, (1 - Real.cos (t*x)) * (1/x^3) := by
  have h := half (α := 2) one_pos (fun x => 1 - Real.cos (t*x))
  have e (x : ℝ) : Real.cos (t*|x|) = Real.cos (t*x) := by
    rcases abs_choice x with e | e <;> rw [e]
    rw [mul_neg, Real.cos_neg]
  simp_rw [e] at h
  rw [g, h]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    rw [cube (one_pos.trans hx)]

/-- The characteristic function near zero. -/
lemma nearZero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : |g t - t^2 * Real.log (1/t)| ≤ 3*t^2 := by
  have b1 : 1 ≤ 1/t := (one_le_div h0).mpr h1.le
  have bp : 0 < 1/t := by positivity
  let f (x : ℝ) := (1 - Real.cos (t*x)) * (1/x^3)
  have tail (a : ℝ) (ha : 0 < a) : IntegrableOn (fun x : ℝ => 1/x^3) (Ioi a) ∧
      (∫ x in Ioi a, 1/x^3) = 1/(2*a^2) := by
    have e : EqOn (fun x : ℝ => x^(-1-2 : ℝ)) (fun x => 1/x^3) (Ioi a) :=
      fun x hx => cube (ha.trans hx)
    refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun e measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) ha,
      show (-1-2+1 : ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
    have := ha.ne'
    push_cast
    field_simp
  have fi : IntegrableOn f (Ioi 1) := (tail 1 one_pos).1.bdd_mul (by fun_prop)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cosBounds _).1]; exact (cosBounds _).2.1)
  have split : (∫ x in Ioi 1, f x) = (∫ x in (1:ℝ)..(1/t), f x) + ∫ x in Ioi (1/t), f x := by
    rw [intervalIntegral.integral_of_le b1, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (fi.mono_set Ioc_subset_Ioi_self) (fi.mono_set (Ioi_subset_Ioi b1)),
      Ioc_union_Ioi_eq_Ioi b1]
  -- the far part
  have far0 : 0 ≤ ∫ x in Ioi (1/t), f x := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have p : 0 < x := bp.trans hx
    exact mul_nonneg (cosBounds _).1 (by positivity)
  have far1 : (∫ x in Ioi (1/t), f x) ≤ t^2 := by
    have h := setIntegral_mono_on (fi.mono_set (Ioi_subset_Ioi b1)) ((tail _ bp).1.const_mul 2)
      measurableSet_Ioi fun x hx => by
        have p : 0 < x := bp.trans hx
        exact mul_le_mul_of_nonneg_right (cosBounds (t*x)).2.1 (by positivity)
    rw [integral_const_mul, (tail _ bp).2] at h
    refine h.trans_eq ?_
    have := h0.ne'
    field_simp
  -- the near part
  have ni : (0:ℝ) ∉ uIcc 1 (1/t) := by
    rw [uIcc_of_le b1]; exact fun h => absurd h.1 (by norm_num)
  have i1 : IntervalIntegrable f volume 1 (1/t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le b1).mpr (fi.mono_set Ioc_subset_Ioi_self)
  have i2 : IntervalIntegrable (fun x : ℝ => t^2/2 * (1/x)) volume 1 (1/t) :=
    (intervalIntegral.intervalIntegrable_one_div (fun x hx h => ni (h ▸ hx))
      continuousOn_id).const_mul _
  have near : |(∫ x in (1:ℝ)..(1/t), f x) - t^2/2 * Real.log (1/t)| ≤ t^2/2 := by
    have e : (∫ x in (1:ℝ)..(1/t), t^2/2 * (1/x)) = t^2/2 * Real.log (1/t) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div ni, div_one]
    rw [← e, ← intervalIntegral.integral_sub i1 i2]
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) b1
      (f := fun x => f x - t^2/2 * (1/x)) (g := fun x => t^4/24 * x)
      (Eventually.of_forall fun x hx => by
        have p : 0 < x := one_pos.trans hx.1
        have q := cosQuartic (t*x)
        have e : f x - t^2/2 * (1/x) = (1 - Real.cos (t*x) - (t*x)^2/2) / x^3 := by
          unfold f; field_simp
        rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p 3), div_le_iff₀ (pow_pos p 3)]
        exact q.trans_eq (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul, integral_id, Real.norm_eq_abs] at h
    refine h.trans ?_
    have e : t^4/24 * (((1/t)^2 - 1^2)/2) = t^2/48 - t^4/48 := by
      have := h0.ne'
      field_simp
      ring
    rw [e]
    nlinarith [pow_pos h0 2, pow_pos h0 4]
  rw [gHalf]
  change |2 * (∫ x in Ioi 1, f x) - _| ≤ _
  rw [split]
  have a := abs_le.mp near
  exact abs_le.mpr ⟨by linarith [a.1], by linarith [a.2]⟩

lemma tendsG : Tendsto g (𝓝 0) (𝓝 0) := by
  have h := (Complex.continuous_re.comp (Levy.basic ρ).1).tendsto 0
  simp only [Function.comp_def, char, Complex.ofReal_re] at h
  have g0 : g 0 = 0 := by simp [g]
  simpa [g0] using h.const_sub 1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The characteristic function of a sum with a normalisation. -/
lemma sumChar {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (h : ∀ i, P.map (X i) = ρ) (b : ℝ) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / b)) t =
      ((1 - g (|t|/|b|))^n : ℝ) := by
  have e : (fun ω => (∑ i ∈ Finset.range n, X i ω) / b) =
      fun ω => b⁻¹ * ∑ i ∈ Finset.range n, X i ω := by funext ω; rw [div_eq_inv_mul]
  rw [e, Stable.scaleChar (X := fun ω => ∑ i ∈ Finset.range n, X i ω) (by fun_prop),
    StableLaws.sumChar m ind (f := charFun ρ) (fun i => by rw [h i]), char, ← gEven, abs_mul,
    abs_inv, ← div_eq_inv_mul]
  push_cast
  rfl

/-- The square root is too small: there is no limit law. -/
lemma tooSmall {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (h : ∀ i, P.map (X i) = ρ) : ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      Weak.CdfConv (fun n : ℕ => P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / √n)) ν := by
  rintro ⟨ν, pν, conv⟩
  have pr (n : ℕ) : IsProbabilityMeasure
      (P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / √n)) := Stable.mapProb (by fun_prop)
  have vanish (t : ℝ) (ht : t ≠ 0) : charFun ν t = 0 := by
    refine tendsto_nhds_unique (Levy.identify _ conv t) ?_
    have p := abs_pos.mpr ht
    have lu : Tendsto (fun n : ℕ => |t|/√n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have grow : Tendsto (fun n : ℕ => t^2 * (1/2 * Real.log n - Real.log |t| - 3)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))))
    have l : Tendsto (fun n : ℕ => (1 - g (|t|/|√n|))^n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow)
      · filter_upwards [(tendsG.comp lu).eventually (gt_mem_nhds zero_lt_one)] with n hn
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hn' : g (|t|/√n) < 1 := hn
        exact pow_nonneg (by linarith) n
      · filter_upwards [(tendsG.comp lu).eventually (gt_mem_nhds zero_lt_one),
          lu.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn u1 n0
        have hn' : g (|t|/√n) < 1 := hn
        have np : (0:ℝ) < n := by exact_mod_cast n0
        have u0 : 0 < |t|/√n := by positivity
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Function.comp_apply]
        have big : t^2 * (1/2 * Real.log n - Real.log |t| - 3) ≤ n * g (|t|/√n) := by
          have q := (abs_le.mp (nearZero u0 u1)).1
          have lg : Real.log (1/(|t|/√n)) = 1/2 * Real.log n - Real.log |t| := by
            rw [one_div_div, Real.log_div (by positivity) p.ne', Real.log_sqrt np.le]; ring
          have sq : (n:ℝ) * (|t|/√n)^2 = t^2 := by
            rw [div_pow, sq_abs, Real.sq_sqrt np.le]; field_simp
          rw [lg] at q
          calc t^2 * (1/2 * Real.log n - Real.log |t| - 3)
              = n * ((|t|/√n)^2 * (1/2 * Real.log n - Real.log |t|) - 3*(|t|/√n)^2) := by
                rw [← sq]; ring
            _ ≤ n * g (|t|/√n) := mul_le_mul_of_nonneg_left (by linarith) np.le
        calc (1 - g (|t|/√n))^n ≤ Real.exp (-g (|t|/√n))^n :=
              pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) n
          _ = Real.exp (-(n * g (|t|/√n))) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg big)
    have l' := (Complex.continuous_ofReal.tendsto _).comp l
    rw [Complex.ofReal_zero] at l'
    exact l'.congr fun n => (sumChar m ind h (√n) n t).symm
  have c := ((Levy.basic ν).1.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have z (n : ℕ) : charFun ν (1/((n:ℝ)+1)) = 0 := vanish _ (by positivity)
  simp only [Function.comp_def, z, (Levy.basic ν).2.1] at c
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds c)

/-- What is true: with the larger normalisation the limit is normal. -/
lemma isTrue {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (h : ∀ i, P.map (X i) = ρ) :
    Weak.CdfConv (fun n : ℕ => P.map (fun ω =>
      (∑ i ∈ Finset.range n, X i ω) / √(n * Real.log n))) γ := by
  have pr (n : ℕ) : IsProbabilityMeasure (P.map (fun ω =>
      (∑ i ∈ Finset.range n, X i ω) / √(n * Real.log n))) := Stable.mapProb (by fun_prop)
  refine Moments.byChar _ fun t => ?_
  have goal : charFun γ t = ((Real.exp (-(t^2/2)) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]; push_cast; congr 1; simp
  rw [goal]
  refine Tendsto.congr (fun n => (sumChar m ind h _ n t).symm) ?_
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  by_cases ht : t = 0
  · have g0 : g 0 = 0 := by simp [g]
    simp [ht, g0]
  have p := abs_pos.mpr ht
  have ln : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lb : Tendsto (fun n : ℕ => √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ ln)
  have lu : Tendsto (fun n : ℕ => |t|/√(n * Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lb
  have main : Tendsto (fun n : ℕ => n * g (|t|/√(n * Real.log n))) atTop (𝓝 (t^2/2)) := by
    -- the main term
    have l1 : Tendsto (fun n : ℕ => t^2 * (1/2 + 1/2 * (Real.log (Real.log n) / Real.log n) -
        Real.log |t| / Real.log n)) atTop (𝓝 (t^2/2)) := by
      have a : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ln
      have b : Tendsto (fun n : ℕ => Real.log |t| / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ln
      have c := (((a.const_mul (1/2)).const_add (1/2)).sub b).const_mul (t^2)
      convert c using 2
      ring
    -- the error
    have l2 : Tendsto (fun n : ℕ => 3*t^2 / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ln
    have d : Tendsto (fun n : ℕ => n * g (|t|/√(n * Real.log n)) -
        t^2 * (1/2 + 1/2 * (Real.log (Real.log n) / Real.log n) - Real.log |t| / Real.log n))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ l2
      filter_upwards [lu.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0,
        ln.eventually (eventually_gt_atTop 0)] with n u1 n0 l0
      have np : (0:ℝ) < n := by exact_mod_cast n0
      have u0 : 0 < |t|/√(n * Real.log n) := by positivity
      have q := nearZero u0 u1
      have lg : Real.log (1/(|t|/√(n * Real.log n))) =
          1/2 * Real.log n + 1/2 * Real.log (Real.log n) - Real.log |t| := by
        rw [one_div_div, Real.log_div (by positivity) p.ne', Real.log_sqrt (by positivity),
          Real.log_mul np.ne' l0.ne']; ring
      have sq : (|t|/√(n * Real.log n))^2 = t^2 / (n * Real.log n) := by
        rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
      rw [lg, sq] at q
      have e : n * g (|t|/√(n * Real.log n)) - t^2 * (1/2 + 1/2 * (Real.log (Real.log n) /
          Real.log n) - Real.log |t| / Real.log n) = n * (g (|t|/√(n * Real.log n)) -
          t^2 / (n * Real.log n) * (1/2 * Real.log n + 1/2 * Real.log (Real.log n) -
            Real.log |t|)) := by field_simp
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos np]
      refine (mul_le_mul_of_nonneg_left q np.le).trans_eq ?_
      field_simp
    simpa using d.add l1
  have l := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n : ℕ => -g (|t|/√(n * Real.log n))) (t := -(t^2/2)) (by
      simpa only [mul_neg] using main.neg)
  refine l.congr fun n => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← sub_eq_add_neg]

/-- prob.central-limit.false-variance.witness. The law with the density `|x|^(-3)` on `|x| ≥ 1`:
its moments, the failure of the square root, the normal limit with the normalisation
`√(n ln n)`, and the refutation of the claim. -/
theorem witness :
    (IsProbabilityMeasure ρ ∧ Integrable (fun x => x) ρ ∧ (∫ x, |x| ∂ρ) = 2 ∧
      (∫ x, x ∂ρ) = 0 ∧ ¬ Integrable (fun x : ℝ => x^2) ρ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = ρ) →
      (¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Weak.CdfConv
        (fun n : ℕ => P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / √n)) ν) ∧
      Weak.CdfConv (fun n : ℕ => P.map (fun ω =>
        (∑ i ∈ Finset.range n, X i ω) / √(n * Real.log n))) (gaussianReal 0 1)) ∧
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) → Integrable (X 0) P → (∫ ω, X 0 ω ∂P) = 0 →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Weak.CdfConv
        (fun n : ℕ => P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / √n)) ν := by
  refine ⟨⟨inferInstance, idInt, absMean, meanZero, noVariance⟩,
    fun m ind h => ⟨tooSmall m ind h, isTrue m ind h⟩, fun claim => ?_⟩
  obtain ⟨Ω, mΩ, P, X, m, l, ind, pr⟩ := exists_iid ℕ ρ
  refine tooSmall m ind (fun i => (l i).map_eq) (claim Ω P X m ind
    (fun i => (l i).identDistrib (l 0)) ?_ ?_)
  · have i := idInt
    rw [← (l 0).map_eq] at i
    exact (integrable_map_measure (by fun_prop) (m 0).aemeasurable).mp i
  · rw [← meanZero, ← (l 0).map_eq, integral_map (m 0).aemeasurable (by fun_prop)]

end Arche.Lessons.CentralLimit.FalseVariance
