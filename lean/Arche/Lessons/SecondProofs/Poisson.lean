import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.Poisson

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Nat

/-- A concrete space for a sequence of independent Poisson variables with the mean one. -/
abbrev Ω := ℕ → ℕ

/-- The product of the Poisson measures; the coordinates are the variables `X i`. -/
abbrev P : Measure Ω := Measure.infinitePi (fun _ : ℕ => poissonMeasure 1)

/-- The sum of the first `n` variables. -/
def N (n : ℕ) (ω : Ω) : ℕ := ∑ i ∈ range n, ω i

/-- The centred variables. -/
def Y (i : ℕ) (ω : Ω) : ℝ := (ω i : ℝ) - 1

/-- The normalised sum. -/
def S (n : ℕ) (ω : Ω) : ℝ := (√n)⁻¹ * ∑ i ∈ range n, Y i ω

lemma coordinate (i : ℕ) : MeasurePreserving (fun ω : Ω => ω i) P (poissonMeasure 1) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => poissonMeasure 1) i

lemma independent : iIndepFun (fun (i : ℕ) (ω : Ω) => ω i) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => poissonMeasure 1) (X := fun _ x => x)
    (fun _ => measurable_id)

/-! ### Moments of one variable -/

/-- The factorial moments of a Poisson variable with the mean one are all one. -/
lemma factorialMoment (j : ℕ) : Integrable (fun n : ℕ => (n.descFactorial j : ℝ)) (poissonMeasure 1)
    ∧ ∫ n, (n.descFactorial j : ℝ) ∂(poissonMeasure 1) = 1 := by
  have sum : HasSum (fun n : ℕ => (exp (-(1:NNReal)) * ((1:NNReal):ℝ) ^ n / n !)
      * (n.descFactorial j : ℝ)) 1 := by
    rw [← hasSum_nat_add_iff' j]
    have z : ∑ i ∈ range j, (exp (-(1:NNReal)) * ((1:NNReal):ℝ) ^ i / i !)
        * (i.descFactorial j : ℝ) = 0 :=
      sum_eq_zero (fun i hi => by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi)]; simp)
    rw [z, sub_zero]
    refine (hasSum_one_poissonMeasure 1).congr_fun (fun n => ?_)
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left j n)
    rw [Nat.add_sub_cancel] at h
    have h' : (n ! : ℝ) * ((n+j).descFactorial j : ℝ) = (n+j)! := by exact_mod_cast h
    have p : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have p' : (0:ℝ) < (n+j)! := by exact_mod_cast (n+j).factorial_pos
    simp only [NNReal.coe_one, one_pow, mul_one]
    rw [div_mul_eq_mul_div, div_eq_div_iff p'.ne' p.ne', ← h']
    ring
  have int : Integrable (fun n : ℕ => (n.descFactorial j : ℝ)) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    refine sum.summable.congr (fun n => ?_)
    rw [norm_of_nonneg (by positivity)]
  exact ⟨int, (hasSum_integral_poissonMeasure int).unique sum⟩

lemma meanOne : Integrable (fun n : ℕ => (n:ℝ) - 1) (poissonMeasure 1) ∧
    ∫ n : ℕ, ((n:ℝ) - 1) ∂(poissonMeasure 1) = 0 := by
  have h := factorialMoment 1
  simp only [Nat.descFactorial_one] at h
  refine ⟨h.1.sub (integrable_const _), ?_⟩
  rw [integral_sub h.1 (integrable_const _), h.2]
  simp

lemma squareOne : Integrable (fun n : ℕ => ((n:ℝ) - 1) ^ 2) (poissonMeasure 1) ∧
    ∫ n : ℕ, ((n:ℝ) - 1) ^ 2 ∂(poissonMeasure 1) = 1 := by
  have h1 := meanOne
  have h2 := factorialMoment 2
  have e : (fun n : ℕ => ((n:ℝ) - 1) ^ 2) =
      fun n : ℕ => (n.descFactorial 2 : ℝ) - ((n:ℝ) - 1) := by
    funext n
    rcases n with _ | n
    · simp
    · simp [Nat.descFactorial_succ]; ring
  rw [e]
  refine ⟨h2.1.sub h1.1, ?_⟩
  rw [integral_sub h2.1 h1.1, h1.2, h2.2]
  simp

lemma Y_measurable (i : ℕ) : Measurable (Y i) := by unfold Y; fun_prop

lemma pull (f : ℕ → ℝ) (i : ℕ) : ∫ ω : Ω, f (ω i) ∂P = ∫ n, f n ∂(poissonMeasure 1) := by
  rw [← (coordinate i).map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

lemma Y_mean (i : ℕ) : ∫ ω, Y i ω ∂P = 0 := (pull (fun n => (n:ℝ) - 1) i).trans meanOne.2

lemma Y_square (i : ℕ) : ∫ ω, Y i ω ^ 2 ∂P = 1 :=
  (pull (fun n => ((n:ℝ) - 1) ^ 2) i).trans squareOne.2

lemma Y_memLp (i : ℕ) : MemLp (Y i) 2 P := by
  rw [memLp_two_iff_integrable_sq (Y_measurable i).aestronglyMeasurable]
  exact ((coordinate i).integrable_comp (by fun_prop)).mpr squareOne.1

lemma Y_independent : iIndepFun Y P :=
  independent.comp (fun _ n => (n:ℝ) - 1) (fun _ => by fun_prop)

/-! ### Step 1 -/

lemma N_measurable (n : ℕ) : Measurable (N n) := by unfold N; fun_prop

/-- Step 1. The distribution of the sum, by induction with the binomial theorem. -/
lemma step1 (n k : ℕ) : P.real {ω | N n ω = k} = exp (-n) * n ^ k / k ! := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k <;> simp [N]
  | succ n ih =>
    have ind : IndepFun (N n) (fun ω : Ω => ω n) P := by
      have h := independent.indepFun_sum_range_succ (fun i => by fun_prop) n
      have e : (∑ j ∈ range n, fun ω : Ω => ω j) = N n := by
        funext ω; simp [N]
      rwa [e] at h
    have split : {ω | N (n+1) ω = k} =
        ⋃ j ∈ range (k+1), (N n ⁻¹' {j} ∩ (fun ω : Ω => ω n) ⁻¹' {k - j}) := by
      ext ω
      simp only [N, sum_range_succ, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro h; exact ⟨∑ i ∈ range n, ω i, by omega, rfl, by omega⟩
      · rintro ⟨j, hj, h1, h2⟩; omega
    have one (j : ℕ) : P.real ((fun ω : Ω => ω n) ⁻¹' {j}) = exp (-1) / j ! := by
      rw [← map_measureReal_apply (by fun_prop) (by simp), (coordinate n).map_eq,
        poissonMeasure_real_singleton]
      simp
    rw [split, measureReal_biUnion_finset]
    · have term (j : ℕ) (hj : j ∈ range (k+1)) :
          P.real (N n ⁻¹' {j} ∩ (fun ω : Ω => ω n) ⁻¹' {k - j}) =
            exp (-((n+1 : ℕ):ℝ)) / k ! * ((n:ℝ) ^ j * 1 ^ (k - j) * (k.choose j : ℝ)) := by
        rw [measureReal_def, ind.measure_inter_preimage_eq_mul _ _ (by simp) (by simp),
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, one]
        have := ih j
        rw [show N n ⁻¹' {j} = {ω | N n ω = j} from rfl, this]
        have c : (k.choose j : ℝ) * j ! * (k - j)! = k ! := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hj))
        have p : (0:ℝ) < j ! := by exact_mod_cast j.factorial_pos
        have p' : (0:ℝ) < (k-j)! := by exact_mod_cast (k-j).factorial_pos
        have p'' : (0:ℝ) < k ! := by exact_mod_cast k.factorial_pos
        have e : exp (-((n+1 : ℕ):ℝ)) = exp (-n) * exp (-1) := by
          rw [← exp_add]; congr 1; push_cast; ring
        rw [e, one_pow, mul_one, ← c]
        have pc : (0:ℝ) < k.choose j := by
          exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))
        field_simp
      rw [sum_congr rfl term, ← mul_sum, ← add_pow]
      push_cast
      ring
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr ?_
      rintro ω ⟨h1, _⟩ ⟨h2, _⟩
      exact hij (h1.symm.trans h2)
    · intro j _
      exact ((N_measurable n) (by simp)).inter ((by fun_prop : Measurable fun ω : Ω => ω n) (by simp))

/-! ### Step 2 -/

/-- The sum that telescopes. -/
lemma telescope (n m : ℕ) :
    ∑ k ∈ range (m+1), ((n:ℝ) - k) * (n ^ k / k !) = n ^ (m+1) / m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p : (0:ℝ) < m ! := by exact_mod_cast m.factorial_pos
    rw [sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Step 2. The mean of the negative part, computed exactly. -/
lemma step2 {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, max (-(S n ω)) 0 ∂P = n ^ n * √n / (n ! * exp n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have centred (ω : Ω) : ∑ i ∈ range n, Y i ω = (N n ω : ℝ) - n := by
    simp [Y, N, sum_sub_distrib]
  have expand (ω : Ω) : max (-(S n ω)) 0 = (√n)⁻¹ * ∑ k ∈ range (n+1),
      ((n:ℝ) - k) * Set.indicator {ω | N n ω = k} 1 ω := by
    have q : 0 ≤ (√(n:ℝ))⁻¹ := by positivity
    rw [S, centred, ← mul_neg, neg_sub, ← mul_zero (√(n:ℝ))⁻¹, ← mul_max_of_nonneg _ _ q]
    congr 1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    split_ifs with h
    · have : (N n ω : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp h)
      exact max_eq_left (by linarith)
    · have : (n:ℝ) ≤ N n ω := by
        have : n ≤ N n ω := by rw [mem_range] at h; omega
        exact_mod_cast this
      exact max_eq_right (by linarith)
  have ms (k : ℕ) : MeasurableSet {ω | N n ω = k} := N_measurable n (measurableSet_singleton k)
  have ic (k : ℕ) : Integrable (Set.indicator {ω | N n ω = k} (1 : Ω → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator (ms k)
  simp_rw [expand]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (ic k).const_mul _)]
  have value (k : ℕ) (_ : k ∈ range (n+1)) :
      ∫ ω, ((n:ℝ) - k) * Set.indicator {ω | N n ω = k} 1 ω ∂P =
        exp (-n) * (((n:ℝ) - k) * (n ^ k / k !)) := by
    rw [integral_const_mul, integral_indicator_one (ms k), step1]
    ring
  rw [sum_congr rfl value, ← mul_sum, telescope, exp_neg]
  have p : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have s : √(n:ℝ) ^ 2 = n := sq_sqrt hn'.le
  field_simp
  rw [s]
  ring

/-! ### Step 3 -/

/-- The bounded continuous function `g_R`. -/
def g {R : ℝ} (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (max (-x) 0) R) (by fun_prop) R
    (fun x => by
      rw [norm_of_nonneg (le_min (le_max_right _ _) hR)]
      exact min_le_right _ _)

lemma g_apply {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : g hR x = min (max (-x) 0) R := rfl

lemma cut {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ max (-x) 0 - g hR.le x ∧ max (-x) 0 - g hR.le x ≤ x ^ 2 / R := by
  rw [g_apply]
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  have sq : 0 ≤ x ^ 2 / R := by positivity
  rcases le_or_gt (max (-x) 0) R with h | h
  · rw [min_eq_left h]; simpa using sq
  · rw [min_eq_right h.le, le_div_iff₀ hR]
    have neg : 0 < -x := by
      by_contra c
      rw [max_eq_right (not_lt.mp c)] at h
      linarith
    rw [max_eq_left neg.le] at h ⊢
    nlinarith

/-- For a variable with the second moment one the cut changes the mean by at most `1/R`. -/
lemma cutMean {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {V : Ω' → ℝ} (h : MemLp V 2 μ) (one : ∫ ω, V ω ^ 2 ∂μ = 1) {R : ℝ} (hR : 0 < R) :
    |∫ ω, max (-(V ω)) 0 ∂μ - ∫ ω, g hR.le (V ω) ∂μ| ≤ 1 / R := by
  have i1 : Integrable (fun ω => max (-(V ω)) 0) μ := (h.integrable one_le_two).neg_part
  have i2 : Integrable (fun ω => g hR.le (V ω)) μ := i1.inf (integrable_const R)
  have i3 : Integrable (fun ω => V ω ^ 2 / R) μ := h.integrable_sq.div_const R
  rw [← integral_sub i1 i2, abs_of_nonneg (integral_nonneg (fun ω => (cut hR _).1))]
  calc _ ≤ ∫ ω, V ω ^ 2 / R ∂μ := integral_mono (i1.sub i2) i3 (fun ω => (cut hR _).2)
    _ = 1 / R := by rw [integral_div, one]

lemma S_memLp (n : ℕ) : MemLp (S n) 2 P :=
  (memLp_finsetSum _ (fun i _ => Y_memLp i)).const_mul _

/-- The second moment of the normalised sum. -/
lemma S_square {n : ℕ} (hn : 1 ≤ n) : ∫ ω, S n ω ^ 2 ∂P = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have var := IndepFun.variance_sum (s := range n) (fun i _ => Y_memLp i)
    (fun i _ j _ hij => Y_independent.indepFun hij)
  have one (i : ℕ) : variance (Y i) P = 1 := by
    rw [variance_eq_integral (Y_measurable i).aemeasurable, Y_mean]
    simpa using Y_square i
  have mean : ∫ ω, (∑ i ∈ range n, Y i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (Y_memLp i).integrable one_le_two)]
    simp [Y_mean]
  rw [variance_eq_integral (Finset.aemeasurable_sum _
    (fun i _ => (Y_measurable i).aemeasurable)), mean] at var
  simp only [one, sub_zero, Finset.sum_apply, sum_const, card_range, nsmul_eq_mul, mul_one] at var
  simp only [S, mul_pow]
  rw [integral_const_mul, var, inv_pow, sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']

/-- The mean of the negative part of a normal variable. -/
lemma normalMean : ∫ x, max (-x) 0 ∂(gaussianReal 0 1) = 1 / √(2 * π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic 0)
      (fun x hx => by rw [max_eq_right (by simp at hx; linarith), smul_zero]),
    show (Set.Iic (0:ℝ)) = Set.Iic (-0) by simp, ← integral_comp_neg_Ioi]
  have e : ∀ x ∈ Set.Ioi (0:ℝ), gaussianPDFReal 0 1 (-x) • max (- -x) 0 =
      1 / √(2 * π) * (x * exp (-x ^ 2 / 2)) := by
    intro x hx
    rw [neg_neg, max_eq_left (le_of_lt hx)]
    simp [gaussianPDFReal]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  have prim : ∫ x in Set.Ioi (0:ℝ), x * exp (-x ^ 2 / 2) = 0 - -exp (-0 ^ 2 / 2) := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x => -exp (-x ^ 2 / 2)) (fun x _ => ?_)
      (fun x hx => mul_nonneg (le_of_lt hx) (exp_pos _).le) ?_
    · have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
        have h := ((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 2
        convert h using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        ring
      convert h.exp.fun_neg using 1
      ring
    · rw [← neg_zero]
      refine Tendsto.neg (tendsto_exp_atBot.comp ?_)
      have h : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
      refine (tendsto_neg_atTop_atBot.comp h).congr (fun x => ?_)
      simp; ring
  rw [prim]
  simp

/-- Step 3. The central limit theorem gives the limit of the mean. -/
lemma step3 : Tendsto (fun n => ∫ ω, max (-(S n ω)) 0 ∂P) atTop (𝓝 (1 / √(2 * π))) := by
  have clt := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (X := Y) (Y := id)
    (P' := gaussianReal 0 1) HasLaw.id (Y_mean 0) (Y_square 0) Y_independent
    (fun i => ⟨(Y_measurable i).aemeasurable, (Y_measurable 0).aemeasurable, by
      have h (i : ℕ) : P.map (Y i) = (poissonMeasure 1).map (fun n : ℕ => (n:ℝ) - 1) := by
        rw [← (coordinate i).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [h i, h 0]⟩)
  have weak := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    clt.forall_aemeasurable clt.aemeasurable_limit).mp clt
  have zm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have zs : ∫ x, (id x : ℝ) ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa [integral_id_gaussianReal] using h
  rw [← normalMean, Metric.tendsto_atTop]
  intro ε hε
  have hR : 0 < 4 / ε := by positivity
  obtain ⟨n₀, h₀⟩ := Metric.tendsto_atTop.mp (weak (g hR.le)) (ε/4) (by positivity)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have a := cutMean (S_memLp n) (S_square (le_of_max_le_right hn)) hR
  have b := cutMean zm zs hR
  have c := h₀ n (le_of_max_le_left hn)
  rw [one_div_div] at a b
  rw [Real.dist_eq] at c ⊢
  change |∫ ω, g hR.le (S n ω) ∂P - _| < _ at c
  simp only [id] at b c
  rw [abs_le] at a b
  rw [abs_lt] at c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- ana.series.stirling.proof-by-poisson-variables. Step 4: compare the two values of the mean. -/
theorem stirling :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n)) atTop (𝓝 1) := by
  have h := (step3.inv₀ (by positivity)).div_const (√(2 * π))
  rw [one_div, inv_inv, div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have e : exp (n:ℝ) = exp 1 ^ n := by rw [← exp_natCast_mul]; simp
  rw [step2 hn, sqrt_mul (show 0 ≤ 2 * π by positivity) n, e, div_pow]
  field_simp

end Arche.Lessons.SecondProofs.Poisson
