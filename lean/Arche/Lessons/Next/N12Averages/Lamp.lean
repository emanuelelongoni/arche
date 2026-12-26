import Arche.Lessons.Next.N12Averages.ManyFromOne
import Arche.Lessons.MeasureTheory.BorelCantelli
import Arche.Lessons.Martingales.StrongLawTruncation

/-!
# A lamp that raises the stakes

The variables are `X 1, X 2, …` as in the prose. There is one more variable `X 0`, which takes no
part in the sums `S n = X 1 + ⋯ + X n`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.Lamp
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.MeasureTheory.BorelCantelli (often infiniteSum finiteSum)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- `S_n = X_1 + ⋯ + X_n`. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.Icc 1 n, X i ω

/-- The refuted claim, for one sequence of variables on one probability space. -/
def Claim (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (X n)) → iIndepFun X P → (∀ n, MemLp (X n) 2 P) → (∀ n, ∫ ω, X n ω ∂P = 0) →
  (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => P.real {ω | ε ≤ |S X n ω / n|}) atTop (𝓝 0)) →
  ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 0)

/-! ## The variables -/

/-- The law of the flash number `k`: the values `2ᵏ` and `-2ᵏ` with the chance `1/(2k)` each, and
the value `0` otherwise. -/
def flash (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * k)) • Measure.dirac ((2 : ℝ) ^ k) +
    ENNReal.ofReal (1 / (2 * k)) • Measure.dirac (-(2 : ℝ) ^ k) +
    ENNReal.ofReal (1 - 1 / k) • Measure.dirac 0

/-- The numbers `2ᵏ` with `k ≥ 1`. -/
def Flash (n : ℕ) : Prop := 1 ≤ Nat.log 2 n ∧ n = 2 ^ Nat.log 2 n

instance : DecidablePred Flash := fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma flash_pow {k : ℕ} (hk : 1 ≤ k) : Flash (2 ^ k) := by
  simp [Flash, Nat.log_pow, hk]

/-- The law of `X_n`. -/
def law (n : ℕ) : Measure ℝ := if Flash n then flash (Nat.log 2 n) else Measure.dirac 0

lemma law_pow {k : ℕ} (hk : 1 ≤ k) : law (2 ^ k) = flash k := by
  rw [law, ite_eq_left (flash_pow hk), Nat.log_pow (by norm_num)]

lemma law_other {n : ℕ} (h : ¬ Flash n) : law n = Measure.dirac 0 := ite_eq_right h

lemma one_div_mem {k : ℕ} (hk : 1 ≤ k) : 0 ≤ 1 - 1 / (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [sub_nonneg, div_le_one (by linarith)]
  exact this

lemma flash_prob {k : ℕ} (hk : 1 ≤ k) : IsProbabilityMeasure (flash k) := ⟨by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [flash, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (one_div_mem hk), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring⟩

instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  by_cases h : Flash n
  · rw [law, ite_eq_left h]; exact flash_prob h.1
  · rw [law_other h]; infer_instance

lemma integrable_flash (k : ℕ) (f : ℝ → ℝ) : Integrable f (flash k) :=
  (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma integral_flash {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) : ∫ x, f x ∂flash k =
    1 / (2 * k) * f (2 ^ k) + 1 / (2 * k) * f (-2 ^ k) + (1 - 1 / k) * f 0 := by
  have i (c : ℝ) (a : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [flash, integral_add_measure ((i _ _).add_measure (i _ _)) (i _ _),
    integral_add_measure (i _ _) (i _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (one_div_mem hk)]

/-- The variables of the example. -/
structure IsLamp (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  meas : ∀ n, Measurable (X n)
  indep : iIndepFun X P
  law : ∀ n, P.map (X n) = law n

omit [MeasurableSpace Ω] in
/-- There are independent variables with these laws, by `prob.averages.many-from-one`. -/
lemma exists_lamp : ∃ X : ℕ → N12Chance.Endless.C → ℝ, IsLamp N12Chance.Endless.toss X := by
  obtain ⟨X, hm, hi, hl⟩ := ManyFromOne.many_from_one _ N12Chance.Endless.toss_invariant law
    fun n => inferInstance
  exact ⟨X, hm, hi, fun n => Measure.ext fun B hB => by
    rw [Measure.map_apply (hm n) hB]; exact hl n B hB⟩

variable (h : IsLamp P X)
include h

lemma IsLamp.integral_pow {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X (2 ^ k) ω) ∂P =
      1 / (2 * k) * f (2 ^ k) + 1 / (2 * k) * f (-2 ^ k) + (1 - 1 / k) * f 0 := by
  rw [← integral_flash hk, ← law_pow hk, ← h.law,
    integral_map (h.meas _).aemeasurable hf.aestronglyMeasurable]

lemma IsLamp.integral_other {n : ℕ} (hn : ¬ Flash n) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X n ω) ∂P = f 0 := by
  rw [← integral_dirac f 0, ← law_other hn, ← h.law,
    integral_map (h.meas _).aemeasurable hf.aestronglyMeasurable]

lemma IsLamp.memLp (n : ℕ) : MemLp (X n) 2 P := by
  rw [memLp_two_iff_integrable_sq (h.meas n).aestronglyMeasurable]
  have : Integrable (fun x : ℝ => x ^ 2) (P.map (X n)) := by
    rw [h.law, Lamp.law]
    split_ifs
    · exact integrable_flash _ _
    · exact integrable_dirac (by simp)
  exact this.comp_measurable (h.meas n)

/-- They have the expectation `0`. -/
lemma IsLamp.mean (n : ℕ) : ∫ ω, X n ω ∂P = 0 := by
  by_cases c : Flash n
  · have k := h.integral_pow c.1 (f := id) measurable_id
    rw [← c.2] at k
    exact k.trans (by simp)
  · exact h.integral_other c (f := id) measurable_id

/-- `Var(X_{2ᵏ}) = 4ᵏ / k`. -/
lemma IsLamp.var_pow {k : ℕ} (hk : 1 ≤ k) : Var[X (2 ^ k); P] = 4 ^ k / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [variance_of_integral_eq_zero (h.meas _).aemeasurable (h.mean _),
    h.integral_pow hk (f := fun x => x ^ 2) (by fun_prop),
    show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  field_simp
  ring

lemma IsLamp.var_other {n : ℕ} (hn : ¬ Flash n) : Var[X n; P] = 0 := by
  rw [variance_of_integral_eq_zero (h.meas _).aemeasurable (h.mean _),
    h.integral_other hn (f := fun x => x ^ 2) (by fun_prop)]
  simp

/-! ## Errors become unlikely -/

omit h [MeasurableSpace Ω] in
lemma sum_eq (X : ℕ → Ω → ℝ) (n : ℕ) : S X n = ∑ i ∈ Finset.Icc 1 n, X i := by
  funext ω; rw [S, Finset.sum_apply]

lemma IsLamp.memLp_S (n : ℕ) : MemLp (S X n) 2 P := by
  rw [sum_eq]
  exact memLp_finsetSum' _ fun i _ => h.memLp i

lemma IsLamp.mean_S [IsProbabilityMeasure P] (n : ℕ) : ∫ ω, S X n ω ∂P = 0 := by
  simp only [S]
  rw [integral_finsetSum _ fun i _ => (h.memLp i).integrable (by norm_num)]
  exact Finset.sum_eq_zero fun i _ => h.mean i

/-- `Var(S_n) = ∑_{k ≤ K} 4ᵏ / k` for `2ᴷ ≤ n < 2ᴷ⁺¹`. -/
lemma IsLamp.var_S {n K : ℕ} (h1 : 2 ^ K ≤ n) (h2 : n < 2 ^ (K + 1)) :
    Var[S X n; P] = ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k := by
  have := h.indep.isProbabilityMeasure
  rw [sum_eq, IndepFun.variance_sum (fun i _ => h.memLp i) fun i _ j _ ij => h.indep.indepFun ij]
  have sub : (Finset.Icc 1 K).image (fun k => 2 ^ k) ⊆ Finset.Icc 1 n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_Icc.2 ⟨Nat.one_le_two_pow,
      (Nat.pow_le_pow_right two_pos (Finset.mem_Icc.1 hk).2).trans h1⟩
  rw [← Finset.sum_subset sub fun i hi hn => ?_,
    Finset.sum_image fun a _ b _ e => Nat.pow_right_injective le_rfl e]
  · exact Finset.sum_congr rfl fun k hk => h.var_pow (Finset.mem_Icc.1 hk).1
  · refine h.var_other fun c => hn (Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨c.1, ?_⟩, c.2.symm⟩)
    exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by have := (Finset.mem_Icc.1 hi).1; omega)
      ((Finset.mem_Icc.1 hi).2.trans_lt h2))

omit h in
lemma geometric (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) ^ k ≤ 4 / 3 * 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith [(by positivity : (0 : ℝ) < 4 ^ m)]

omit h in
/-- The two parts of the sum: `k ≤ K/2` and `k > K/2`. -/
lemma split_sum {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k ≤ 4 / 3 * 2 ^ K + 2 / K * (4 / 3) * 4 ^ K := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← Finset.sum_filter_add_sum_filter_not _ fun k => k ≤ K / 2]
  refine add_le_add ?_ ?_
  · have e : (Finset.Icc 1 K).filter (fun k => k ≤ K / 2) = Finset.Icc 1 (K / 2) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [e]
    calc ∑ k ∈ Finset.Icc 1 (K / 2), (4 : ℝ) ^ k / k
        ≤ ∑ k ∈ Finset.Icc 1 (K / 2), (4 : ℝ) ^ k := Finset.sum_le_sum fun k hk =>
          div_le_self (by positivity) (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
      _ ≤ 4 / 3 * 4 ^ (K / 2) := geometric _
      _ = 4 / 3 * 2 ^ (2 * (K / 2)) := by rw [pow_mul]; norm_num
      _ ≤ 4 / 3 * 2 ^ K := by gcongr <;> [norm_num; omega]
  · calc ∑ k ∈ Finset.Icc 1 K with ¬ k ≤ K / 2, (4 : ℝ) ^ k / k
        ≤ ∑ k ∈ Finset.Icc 1 K with ¬ k ≤ K / 2, 2 / K * (4 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
          have k0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.1 hk1).1
          have lt : (K : ℝ) ≤ 2 * k := by exact_mod_cast (show K ≤ 2 * k by omega)
          have : 1 / (k : ℝ) ≤ 2 / K := by rw [div_le_div_iff₀ k0 K0]; linarith
          calc (4 : ℝ) ^ k / k = 1 / k * 4 ^ k := by ring
            _ ≤ _ := by gcongr
      _ ≤ ∑ k ∈ Finset.Icc 1 K, 2 / K * (4 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = 2 / K * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 / K * (4 / 3 * 4 ^ K) := by gcongr; exact geometric K
      _ = _ := by ring

/-- The equation and the two bounds for the variance of the average. -/
lemma IsLamp.var_average {n K : ℕ} (hK : 1 ≤ K) (h1 : 2 ^ K ≤ n) (h2 : n < 2 ^ (K + 1)) :
    Var[fun ω => S X n ω / n; P] = 1 / (n : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k ∧
    Var[fun ω => S X n ω / n; P] ≤ ((4 : ℝ) ^ K)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k ∧
    Var[fun ω => S X n ω / n; P] ≤ 4 / 3 * (((2 : ℝ) ^ K)⁻¹ + 2 / K) := by
  have e : Var[fun ω => S X n ω / n; P] =
      1 / (n : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k := by
    simp_rw [div_eq_inv_mul (S X n _)]
    rw [variance_const_mul, h.var_S h1 h2]
    simp
  have sq : (4 : ℝ) ^ K = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have le : Var[fun ω => S X n ω / n; P] ≤
      ((4 : ℝ) ^ K)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k := by
    rw [e, one_div, sq]
    have : (2 : ℝ) ^ K ≤ n := by exact_mod_cast h1
    gcongr
  refine ⟨e, le, le.trans ?_⟩
  calc ((4 : ℝ) ^ K)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k
      ≤ ((4 : ℝ) ^ K)⁻¹ * (4 / 3 * 2 ^ K + 2 / K * (4 / 3) * 4 ^ K) := by
        gcongr; exact split_sum hK
    _ = _ := by rw [sq]; field_simp

/-- The variance of the averages tends to `0`. -/
lemma IsLamp.var_tendsto : Tendsto (fun n : ℕ => Var[fun ω => S X n ω / n; P]) atTop (𝓝 0) := by
  have log : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.2 fun K => eventually_atTop.2 ⟨2 ^ K, fun n hn =>
      Nat.le_log_of_pow_le (by norm_num) hn⟩
  have b : Tendsto (fun K : ℕ => 4 / 3 * (((2 : ℝ) ^ K)⁻¹ + 2 / K)) atTop (𝓝 0) := by
    have z : Tendsto (fun K : ℕ => ((2 : ℝ) ^ K)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
    simpa using (z.add (tendsto_const_div_atTop_nhds_zero_nat 2)).const_mul (4 / 3 : ℝ)
  refine squeeze_zero' (.of_forall fun n => variance_nonneg _ _) ?_ (b.comp log)
  refine eventually_atTop.2 ⟨2, fun n hn => (h.var_average (K := Nat.log 2 n) ?_ ?_ ?_).2.2⟩
  · exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  · exact Nat.pow_log_le_self 2 (by omega)
  · exact Nat.lt_pow_succ_log_self (by norm_num) n

/-- The chance of an error is at most the variance divided by `ε²`, so it tends to `0`. -/
lemma IsLamp.unlikely [IsProbabilityMeasure P] (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P.real {ω | ε ≤ |S X n ω / n|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa using h.var_tendsto.div_const (ε ^ 2))
  have L : MemLp (fun ω => S X n ω / n) 2 P := by
    simpa [div_eq_mul_inv] using (h.memLp_S n).mul_const ((n : ℝ)⁻¹)
  have c := meas_ge_le_variance_div_sq L hε
  rw [integral_div, h.mean_S n] at c
  simp only [zero_div, sub_zero] at c
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) c

/-! ## The averages do not converge -/

/-- The chance of `|X_{2ᵏ}| = 2ᵏ` is `1/k`. -/
lemma IsLamp.chance {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | |X (2 ^ k) ω| = 2 ^ k} = 1 / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have m : MeasurableSet {x : ℝ | |x| = 2 ^ k} :=
    measurableSet_eq_fun measurable_id.abs measurable_const
  have e : P.real {ω | |X (2 ^ k) ω| = 2 ^ k} =
      ∫ ω, {x : ℝ | |x| = 2 ^ k}.indicator (fun _ => 1) (X (2 ^ k) ω) ∂P := by
    have := integral_indicator_one (μ := P) (h.meas (2 ^ k) m)
    exact this.symm
  rw [e, h.integral_pow hk (measurable_const.indicator m)]
  have p : (0 : ℝ) < 2 ^ k := by positivity
  simp only [indicator, mem_ofPred_eq, abs_neg, abs_of_pos p, abs_zero, p.ne, ite_true, ite_false]
  field_simp
  norm_num

/-- Almost surely `|X_n| = n` for infinitely many `n`. -/
lemma IsLamp.flashes [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n ≥ m, 2 ≤ n ∧ |X n ω| = n := by
  let E : ℕ → Set Ω := fun j => {ω | |X (2 ^ (j + 1)) ω| = 2 ^ (j + 1)}
  have mt (j : ℕ) : MeasurableSet {x : ℝ | |x| = 2 ^ (j + 1)} :=
    measurableSet_eq_fun measurable_id.abs measurable_const
  have mE (j : ℕ) : MeasurableSet (E j) := h.meas _ (mt j)
  have inj : Function.Injective fun j : ℕ => 2 ^ (j + 1) := fun a b e =>
    Nat.succ_injective (Nat.pow_right_injective le_rfl e)
  have ind : iIndepSet E P := (iIndepSet_iff_meas_biInter mE).2 fun s =>
    (h.indep.precomp inj).meas_biInter fun j _ => ⟨_, mt j, rfl⟩
  have div : ¬ Summable fun j => P.real (E j) := by
    have e (j : ℕ) : P.real (E j) = 1 / ((j + 1 : ℕ) : ℝ) := h.chance (Nat.le_add_left 1 j)
    simp_rw [e]
    exact fun c => Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 c)
  have mo : MeasurableSet (often E) := .iInter fun _ => .iUnion fun _ => mE _
  filter_upwards [(mem_ae_iff_prob_eq_one mo).2 (infiniteSum mE ind div)] with ω hω m
  obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 hω m)
  refine ⟨2 ^ (j + m + 1), ?_, ?_, by push_cast; exact hj⟩
  · have := (j + m + 1).lt_two_pow_self; omega
  · exact Nat.le_self_pow (by omega) 2

omit h in
omit [MeasurableSpace Ω] in
/-- `X_n / n = S_n / n - (n-1)/n · S_{n-1}/(n-1)` for `n ≥ 2`. -/
lemma step (X : ℕ → Ω → ℝ) (ω : Ω) {n : ℕ} (hn : 2 ≤ n) :
    X n ω / n = S X n ω / n - ((n : ℝ) - 1) / n * (S X (n - 1) ω / ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have m0 : (m : ℝ) ≠ 0 := by have : m ≠ 0 := by omega
                              exact_mod_cast this
  have e : S X (m + 1) ω = S X m ω + X (m + 1) ω := Finset.sum_Icc_succ_top (by omega) _
  rw [e, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- If the averages converged to a real number, `X_n / n` would tend to `0`. -/
lemma IsLamp.diverge [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 l) := by
  filter_upwards [h.flashes] with ω hω
  rintro ⟨l, hl⟩
  have f : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1
    rw [sub_zero] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have z : Tendsto (fun n : ℕ => X n ω / n) atTop (𝓝 0) := by
    have := hl.sub (f.mul (hl.comp (tendsto_sub_atTop_nat 1)))
    rw [one_mul, sub_self] at this
    exact this.congr' (eventually_atTop.2 ⟨2, fun n hn => (step X ω hn).symm⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (z.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1)))
  obtain ⟨n, hn, h2, e⟩ := hω N
  have := hN n hn
  rw [abs_div, e, Nat.abs_cast, div_self (by exact_mod_cast (show n ≠ 0 by omega))] at this
  exact lt_irrefl _ this

omit h

/-! ## What is true -/

/-- If the chances of an error of size `ε` have a finite sum for every `ε > 0`, then almost surely
the averages converge to `0`. -/
theorem finite_sums (X : ℕ → Ω → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∑' n : ℕ, P {ω | ε ≤ |S X n ω / n|} ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 0) := by
  have all : ∀ᵐ ω ∂P, ∀ j : ℕ, ω ∉ often fun n : ℕ => {ω | 1 / ((j : ℝ) + 1) ≤ |S X n ω / n|} :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (finiteSum (hs _ (by positivity)))
  filter_upwards [all] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have := hω j
  simp only [often, mem_iInter, mem_iUnion, mem_ofPred_eq, not_forall, not_exists, not_le] at this
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun n hn => ?_⟩
  have := hN (n - N)
  rw [Nat.sub_add_cancel hn] at this
  rw [Real.dist_eq, sub_zero]
  exact this.trans hj

/-- If the variables have the same law, with the finite expectation `0`, the averages converge to
`0` without a further hypothesis, by the strong law. -/
theorem same_law [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hd : ∀ n, IdentDistrib (X n) (X 1) P P) (int : Integrable (X 1) P)
    (mean : ∫ ω, X 1 ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 0) := by
  have k := Martingales.StrongLawTruncation.strongLaw (X := fun i => X (i + 1)) int
    (hi.precomp (add_left_injective 1)) fun i => hd (i + 1)
  filter_upwards [k] with ω hω
  rw [zero_add, mean] at hω
  refine hω.congr fun n => ?_
  congr 1
  rw [S, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => X i ω) 0 n 1]
  rfl

/-- Certifies `prob.averages.false-weak-enough.witness`. (1) Variables of the example exist.
(2) For all such variables the expectations are `0`, the variances are finite, with the values
`4ᵏ/k` and `0`; the variance of the average has the stated value and bound and tends to `0`; the
chance of each error tends to `0`; almost surely `|X_n| = n` infinitely often, and almost surely the
averages do not converge to a real number. (3) So the claim is false. (4), (5) The two true
statements. -/
theorem lamp :
    (∃ X : ℕ → N12Chance.Endless.C → ℝ, IsLamp N12Chance.Endless.toss X) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      IsLamp P X →
      (∀ n, MemLp (X n) 2 P ∧ ∫ ω, X n ω ∂P = 0) ∧
      (∀ k : ℕ, 1 ≤ k → Var[X (2 ^ k); P] = 4 ^ k / k) ∧
      (∀ n K : ℕ, 1 ≤ K → 2 ^ K ≤ n → n < 2 ^ (K + 1) →
        Var[fun ω => S X n ω / n; P] = 1 / (n : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k ∧
        Var[fun ω => S X n ω / n; P] ≤ ((4 : ℝ) ^ K)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k / k ∧
        Var[fun ω => S X n ω / n; P] ≤ 4 / 3 * (((2 : ℝ) ^ K)⁻¹ + 2 / K)) ∧
      Tendsto (fun n : ℕ => Var[fun ω => S X n ω / n; P]) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => P.real {ω | ε ≤ |S X n ω / n|}) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n ≥ m, 2 ≤ n ∧ |X n ω| = n) ∧
      ∀ᵐ ω ∂P, ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 l)) ∧
    (¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ), Claim P X) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      (∀ ε : ℝ, 0 < ε → ∑' n : ℕ, P {ω | ε ≤ |S X n ω / n|} ≠ ∞) →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 0)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      iIndepFun X P → (∀ n, IdentDistrib (X n) (X 1) P P) → Integrable (X 1) P →
      ∫ ω, X 1 ω ∂P = 0 → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 0) := by
  refine ⟨exists_lamp, fun P _ X h => ⟨fun n => ⟨h.memLp n, h.mean n⟩, fun k hk => h.var_pow hk,
    fun n K hK h1 h2 => h.var_average hK h1 h2, h.var_tendsto, h.unlikely, h.flashes, h.diverge⟩,
    fun c => ?_, fun P _ X => finite_sums X, fun P _ X => same_law X⟩
  obtain ⟨X, h⟩ := exists_lamp
  have a := c _ N12Chance.Endless.toss X h.meas h.indep h.memLp h.mean h.unlikely
  obtain ⟨ω, h1, h2⟩ := (a.and h.diverge).exists
  exact h2 ⟨0, h1⟩

end Arche.Lessons.Next.N12Averages.Lamp
