import Arche.Lessons.Processes.ReadColours
import Arche.Lessons.Processes.FalseInspection
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
`x.prob.processes.collector`: the mean number of packets until a collector has all pictures, by a
Poisson process of packets whose pictures have the given probabilities.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Collector
open Shared Poisson Colours ReadColours FalseInspection
noncomputable section

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ι → ℝ≥0}
  {X : ℕ → Ω → ι}

/-- The first `k` packets contain all pictures. -/
def Complete (c : ℕ → ι) (k : ℕ) : Prop := ∀ i, ∃ j < k, c j = i

/-- The number of packets until the collector has all pictures. -/
def packets (c : ℕ → ι) : ℕ := sInf {k | Complete c k}

lemma packets_isLeast {c : ℕ → ι} (h : ∃ k, Complete c k) :
    IsLeast {k | Complete c k} (packets c) := ⟨Nat.sInf_mem h, fun _ hk => Nat.sInf_le hk⟩

lemma packets_le {c : ℕ → ι} (h : ∃ k, Complete c k) (m : ℕ) : packets c ≤ m ↔ Complete c m :=
  ⟨fun hm i => let ⟨j, hj, e⟩ := (packets_isLeast h).1 i; ⟨j, hj.trans_le hm, e⟩,
    fun hm => (packets_isLeast h).2 hm⟩

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] in
/-- The collection is complete at the time `t` exactly if of each picture at least one packet has
arrived. -/
lemma complete_iff {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0} {ω : Ω} :
    Complete (X · ω) (N t ω) ↔ ∀ i, coloured N X i t ω ≠ 0 := by
  refine forall_congr' fun i => ?_
  rw [coloured, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma measurableSet_complete [Finite ι] (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    MeasurableSet {ω | Complete (X · ω) k} := by
  have : {ω | Complete (X · ω) k} = ⋂ i, ⋃ j, ⋃ _ : j < k, X j ⁻¹' {i} := by ext; simp [Complete]
  rw [this]
  exact .iInter fun i => .iUnion fun j => .iUnion fun _ => hX j (measurableSet_singleton i)

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_packets [Finite ι] (hX : ∀ k, Measurable (X k)) :
    Measurable fun ω => packets (X · ω) := by
  refine measurable_of_Iic fun m => ?_
  have : (fun ω => packets (X · ω)) ⁻¹' Iic m = {ω | Complete (X · ω) m} ∪
      (⋃ k, {ω | Complete (X · ω) k})ᶜ := by
    ext ω
    by_cases h : ∃ k, Complete (X · ω) k
    · have := packets_le h m
      exact ⟨fun q => .inl (this.mp q), fun q => q.elim this.mpr fun q => absurd (mem_iUnion.mpr h) q⟩
    · have e : {k | Complete (X · ω) k} = ∅ := eq_empty_of_forall_notMem fun k hk => h ⟨k, hk⟩
      refine ⟨fun _ => .inr fun q => h (mem_iUnion.mp q), fun _ => ?_⟩
      change sInf {k | Complete (X · ω) k} ≤ m
      rw [e, Nat.sInf_empty]; exact Nat.zero_le m
  rw [this]
  exact (measurableSet_complete hX m).union
    (MeasurableSet.iUnion fun k => measurableSet_complete hX k).compl

/-! ### Step 1: the time -/

/-- The packets with one picture form a Poisson process, so the first of them comes after the time `t`
with the probability `e^{-rt}`. -/
lemma first_time {r : ℝ≥0} (hr : 0 < r) {N : ℝ≥0 → Ω → ℕ} (hN : IsPoisson P r N) (t : ℝ≥0) :
    P {ω | N t ω = 0} = ENNReal.ofReal (Real.exp (-(r * t))) := by
  obtain ⟨T, w, ae⟩ := hN
  have := no_event hr w (zero_le : 0 ≤ t)
  rw [NNReal.coe_zero, sub_zero] at this
  rw [← this]
  refine measure_congr ?_
  filter_upwards [ae, w.good hr] with ω h g
  rw [h, count_zero g]

/-- Almost surely the collection is complete at some time. -/
lemma eventually_complete (pos : ∀ i, 0 < p i) (sum : ∑ i, p i = 1) (hX : IsColouring P p X) :
    ∀ᵐ ω ∂P, ∃ k, Complete (X · ω) k := by
  have := hX.indep.isProbabilityMeasure
  obtain ⟨w, hC, ind⟩ := model one_pos hX
  have := prob_seq one_pos
  have hN : IsPoisson ((seqLaw 1).prod P) 1 fun t z => count z.1 t := ⟨_, w, .of_forall fun _ _ => rfl⟩
  have mc : Measurable fun (x : ℕ → ℝ) (t : ℝ≥0) => count x t :=
    measurable_pi_iff.mpr fun t => measurable_count t
  have H := (colours one_pos pos sum hN hC (ind.comp mc measurable_id)).2
  have ex : ∀ᵐ z ∂(seqLaw 1).prod P, ∃ k, Complete (X · z.2) k := by
    have : ∀ᵐ z ∂(seqLaw 1).prod P, ∀ i, ∃ j, X j z.2 = i := by
      refine ae_all_iff.mpr fun i => ?_
      obtain ⟨T, w', ae⟩ := H i
      filter_upwards [ae, w'.good (mul_pos one_pos (pos i))] with z h g
      have nn : 0 ≤ arrival (fun i => T i z) 1 := by simpa using g.strictMono.monotone (Nat.zero_le 1)
      have a := (le_count g nn 1).mpr le_rfl
      have b := h ⟨_, nn⟩
      have : coloured (fun t z => count z.1 t) (fun k z => X k z.2) i ⟨_, nn⟩ z ≠ 0 := by
        rw [b]; exact (Nat.lt_of_lt_of_le Nat.one_pos a).ne'
      obtain ⟨k, hk⟩ := Finset.card_ne_zero.mp this
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    filter_upwards [this] with z h
    choose j hj using h
    exact ⟨Finset.univ.sup j + 1, fun i => ⟨j i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)),
      hj i⟩⟩
  have m : MeasurableSet {ω | ∃ k, Complete (X · ω) k} := by
    rw [ofPred_exists]; exact .iUnion fun k => measurableSet_complete hX.meas k
  have := ae_map_iff (μ := (seqLaw 1).prod P) measurable_snd.aemeasurable m
  rw [measurePreserving_snd.map_eq] at this
  exact this.mpr ex

/-- Let the packets arrive after the waiting times `z.1`, and let `τ` be the time at which the
collection is complete. Then `P(τ > t) = 1 - ∏ (1 - e^{-pᵢt})`. -/
lemma time_tail (pos : ∀ i, 0 < p i) (sum : ∑ i, p i = 1) (hX : IsColouring P p X) (t : ℝ≥0) :
    (seqLaw 1).prod P {z | (t : ℝ) < arrival z.1 (packets (X · z.2))} =
      ENNReal.ofReal (1 - ∏ i, (1 - Real.exp (-(p i * t)))) := by
  have := hX.indep.isProbabilityMeasure
  have := prob_seq one_pos
  obtain ⟨w, hC, ind⟩ := model one_pos hX
  let N : ℝ≥0 → (ℕ → ℝ) × Ω → ℕ := fun t z => count z.1 t
  let C : ℕ → (ℕ → ℝ) × Ω → ι := fun k z => X k z.2
  have hN : IsPoisson ((seqLaw 1).prod P) 1 N := ⟨_, w, .of_forall fun _ _ => rfl⟩
  have mc : Measurable fun (x : ℕ → ℝ) (t : ℝ≥0) => count x t :=
    measurable_pi_iff.mpr fun t => measurable_count t
  -- the first times of the pictures are independent and exponential
  obtain ⟨ic, pc⟩ := colours one_pos pos sum hN hC (ind.comp mc measurable_id)
  have mR := measurable_coloured (N := N) (C := C) (fun t => (measurable_count t).comp measurable_fst) hC
  have one (i : ι) : (seqLaw 1).prod P {z | coloured N C i t z ≠ 0} =
      ENNReal.ofReal (1 - Real.exp (-(p i * t))) := by
    have e := first_time (mul_pos one_pos (pos i)) (pc i) t
    rw [one_mul] at e
    have ms : MeasurableSet {z | coloured N C i t z = 0} := mR i t (measurableSet_singleton 0)
    change (seqLaw 1).prod P {z | coloured N C i t z = 0}ᶜ = _
    rw [prob_compl_eq_one_sub ms, e, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have all : (seqLaw 1).prod P (⋂ i, {z | coloured N C i t z ≠ 0}) =
      ∏ i, ENNReal.ofReal (1 - Real.exp (-(p i * t))) := by
    have := ic.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {f | f t ≠ 0})
      fun i _ => (measurable_pi_apply t) (measurableSet_singleton 0).compl
    simp only [Finset.mem_univ, iInter_true] at this
    exact this.trans (Finset.prod_congr rfl fun i _ => one i)
  have nn (i : ι) : 0 ≤ 1 - Real.exp (-(p i * t)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  -- the collection is complete at the maximum of these times
  have e : {z : (ℕ → ℝ) × Ω | (t : ℝ) < arrival z.1 (packets (X · z.2))} =ᵐ[(seqLaw 1).prod P]
      ((⋂ i, {z | coloured N C i t z ≠ 0})ᶜ : Set _) := by
    have ec := measurePreserving_snd (μ := seqLaw 1) (ν := P) |>.quasiMeasurePreserving.ae
      (eventually_complete pos sum hX)
    filter_upwards [w.good one_pos, ec] with z g h
    change (t : ℝ) < arrival z.1 (packets (X · z.2)) ↔ z ∉ ⋂ i, {z | coloured N C i t z ≠ 0}
    rw [mem_iInter, ← not_le, ← le_count g t.coe_nonneg, packets_le h]
    exact not_congr (complete_iff (N := N) (X := C) (ω := z))
  have mG : MeasurableSet (⋂ i, {z | coloured N C i t z ≠ 0}) := .iInter fun i =>
    (mR i t (measurableSet_singleton 0)).compl
  rw [measure_congr e, prob_compl_eq_one_sub mG, all,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => nn i,
    ENNReal.ofReal_sub _ (Finset.prod_nonneg fun i _ => nn i), ENNReal.ofReal_one]

/-! ### Step 2: the number of packets -/

/-- Each waiting time has the mean `1`, so the `k`-th packet arrives after the mean time `k`. -/
lemma mean_arrival (k : ℕ) : ∫⁻ x, ENNReal.ofReal (arrival x k) ∂seqLaw 1 = k := by
  have w := waiting_seq (r := 1) one_pos
  have one (i : ℕ) : ∫⁻ x, ENNReal.ofReal (x i) ∂seqLaw 1 = 1 := by
    rw [lintegral_eq_lintegral_meas_lt _ ((good_seq one_pos).mono fun x g => (g.1 i).le)
      (measurable_pi_apply i).aemeasurable]
    have tail {u : ℝ} (hu : 0 < u) : seqLaw 1 {x | u < x i} =
        ENNReal.ofReal (Real.exp (-(1 : ℝ≥0) * u)) := by
      have := exp_tail (r := 1) one_pos hu.le
      rw [← w.law i, Measure.map_apply (w.meas i) measurableSet_Ioi, ← neg_mul] at this
      exact this
    rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => tail hu, lintegral_exp one_pos]
    simp
  have e : ∀ᵐ x ∂seqLaw 1, ENNReal.ofReal (arrival x k) =
      ∑ i ∈ Finset.range k, ENNReal.ofReal (x i) := by
    filter_upwards [good_seq one_pos] with x g
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => (g.1 i).le
  rw [lintegral_congr_ae e, lintegral_finsetSum _ fun i _ => (measurable_pi_apply i).ennreal_ofReal]
  simp [one]

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_time [Finite ι] (hX : ∀ k, Measurable (X k)) :
    Measurable fun z : (ℕ → ℝ) × Ω => arrival z.1 (packets (X · z.2)) :=
  measurable_arrival_at.comp (((measurable_packets hX).comp measurable_snd).prodMk measurable_fst)

omit [DecidableEq ι] in
/-- `E(τ) = E(K)`, since the pictures are independent of the arrival times. -/
lemma mean_time [IsProbabilityMeasure P] (hX : ∀ k, Measurable (X k)) :
    ∫⁻ z, ENNReal.ofReal (arrival z.1 (packets (X · z.2))) ∂(seqLaw 1).prod P =
      ∫⁻ ω, (packets (X · ω) : ℝ≥0∞) ∂P := by
  have := prob_seq one_pos
  have m := measurable_time hX
  refine (lintegral_prod_symm _ m.ennreal_ofReal.aemeasurable).trans ?_
  exact lintegral_congr fun ω => mean_arrival (packets (X · ω))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The tails are integrable. -/
lemma integrable_tail (pos : ∀ i, 0 < p i) :
    IntegrableOn (fun t : ℝ => 1 - ∏ i, (1 - Real.exp (-(p i * t)))) (Ioi 0) := by
  have dom : IntegrableOn (fun t : ℝ => ∑ i, Real.exp (-(p i : ℝ) * t)) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (pos i)) 0
  refine Integrable.mono' dom (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have b (i : ι) : 0 ≤ 1 - Real.exp (-(p i * t)) ∧ 1 - Real.exp (-(p i * t)) ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (NNReal.coe_nonneg _) (le_of_lt ht)))), sub_le_self _ (Real.exp_pos _).le⟩
  have key : ∀ s : Finset ι, 1 - ∏ i ∈ s, (1 - Real.exp (-(p i * t))) ≤
      ∑ i ∈ s, Real.exp (-(p i : ℝ) * t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_mul]
      have h₁ := Finset.prod_le_one₀ (s := s) (fun j _ => (b j).1) fun j _ => (b j).2
      nlinarith [Real.exp_pos (-(p i * t))]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ => (b j).1) fun j _ => (b j).2))]
  exact key _

/-- The formula for the mean. -/
theorem mean_packets (pos : ∀ i, 0 < p i) (sum : ∑ i, p i = 1) (hX : IsColouring P p X) :
    Integrable (fun ω => (packets (X · ω) : ℝ)) P ∧ ∫ ω, (packets (X · ω) : ℝ) ∂P =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ i, (1 - Real.exp (-(p i * t)))) := by
  have := hX.indep.isProbabilityMeasure
  have := prob_seq one_pos
  have nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - ∏ i, (1 - Real.exp (-(p i * t))) := fun t ht =>
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg _) (le_of_lt ht)))))
      fun i _ => sub_le_self _ (Real.exp_pos _).le)
  refine mean_of_lintegral ((measurable_of_countable _).comp (measurable_packets hX.meas))
    (.of_forall fun _ => Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioi nn) ?_
  refine (lintegral_congr fun ω => ENNReal.ofReal_natCast _).trans ?_
  have m := measurable_time hX.meas
  have pt : ∀ᵐ z ∂(seqLaw 1).prod P, 0 ≤ arrival z.1 (packets (X · z.2)) := by
    filter_upwards [(model one_pos hX).1.good one_pos] with z g
    simpa using g.strictMono.monotone (Nat.zero_le (packets (X · z.2)))
  rw [← mean_time hX.meas, lintegral_eq_lintegral_meas_lt _ pt m.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (integrable_tail pos)
      ((ae_restrict_mem measurableSet_Ioi).mono nn)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  lift t to ℝ≥0 using le_of_lt ht
  exact time_tail pos sum hX t

/-! ### Step 3: equal probabilities -/

/-- The substitution `u = 1 - e^{-t/n}`. -/
lemma equal (n : ℕ) (hn : 0 < n) : ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-(1 / n * t))) ^ n) =
    n * ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : ℝ → ℝ := fun t => 1 - Real.exp (-(1 / n * t))
  have image : f '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have : Real.exp (-(1 / n * t)) < 1 := Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (mul_pos (by positivity) ht))
      exact ⟨sub_pos.mpr this, sub_lt_self _ (Real.exp_pos _)⟩
    · rintro ⟨h₀, h₁⟩
      have l : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
      refine ⟨-(n * Real.log (1 - u)), mem_Ioi.mpr (by nlinarith), ?_⟩
      have : -(1 / (n : ℝ) * -(n * Real.log (1 - u))) = Real.log (1 - u) := by field_simp
      simp only [f, this, Real.exp_log (sub_pos.mpr h₁)]; ring
  have der (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (Real.exp (-(1 / n * t)) * (1 / n)) (Ioi 0) t := by
    have := ((((hasDerivAt_id' t).const_mul (1 / (n : ℝ))).neg).exp).const_sub 1
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.neg_apply]; ring
  have inj : InjOn f (Ioi 0) := by
    intro s _ t _ h
    have := Real.exp_injective (sub_right_injective h)
    have := mul_left_cancel₀ (by positivity : (1 / (n : ℝ)) ≠ 0) (neg_injective this)
    exact this
  have sub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj
    fun u => (n : ℝ) * ∑ k ∈ Finset.range n, u ^ k
  have eq : ∀ t ∈ Ioi (0 : ℝ), |Real.exp (-(1 / n * t)) * (1 / n)| •
      ((n : ℝ) * ∑ k ∈ Finset.range n, f t ^ k) = 1 - (1 - Real.exp (-(1 / n * t))) ^ n := by
    intro t _
    have g := mul_neg_geom_sum (f t) n
    rw [abs_of_pos (by positivity), smul_eq_mul]
    calc _ = Real.exp (-(1 / n * t)) * ∑ k ∈ Finset.range n, f t ^ k := by field_simp
      _ = (1 - f t) * ∑ k ∈ Finset.range n, f t ^ k := by simp [f]
      _ = _ := g
  rw [← setIntegral_congr_fun measurableSet_Ioi eq, ← sub, image, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => (continuous_pow k).intervalIntegrable _ _]
  congr 1
  have shift : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) = ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) := by
    have ico : Finset.Icc 1 n = Finset.Ico (0 + 1) (n + 1) := by ext; simp
    rw [ico, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => 1 / (k : ℝ)) 0 n 1]
  rw [shift]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_pow]; simp

/-- **`x.prob.processes.collector`** (`x.prob.processes.collector.solution`). There are `n` pictures, and
the packet `k` contains the picture `X k`; the pictures of different packets are independent, and `i`
has the probability `p i > 0`. (So `∑ p i = 1`, since each packet contains exactly one picture.)
Then almost surely the collection is complete after finitely many packets, the least such number `K`
has the mean `E(K) = ∫₀^∞ (1 - ∏ (1 - e^{-pᵢt})) dt`, and for `p i = 1/n` this is
`n (1 + 1/2 + ⋯ + 1/n)`. -/
theorem collector {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (p : Fin n → ℝ≥0)
    (pos : ∀ i, 0 < p i) (X : ℕ → Ω → Fin n) (mX : ∀ k, Measurable (X k))
    (indep : iIndepFun X P) (law : ∀ k i, P {ω | X k ω = i} = p i) :
    (∀ᵐ ω ∂P, IsLeast {k | ∀ i, ∃ j < k, X j ω = i} (packets (X · ω))) ∧
    Integrable (fun ω => (packets (X · ω) : ℝ)) P ∧
    ∫ ω, (packets (X · ω) : ℝ) ∂P = ∫ t in Ioi (0 : ℝ), (1 - ∏ i, (1 - Real.exp (-(p i * t)))) ∧
    ((∀ i, p i = 1 / n) → ∫ ω, (packets (X · ω) : ℝ) ∂P = n * ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)) := by
  have := indep.isProbabilityMeasure
  have hX : IsColouring P p X := ⟨mX, law, indep⟩
  have sum : ∑ i, p i = 1 := by
    have h := sum_measure_preimage_singleton (μ := P) (f := X 0) Finset.univ
      fun i _ => mX 0 (measurableSet_singleton i)
    rw [Finset.sum_congr rfl fun i _ => hX.law 0 i] at h
    simp only [Finset.coe_univ, preimage_univ, measure_univ] at h
    exact_mod_cast h
  obtain ⟨i, m⟩ := mean_packets pos sum hX
  refine ⟨(eventually_complete pos sum hX).mono fun ω h => packets_isLeast h, i, m, fun e => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at sum
    · exact h
  rw [m, ← equal n hn]
  simp [e]

end
end Arche.Lessons.Processes.Collector
