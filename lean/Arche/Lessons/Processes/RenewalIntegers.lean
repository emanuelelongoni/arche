import Arche.Lessons.Processes.Renewal
import Arche.Lessons.Processes.RenewalLimit
import Mathlib.MeasureTheory.Function.Floor

/-!
The renewal theorem for integer waiting times: the two equations for the probability `uₙ` of a
renewal at the time `n`, and the statement of all three parts of `prob.processes.renewal`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace Arche.Lessons.Processes.RenewalIntegers
open Shared RenewalLimit
noncomputable section

/-- `n` is one of the numbers `0, S₁, S₂, …` -/
def Hits (x : ℕ → ℕ) (n : ℕ) : Prop := ∃ j, ∑ i ∈ range j, x i = n

lemma measurableSet_hits (n : ℕ) : MeasurableSet {x | Hits x n} := by
  have : {x | Hits x n} = ⋃ j, {x : ℕ → ℕ | ∑ i ∈ range j, x i = n} := by ext x; simp [Hits]
  rw [this]
  exact .iUnion fun j => (Finset.measurable_sum _ fun i _ => measurable_pi_apply i :
    Measurable fun x : ℕ → ℕ => ∑ i ∈ range j, x i) (measurableSet_singleton n)

/-- A first waiting time followed by a sequence of waiting times. -/
def cons (z : ℕ × (ℕ → ℕ)) : ℕ → ℕ
  | 0 => z.1
  | i + 1 => z.2 i

/-- The value of the first time: `n ≥ 1` is hit if `T₁ = a ≤ n` and the later times hit `n - a`. -/
lemma hits_cons (z : ℕ × (ℕ → ℕ)) {n : ℕ} (hn : 1 ≤ n) :
    Hits (cons z) n ↔ z.1 ≤ n ∧ Hits z.2 (n - z.1) := by
  have e (j : ℕ) : ∑ i ∈ range (j + 1), cons z i = z.1 + ∑ i ∈ range j, z.2 i := by
    rw [sum_range_succ']; simp only [cons]; exact add_comm _ _
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero => simp at hj; omega
    | succ j => rw [e] at hj; exact ⟨by omega, j, by omega⟩
  · rintro ⟨h, j, hj⟩
    exact ⟨j + 1, by rw [e]; omega⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℕ}

/-- Independent equally distributed waiting times `1, 2, 3, …` -/
structure Integers (P : Measure Ω) (X : ℕ → Ω → ℕ) : Prop where
  meas : ∀ i, Measurable (X i)
  pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω
  ident : ∀ i, IdentDistrib (X i) (X 0) P P
  indep : iIndepFun X P

namespace Integers
variable (h : Integers P X)
include h

lemma set (n : ℕ) : MeasurableSet {ω | Hits (fun i => X i ω) n} :=
  (measurable_pi_iff.mpr h.meas) (measurableSet_hits n)

lemma prob_tsum : ∑' k, P {ω | X 0 ω = k} = 1 := by
  have := h.indep.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (h.meas 0).aemeasurable).mpr ‹_›
  have e := lintegral_countable' (μ := P.map (X 0)) fun _ => 1
  simp only [lintegral_const, measure_univ, one_mul] at e
  rw [e]
  exact tsum_congr fun k => (Measure.map_apply (h.meas 0) (measurableSet_singleton k)).symm

/-- Step 3, first equation: consider the value of `T₁`. -/
lemma first {n : ℕ} (hn : 1 ≤ n) : P {ω | Hits (fun i => X i ω) n} =
    ∑ k ∈ range (n + 1), P {ω | X 0 ω = k} * P {ω | Hits (fun i => X i ω) (n - k)} := by
  have := h.indep.isProbabilityMeasure
  let ν := P.map (X 0)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (h.meas 0).aemeasurable).mpr ‹_›
  let L : Measure (ℕ → ℕ) := Measure.infinitePi fun _ => ν
  have mX : Measurable fun ω i => X i ω := measurable_pi_iff.mpr h.meas
  have eL : P.map (fun ω i => X i ω) = L := by
    rw [h.indep.map_fun_eq_infinitePi_map h.meas]; simp only [(h.ident _).map_eq]; rfl
  have tr (n : ℕ) : P {ω | Hits (fun i => X i ω) n} = L {x | Hits x n} := by
    rw [← eL, Measure.map_apply mX (measurableSet_hits n)]; rfl
  obtain ⟨mc, c⟩ := split_one ν (f := cons) (a := 0) (b := Nat.succ) Nat.succ_injective
    (fun k => (Nat.succ_ne_zero k).symm) (fun i => by cases i <;> simp) (fun _ => rfl)
    fun _ _ => rfl
  simp only [tr]
  nth_rw 1 [show L = _ from c.symm]
  rw [Measure.map_apply mc (measurableSet_hits n), Measure.prod_apply (mc (measurableSet_hits n)),
    lintegral_countable', tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k hk => ?_
    rw [mul_comm, show ν {k} = P {ω | X 0 ω = k} from
      Measure.map_apply (h.meas 0) (measurableSet_singleton k)]
    congr 2
    ext y
    simpa [Nat.lt_succ_iff.mp (mem_range.mp hk)] using hits_cons (k, y) hn
  · intro k hk
    have : ¬ k ≤ n := fun e => hk (mem_range.mpr (by omega))
    have : Prod.mk k ⁻¹' (cons ⁻¹' {x | Hits x n}) = ∅ := by
      ext y
      simpa [this] using hits_cons (k, y) hn
    rw [this, measure_empty, zero_mul]

/-- Step 3, second equation: consider the last of the numbers `0, S₁, …` that is at most `n`. -/
lemma second (n : ℕ) :
    ∑ k ∈ range (n + 1), P {ω | k < X 0 ω} * P {ω | Hits (fun i => X i ω) (n - k)} = 1 := by
  have := h.indep.isProbabilityMeasure
  let s : ℕ → Ω → ℕ := fun j ω => ∑ i ∈ range j, X i ω
  have ms (j : ℕ) : Measurable (s j) := Finset.measurable_sum _ fun i _ => h.meas i
  have inc {ω : Ω} (hω : ∀ i, 0 < X i ω) : StrictMono fun j => s j ω :=
    strictMono_nat_of_lt_succ fun j => by simp only [s, sum_range_succ]; linarith [hω j]
  have mA (j m : ℕ) : MeasurableSet {ω | s j ω = m} := ms j (measurableSet_singleton m)
  have mB (j k : ℕ) : MeasurableSet {ω | k < X j ω} := h.meas j measurableSet_Ioi
  -- `u_m` is the sum of the probabilities of `S_j = m`
  have hu (m : ℕ) : P {ω | Hits (fun i => X i ω) m} = ∑' j, P {ω | s j ω = m} := by
    have e : {ω | Hits (fun i => X i ω) m} = ⋃ j, {ω | s j ω = m} := by ext ω; simp [Hits, s]
    rw [e, measure_iUnion₀ (fun i j hij => ?_) fun j => (mA j m).nullMeasurableSet]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (ae_all_iff.mpr h.pos))
    exact fun hp => hij ((inc hp).injective (hω.1.trans hω.2.symm))
  -- the last number is `n - k = S_j` exactly if `S_j = n - k` and `T_{j+1} > k`
  have disj : P (⋃ z : ℕ × range (n + 1), {ω | s z.1 ω = n - z.2} ∩ {ω | (z.2 : ℕ) < X z.1 ω}) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_congr ?_
    filter_upwards [ae_all_iff.mpr h.pos] with ω hω
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have ex : ∃ j, n < s j ω := ⟨n + 1, (inc hω).id_le (n + 1)⟩
    classical
    have p0 : Nat.find ex ≠ 0 := fun e => by
      have := Nat.find_spec ex
      rw [e] at this
      simp [s] at this
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero p0
    have a : s j ω ≤ n := not_lt.mp (Nat.find_min ex (by omega))
    have b := Nat.find_spec ex
    rw [hj] at b
    simp only [s, sum_range_succ, Nat.succ_eq_add_one] at a b
    refine Set.mem_iUnion.mpr ⟨(j, ⟨n - s j ω, mem_range.mpr (by omega)⟩), ?_, ?_⟩
    · simp only [s, Set.mem_ofPred_eq]; omega
    · simp only [s, Set.mem_ofPred_eq]; omega
  rw [measure_iUnion₀, tsum_prod', tsum_comm] at disj
  · rw [tsum_fintype, ← sum_coe_sort (range (n + 1))] at *
    refine Eq.trans ?_ disj
    refine sum_congr rfl fun k _ => ?_
    rw [hu, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    have i := (h.indep.indepFun_sum_range_succ h.meas j).measure_inter_preimage_eq_mul
      {n - (k : ℕ)} (Set.Ioi (k : ℕ)) (measurableSet_singleton _) measurableSet_Ioi
    have e₁ : (∑ i ∈ range j, X i) ⁻¹' {n - (k : ℕ)} = {ω | s j ω = n - k} := by
      ext ω; simp [s]
    rw [e₁] at i
    refine Eq.trans ?_ i.symm
    rw [mul_comm]
    congr 1
    exact ((h.ident j).measure_mem_eq (s := Set.Ioi (k : ℕ)) measurableSet_Ioi).symm
  · rintro ⟨i, k⟩ ⟨j, l⟩ hij
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (ae_all_iff.mpr h.pos))
    intro hp
    obtain ⟨⟨a, b⟩, c, d⟩ := hω
    have hk := mem_range.mp k.2
    have hl := mem_range.mp l.2
    simp only [Set.mem_ofPred_eq] at a b c d
    have up (i j : ℕ) (hij : i < j) : s i ω + X i ω ≤ s j ω := by
      have := (inc hp).monotone (Nat.succ_le_of_lt hij)
      simpa [s, sum_range_succ] using this
    rcases lt_trichotomy i j with g | g | g
    · have := up i j g; omega
    · subst g
      have e : n - (k : ℕ) = n - l := a.symm.trans c
      exact hij (Prod.ext rfl (Subtype.ext (show (k : ℕ) = l by omega)))
    · have := up j i g; omega
  · exact fun z => ((mA _ _).inter (mB _ _)).nullMeasurableSet

/-- All data of step 3 together. The mean is `∑ P(T₁ > k)`. -/
lemma renews (fin : ∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂P ≠ ∞)
    (gcd : ∀ d : ℕ, (∀ k, P {ω | X 0 ω = k} ≠ 0 → d ∣ k) → d = 1) :
    Renews (fun k => P.real {ω | X 0 ω = k}) (fun k => P.real {ω | k < X 0 ω})
      (fun n => P.real {ω | Hits (fun i => X i ω) n}) (∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂P).toReal := by
  have := h.indep.isProbabilityMeasure
  have tails : ∑' k, P {ω | k < X 0 ω} = ∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂P := by
    have ms (k : ℕ) : MeasurableSet {ω | k < X 0 ω} := h.meas 0 measurableSet_Ioi
    simp only [← lintegral_indicator_one (ms _)]
    rw [← lintegral_tsum fun k => (measurable_one.indicator (ms k)).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [tsum_eq_sum (s := range (X 0 ω)) fun k hk => by simpa using hk]
    rw [sum_congr rfl fun k hk => Set.indicator_of_mem
      (show ω ∈ {ω | k < X 0 ω} from mem_range.mp hk) (1 : Ω → ℝ≥0∞)]
    simp
  refine ⟨fun _ => measureReal_nonneg, ?_, ?_, fun d hd => gcd d fun k hk => hd k ?_,
    fun _ => measureReal_nonneg, ?_, fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩,
    fun n hn => ?_, fun n => ?_⟩
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    refine .inl (measure_mono_null (fun ω hω => ?_) (ae_iff.mp (h.pos 0)))
    exact fun e => e.ne' hω
  · have := ENNReal.hasSum_toReal (f := fun k => P {ω | X 0 ω = k}) (by simp [h.prob_tsum])
    rw [← ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _, h.prob_tsum] at this
    exact this
  · exact ENNReal.toReal_pos hk (measure_ne_top _ _)
  · have := ENNReal.hasSum_toReal (f := fun k => P {ω | k < X 0 ω}) (by rwa [tails])
    rw [← ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _, tails] at this
    exact this
  · simp only [measureReal_def]
    rw [h.first hn, ENNReal.toReal_sum fun k _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul]
  · have := congrArg ENNReal.toReal (h.second n)
    rw [ENNReal.toReal_sum fun k _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)] at this
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_one, measureReal_def] using this

end Integers

/-- **`prob.processes.renewal`**, all three parts (`prob.processes.renewal.proof`). The waiting times
`T i > 0` are independent with the same distribution, and `mean P T` is their mean in `(0, ∞]`.
In (c) the times are integers, the mean is finite, and the possible values have no common divisor. -/
theorem renewal {T : ℕ → Ω → ℝ} (h : Times P T) :
    (∀ᵐ ω ∂P, (∀ t : ℝ, {n | 1 ≤ n ∧ arrival (fun i => T i ω) n ≤ t}.Finite) ∧
      Tendsto (fun t : ℝ => count (fun i => T i ω) t / t) atTop
        (𝓝 (Renewal.mean P T)⁻¹.toReal)) ∧
    ((∀ t : ℝ, 0 ≤ t → Integrable (fun ω => (count (fun i => T i ω) t : ℝ)) P) ∧
      Tendsto (fun t : ℝ => (∫ ω, (count (fun i => T i ω) t : ℝ) ∂P) / t) atTop
        (𝓝 (Renewal.mean P T)⁻¹.toReal)) ∧
    ((∀ i, ∀ᵐ ω ∂P, ∃ k : ℕ, T i ω = k) → Renewal.mean P T ≠ ∞ →
      (∀ d : ℕ, (∀ k : ℕ, P {ω | T 0 ω = k} ≠ 0 → d ∣ k) → d = 1) →
      Tendsto (fun n : ℕ => P.real {ω | ∃ j, arrival (fun i => T i ω) j = n}) atTop
        (𝓝 (Renewal.mean P T)⁻¹.toReal)) := by
  refine ⟨Renewal.almost_surely h, Renewal.in_mean h, fun int fin gcd => ?_⟩
  let X : ℕ → Ω → ℕ := fun i ω => ⌊T i ω⌋₊
  have eX (i : ℕ) : ∀ᵐ ω ∂P, T i ω = X i ω := by
    filter_upwards [int i] with ω ⟨k, hk⟩
    simp [X, hk]
  have hX : Integers P X :=
    { meas := fun i => Nat.measurable_floor.comp (h.meas i)
      pos := fun i => by
        filter_upwards [eX i, h.pos i] with ω e p
        rw [e] at p; exact_mod_cast p
      ident := fun i => (h.ident i).comp Nat.measurable_floor
      indep := h.indep.comp (fun _ => Nat.floor) fun _ => Nat.measurable_floor }
  have m : ∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂P = Renewal.mean P T := by
    refine lintegral_congr_ae ?_
    filter_upwards [eX 0] with ω e
    rw [e, ENNReal.ofReal_natCast]
  have l := RenewalLimit.limit (hX.renews (m ▸ fin) fun d hd => gcd d fun k hk => hd k ?_)
  · rw [m, ← ENNReal.toReal_inv] at l
    refine l.congr fun n => measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr eX] with ω e
    refine exists_congr fun j => ?_
    simp only [arrival, e]
    exact_mod_cast Iff.rfl
  · rwa [measure_congr (?_ : {ω | X 0 ω = k} =ᵐ[P] {ω | T 0 ω = k})]
    filter_upwards [eX 0] with ω e
    simp only [e]
    exact Nat.cast_inj.symm
end
end Arche.Lessons.Processes.RenewalIntegers
