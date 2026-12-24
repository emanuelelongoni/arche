import Arche.Lessons.Processes.Colours

/-!
Preparation for the converse in `prob.processes.thinning`: a Poisson process with independent colours
on a product space, and the colours of its events as functions of the paths of the red and of the
blue events at rational times.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Arche.Lessons.Processes.ReadColours
open Shared Poisson Jumps Colours
noncomputable section

variable {r : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-! ### A Poisson process with independent colours -/

section
variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] {q : ι → ℝ≥0}

/-- Only the joint distribution of the colours matters. -/
lemma colouring_of_map_eq {C : ℕ → Ω → ι} {C' : ℕ → Ω' → ι} (hC : IsColouring P q C)
    (m : ∀ k, Measurable (C' k))
    (h : P'.map (fun ω k => C' k ω) = P.map fun ω k => C k ω) : IsColouring P' q C' := by
  have := hC.indep.isProbabilityMeasure
  have mm := measurable_pi_iff.mpr hC.meas
  have mm' := measurable_pi_iff.mpr m
  have : IsProbabilityMeasure P' := by
    rw [← Measure.isProbabilityMeasure_map_iff mm'.aemeasurable, h]
    exact (Measure.isProbabilityMeasure_map_iff mm.aemeasurable).mpr this
  have one (k : ℕ) : P'.map (C' k) = P.map (C k) := by
    have := congrArg (Measure.map fun c : ℕ → ι => c k) h
    rwa [Measure.map_map (measurable_pi_apply k) mm', Measure.map_map (measurable_pi_apply k) mm]
      at this
  refine ⟨m, fun k i => ?_, ?_⟩
  · rw [← Measure.map_apply (m k) (measurableSet_singleton i), one,
      Measure.map_apply (hC.meas k) (measurableSet_singleton i), hC.law]
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map m, h,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hC.meas).mp hC.indep]
    simp only [one]

/-- A Poisson process beside given colours, on the product space. -/
lemma model (hr : 0 < r) {C : ℕ → Ω → ι} (hC : IsColouring P q C) :
    Waiting ((seqLaw r).prod P) r (fun i ω => ω.1 i) ∧
    IsColouring ((seqLaw r).prod P) q (fun k ω => C k ω.2) ∧
    IndepFun (fun ω => ω.1) (fun ω k => C k ω.2) ((seqLaw r).prod P) := by
  have := prob_seq hr
  have := hC.indep.isProbabilityMeasure
  have mm := measurable_pi_iff.mpr hC.meas
  refine ⟨.of_map_eq hr (fun i => (measurable_pi_apply i).comp measurable_fst) ?_,
    colouring_of_map_eq hC (fun k => (hC.meas k).comp measurable_snd) ?_, ?_⟩
  · exact measurePreserving_fst.map_eq
  · have := Measure.map_map (μ := (seqLaw r).prod P) mm measurable_snd
    rw [measurePreserving_snd.map_eq] at this
    exact this.symm
  · exact indepFun_prod (X := id) (Y := fun ω k => C k ω) measurable_id mm

end

/-! ### The colours as functions of the paths -/

/-- All Poisson processes with the rate `r` have the same joint distribution at rational times. -/
lemma rational_law {N : ℝ≥0 → Ω → ℕ} (hN : IsPoisson P r N) :
    P.map (fun ω => rational fun t => N t ω) =
      (seqLaw r).map fun x => rational fun t => count x t := by
  obtain ⟨T, w, ae⟩ := hN
  rw [← w.map_eq, Measure.map_map (measurable_rational fun t => measurable_count t)
    (measurable_pi_iff.mpr w.meas)]
  exact Measure.map_congr (ae.mono fun ω h => funext fun q => h q)

/-- The colours as a function of the paths of the red and the blue events at rational times: the
event with the number `k + 1` is red if the red path increases while the sum goes from `k` to
`k + 1`. -/
def read (y : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ)) (k : ℕ) : Bool :=
  haveI := Classical.propDecidable
  decide (∃ a b : ℚ≥0, y.1 a + y.2 a = k ∧ y.1 b + y.2 b = k + 1 ∧ y.1 b = y.1 a + 1)

lemma read_iff {y : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ)} {k : ℕ} : read y k = true ↔
    ∃ a b : ℚ≥0, y.1 a + y.2 a = k ∧ y.1 b + y.2 b = k + 1 ∧ y.1 b = y.1 a + 1 := by simp [read]

lemma measurable_red (a : ℚ≥0) : Measurable fun y : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) => y.1 a :=
  (measurable_pi_apply a).comp measurable_fst

lemma measurable_blue (a : ℚ≥0) : Measurable fun y : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) => y.2 a :=
  (measurable_pi_apply a).comp measurable_snd

lemma measurable_read : Measurable read := by
  refine measurable_pi_iff.mpr fun k => measurable_to_bool ?_
  have : (fun y => read y k) ⁻¹' {true} = ⋃ a : ℚ≥0, ⋃ b : ℚ≥0, {y | y.1 a + y.2 a = k} ∩
      ({y | y.1 b + y.2 b = k + 1} ∩ {y | y.1 b = y.1 a + 1}) := by
    ext y; simp [read_iff]
  rw [this]
  have s (a : ℚ≥0) := (measurable_red a).add (measurable_blue a)
  exact .iUnion fun a => .iUnion fun b => (measurableSet_eq_fun (s a) measurable_const).inter
    ((measurableSet_eq_fun (s b) measurable_const).inter
      (measurableSet_eq_fun (measurable_red b) ((measurable_red a).add measurable_const)))

/-- The number of the events of one colour among the first `n`. -/
def among (c : ℕ → Bool) (i : Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun k => c k = i).card

lemma among_succ (c : ℕ → Bool) (i : Bool) (n : ℕ) :
    among c i (n + 1) = among c i n + if c n = i then 1 else 0 := by
  simp only [among, Finset.card_filter, Finset.sum_range_succ]

lemma among_add (c : ℕ → Bool) (n : ℕ) : among c true n + among c false n = n := by
  induction n with
  | zero => simp [among]
  | succ n ih => rw [among_succ, among_succ]; cases c n <;> simp <;> omega

/-- For coloured events this gives back the colours. -/
lemma read_eq {x : ℕ → ℝ} (h : Good x) (c : ℕ → Bool) :
    read (rational fun t => among c true (count x t), rational fun t => among c false (count x t))
      = c := by
  have time (k : ℕ) : ∃ a : ℚ≥0, count x (a : ℝ≥0) = k := by
    have nn : 0 ≤ arrival x k := by simpa using h.strictMono.monotone (Nat.zero_le k)
    obtain ⟨a, h₁, h₂⟩ := rational_between nn (h.strictMono (Nat.lt_succ_self k))
    exact ⟨a, (count_eq h (NNReal.coe_nonneg _) k).mpr ⟨h₁.le, h₂⟩⟩
  funext k
  rw [Bool.eq_iff_iff, read_iff]
  simp only [rational, among_add]
  constructor
  · rintro ⟨a, b, h₁, h₂, h₃⟩
    rw [h₁, h₂, among_succ] at h₃
    by_contra hc
    simp [hc] at h₃
  · intro hc
    obtain ⟨a, ha⟩ := time k
    obtain ⟨b, hb⟩ := time (k + 1)
    exact ⟨a, b, ha, hb, by rw [ha, hb, among_succ, hc]; simp⟩

end
end Arche.Lessons.Processes.ReadColours
