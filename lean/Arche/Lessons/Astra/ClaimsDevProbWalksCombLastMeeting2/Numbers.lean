import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Bell

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Numbers

def weight (h : ℕ) : ℚ := 1 / (max 1 h : ℕ)

theorem addTheWeights :
    4 + 5 + 3 + 2 = (14 : ℕ) ∧
    4 * weight 4 = 1 ∧ 5 * weight 10 = 1 / 2 ∧
    3 * weight 2 = 3 / 2 ∧ 2 * weight 0 = 2 ∧
    4 * weight 4 + 5 * weight 10 + 3 * weight 2 + 2 * weight 0 = 5 := by
  norm_num [weight, max_def]

def height (place : ℤ) : ℕ := min place.natAbs (place - 1).natAbs

def crosses (a b : ℤ) : Bool := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))

def route : List ℤ := [0, 1, 2, 1, 0, -1, 0, 1]

theorem readTheHeight :
    route[2]?.map height = some 1 ∧ route[4]?.map height = some 0 ∧
    route[5]?.map height = some 1 ∧
    ((route.zip route.tail).map fun edge => crosses edge.1 edge.2) =
      [true, false, false, true, false, false, true] ∧
    (route.zip route.tail).countP (fun edge => crosses edge.1 edge.2) = 3 := by
  decide

noncomputable section

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Index the possible moments after midnight starting at 0. -/
def fromTime (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, if n ≤ k then w k ω else 0

/-- A past event is determined by the flashes and their weights strictly before n. -/
def Past (A : ℕ → Set Ω) (w : ℕ → Ω → ℝ) (n : ℕ) (E : Set Ω) : Prop :=
  ∀ x y, (∀ k < n, (x ∈ A k ↔ y ∈ A k) ∧ w k x = w k y) → (x ∈ E ↔ y ∈ E)

/-- The promise concerns each flash and every past event. Multiplying the
conditional inequality by the probability of the event avoids division by zero. -/
structure Lamp (P : Measure Ω) (A : ℕ → Set Ω) (w : ℕ → Ω → ℝ) : Prop where
  events : ∀ n, MeasurableSet (A n)
  dark : ∀ n ω, ω ∉ A n → w n ω = 0
  finite : Integrable (fromTime w 0) P
  promise : ∀ n E, MeasurableSet E → Past A w n E →
    P.real (A n ∩ E) / 10 ≤ ∫ ω in A n ∩ E, fromTime w n ω ∂P

/-- Add up the first-flash estimates. The integrals, including that of the
constant one tenth, are countably additive on this partition. -/
theorem first_estimate {ι : Type*} [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ι → Set Ω) (hm : ∀ i, MeasurableSet (F i))
    (hd : Pairwise (Function.onFun Disjoint F)) (W : Ω → ℝ) (hi : Integrable W P)
    (out : ∀ ω ∉ ⋃ i, F i, W ω = 0)
    (low : ∀ i, P.real (F i) / 10 ≤ ∫ ω in F i, W ω ∂P) :
    P.real (⋃ i, F i) / 10 ≤ ∫ ω, W ω ∂P := by
  have a := hasSum_integral_iUnion hm hd
    (integrable_const (μ := P) (1 / 10 : ℝ)).integrableOn
  simp only [setIntegral_const, smul_eq_mul, mul_one_div] at a
  have b := hasSum_integral_iUnion hm hd hi.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out] at b
  exact hasSum_le low a b

/-- The extra information used at moment n is simply that all earlier moments
were dark. On this event the tail starting at n is the entire weight. -/
theorem lamp_bound (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (w : ℕ → Ω → ℝ) (h : Lamp P A w)
    (mean : (∫ ω, fromTime w 0 ω ∂P) = 1 / 1000) :
    P.real (⋃ n, A n) ≤ 1 / 100 := by
  have outside (ω : Ω) (ho : ω ∉ ⋃ n, disjointed A n) : fromTime w 0 ω = 0 := by
    rw [iUnion_disjointed] at ho
    have e (n : ℕ) := h.dark n ω (fun m => ho (mem_iUnion.mpr ⟨n,m⟩))
    simp [fromTime,e]
  have low (n : ℕ) :
      P.real (disjointed A n) / 10 ≤ ∫ ω in disjointed A n, fromTime w 0 ω ∂P := by
    let E := ⋂ k < n, (A k)ᶜ
    have me : MeasurableSet E :=
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (h.events k).compl
    have mem (ω : Ω) : ω ∈ E ↔ ∀ k < n, ω ∉ A k := by simp [E]
    have past : Past A w n E := by
      intro x y same
      rw [mem,mem]
      exact forall_congr' fun k => forall_congr' fun hk => not_congr (same k hk).1
    rw [disjointed_eq_inter_compl]
    refine (h.promise n E me past).trans_eq (setIntegral_congr_fun ((h.events n).inter me) ?_)
    intro ω hw
    apply tsum_congr
    intro k
    by_cases le : n ≤ k
    · simp [le]
    · have lt := lt_of_not_ge le
      simp [le,h.dark k ω ((mem ω).mp hw.2 k lt)]
  have total := first_estimate P _ (MeasurableSet.disjointed h.events)
    (disjoint_disjointed A) _ h.finite outside low
  rw [iUnion_disjointed, mean] at total
  linarith

/-- Use the uniform draw of the bell exercise. The lamp can flash only
at the first opportunity and does so exactly when the draw is below 1/100. -/
def singleEvent (n : ℕ) : Set ℝ := if n = 0 then Bell.rings 99 else ∅

def singleWeight (n : ℕ) : ℝ → ℝ :=
  (singleEvent n).indicator (fun _ => 1/10)

theorem one_total : fromTime singleWeight 0 = (Bell.rings 99).indicator (fun _ => 1/10) := by
  ext ω
  have e (k : ℕ) : singleWeight k ω =
      if k = 0 then (Bell.rings 99).indicator (fun _ => (1:ℝ)/10) ω else 0 := by
    by_cases h : k = 0 <;> simp [singleWeight, singleEvent, h]
  simp [fromTime,e]

theorem single_lamp : Lamp Bell.law singleEvent singleWeight := by
  have ms : MeasurableSet (Bell.rings 99) := measurableSet_Iio
  have prob : IsProbabilityMeasure Bell.law := ⟨by
    simp [Bell.law, Real.volume_Icc]⟩
  refine ⟨fun n => ?_, fun n ω h => indicator_of_notMem h _, ?_, ?_⟩
  · unfold singleEvent
    split
    · exact ms
    · exact MeasurableSet.empty
  · rw [one_total]
    exact (integrable_const _).indicator ms
  · intro n E me _
    by_cases z : n = 0
    · subst n
      rw [one_total, singleEvent, ite_eq_left rfl]
      have eq : EqOn ((Bell.rings 99).indicator (fun _ => (1:ℝ)/10))
          (fun _ => (1:ℝ)/10) (Bell.rings 99 ∩ E) :=
        fun _ h => indicator_of_mem h.1 _
      rw [setIntegral_congr_fun (ms.inter me) eq, setIntegral_const, smul_eq_mul, mul_one_div]
    · simp [singleEvent,z]

theorem single_chance : Bell.law.real (Bell.rings 99) = 1/100 := by
  rw [Measure.real_def, Bell.oneThrow.1, ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-- The probability bound is sharp. The second conjunct checks a concrete
one-flash probability law, its weight, its promise, and its expectation. -/
theorem whatIsLeft :
    (∀ (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω) (w : ℕ → Ω → ℝ),
      Lamp P A w → (∫ ω, fromTime w 0 ω ∂P) = 1/1000 → P.real (⋃ n, A n) ≤ 1/100) ∧
    IsProbabilityMeasure Bell.law ∧ Lamp Bell.law singleEvent singleWeight ∧
    (∀ n, n ≠ 0 → singleEvent n = ∅) ∧
    (∀ ω ∈ singleEvent 0, singleWeight 0 ω = 1/10) ∧
    (∫ ω, fromTime singleWeight 0 ω ∂Bell.law) = 1/1000 ∧
    Bell.law.real (⋃ n, singleEvent n) = 1/100 := by
  refine ⟨fun P _ => lamp_bound P, ⟨by simp [Bell.law, Real.volume_Icc]⟩, single_lamp,
    fun n hn => ite_eq_right hn, fun ω h => indicator_of_mem h _, ?_, ?_⟩
  · rw [one_total, integral_indicator_const _ (show MeasurableSet (Bell.rings 99) from
      measurableSet_Iio), smul_eq_mul, single_chance]
    norm_num
  · have eq : (⋃ n, singleEvent n) = Bell.rings 99 := by
      refine Subset.antisymm (iUnion_subset fun n => ?_) (subset_iUnion_of_subset 0 ?_)
      · unfold singleEvent
        split <;> simp
      · simp [singleEvent]
    rw [eq, single_chance]

end

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Numbers
