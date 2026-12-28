import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Tactic

/-! The words of `ana.recurrence.words`: visits, return time, first arrival.
That `T` preserves `μ` is Mathlib's `MeasurePreserving T μ μ`; the space of all points that visit `A`
is `visitors T A`. The times are elements of `ℕ∞`, and `(r : ℝ≥0∞)` is used under an integral. -/

namespace Arche.Lessons.Next.N14Return.Words

open MeasureTheory Set
open scoped ENNReal

/-- The least `n` with `P n`, and `⊤` if there is none. -/
noncomputable def firstTime (P : ℕ → Prop) : ℕ∞ := ⨅ (n : ℕ) (_ : P n), (n : ℕ∞)

theorem lt_firstTime {P : ℕ → Prop} {n : ℕ} :
    (n : ℕ∞) < firstTime P ↔ ∀ i ≤ n, ¬ P i := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top n), firstTime]
  simp only [le_iInf_iff]
  constructor
  · intro h i hi hP
    have : n + 1 ≤ i := by exact_mod_cast h i hP
    omega
  · intro h i hP
    have : n + 1 ≤ i := by
      by_contra hc
      exact h i (by omega) hP
    exact_mod_cast this

theorem firstTime_eq_top {P : ℕ → Prop} : firstTime P = ⊤ ↔ ∀ n, ¬ P n := by
  simp [firstTime]

theorem firstTime_eq_coe {P : ℕ → Prop} {n : ℕ} :
    firstTime P = n ↔ P n ∧ ∀ i < n, ¬ P i := by
  have le_of : P n → firstTime P ≤ n := fun h => iInf₂_le n h
  constructor
  · intro h
    have hlt : ∀ i < n, ¬ P i := fun i hi =>
      lt_firstTime.1 (by rw [h]; exact_mod_cast hi) i le_rfl
    refine ⟨?_, hlt⟩
    by_contra hn
    have : (n : ℕ∞) < firstTime P := lt_firstTime.2 fun i hi => by
      rcases hi.lt_or_eq with h' | rfl
      · exact hlt i h'
      · exact hn
    exact this.ne' h
  · rintro ⟨hn, hlt⟩
    refine le_antisymm (le_of hn) ?_
    exact le_iInf₂ fun i hi => by
      have : n ≤ i := by
        by_contra hc
        exact hlt i (by omega) hi
      exact_mod_cast this

variable {X : Type*}

/-- The return time `r_A(x)`: the least `n ≥ 1` with `T^n(x) ∈ A`, and `⊤` if there is none.
It is defined for every `x`; the text uses it for `x ∈ A`. -/
noncomputable def retTime (T : X → X) (A : Set X) (x : X) : ℕ∞ :=
  firstTime fun n => 1 ≤ n ∧ T^[n] x ∈ A

/-- The first arrival: the least `n ≥ 0` with `T^n(x) ∈ A`, and `⊤` if there is none. -/
noncomputable def arrTime (T : X → X) (A : Set X) (x : X) : ℕ∞ :=
  firstTime fun n => T^[n] x ∈ A

/-- The points that visit `A` at some time `n ≥ 0`. -/
def visitors (T : X → X) (A : Set X) : Set X := ⋃ n : ℕ, T^[n] ⁻¹' A

theorem mem_visitors {T : X → X} {A : Set X} {x : X} :
    x ∈ visitors T A ↔ ∃ n : ℕ, T^[n] x ∈ A := by simp [visitors]

theorem lt_retTime {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    (n : ℕ∞) < retTime T A x ↔ ∀ i, 1 ≤ i → i ≤ n → T^[i] x ∉ A := by
  rw [retTime, lt_firstTime]
  exact ⟨fun h i h1 hi hA => h i hi ⟨h1, hA⟩, fun h i hi hA => h i hA.1 hi hA.2⟩

theorem retTime_eq_coe {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    retTime T A x = n ↔ 1 ≤ n ∧ T^[n] x ∈ A ∧ ∀ i, 1 ≤ i → i < n → T^[i] x ∉ A := by
  rw [retTime, firstTime_eq_coe]
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun i h1 hi hA => h.2 i hi ⟨h1, hA⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun i hi hA => h.2.2 i hA.1 hi hA.2⟩⟩

theorem retTime_eq_top {T : X → X} {A : Set X} {x : X} :
    retTime T A x = ⊤ ↔ ∀ i, 1 ≤ i → T^[i] x ∉ A := by
  rw [retTime, firstTime_eq_top]
  exact ⟨fun h i h1 hA => h i ⟨h1, hA⟩, fun h i hA => h i hA.1 hA.2⟩

theorem one_le_retTime (T : X → X) (A : Set X) (x : X) : 1 ≤ retTime T A x := by
  have h : ((0 : ℕ) : ℕ∞) < retTime T A x := lt_retTime.2 fun i h1 h2 => by omega
  exact Order.one_le_iff_pos.2 (by simpa using h)

theorem lt_arrTime {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    (n : ℕ∞) < arrTime T A x ↔ ∀ i ≤ n, T^[i] x ∉ A := lt_firstTime

theorem arrTime_eq_coe {T : X → X} {A : Set X} {x : X} {n : ℕ} :
    arrTime T A x = n ↔ T^[n] x ∈ A ∧ ∀ i < n, T^[i] x ∉ A := firstTime_eq_coe

theorem arrTime_eq_top {T : X → X} {A : Set X} {x : X} :
    arrTime T A x = ⊤ ↔ x ∉ visitors T A := by
  rw [arrTime, firstTime_eq_top, mem_visitors, not_exists]

/-- A number `r` in `ℕ∞` is the number of the integers `n ≥ 0` with `n < r`. -/
theorem coe_eq_tsum (r : ℕ∞) :
    (r : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < r then 1 else 0 := by
  induction r using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by simpa using hn)]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))
      (fun n hn => by simpa using hn)]
    simp

section Measure

variable [MeasurableSpace X] {T : X → X} {A : Set X}

theorem measurableSet_visitors (hT : Measurable T) (hA : MeasurableSet A) :
    MeasurableSet (visitors T A) :=
  MeasurableSet.iUnion fun n => hT.iterate n hA

/-- Outside `A` at the times `1, …, n`. -/
theorem measurableSet_lt_retTime (hT : Measurable T) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {x | (n : ℕ∞) < retTime T A x} := by
  simp only [lt_retTime, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (hT.iterate i hA).compl

theorem measurableSet_lt_arrTime (hT : Measurable T) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {x | (n : ℕ∞) < arrTime T A x} := by
  simp only [lt_arrTime, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hT.iterate i hA).compl

theorem measurable_of_lt {f : X → ℕ∞} (h : ∀ n : ℕ, MeasurableSet {x | (n : ℕ∞) < f x}) :
    Measurable fun x => (f x : ℝ≥0∞) := by
  simp only [coe_eq_tsum]
  simp only [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun n _ =>
    Measurable.ite (h n) measurable_const measurable_const

theorem measurable_retTime (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable fun x => (retTime T A x : ℝ≥0∞) :=
  measurable_of_lt (measurableSet_lt_retTime hT hA)

theorem measurable_arrTime (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable fun x => (arrTime T A x : ℝ≥0∞) :=
  measurable_of_lt (measurableSet_lt_arrTime hT hA)

/-- The integral of a time is the sum of the measures of the sets on which it exceeds `n`. -/
theorem lintegral_time (μ : Measure X) {f : X → ℕ∞}
    (h : ∀ n : ℕ, MeasurableSet {x | (n : ℕ∞) < f x}) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {x | (n : ℕ∞) < f x} := by
  simp only [coe_eq_tsum]
  rw [lintegral_tsum fun n =>
    (Measurable.ite (h n) measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [← lintegral_indicator_one (h n)]
  refine lintegral_congr fun x => ?_
  simp [indicator_apply]

/-- If almost every point has a property, then for almost every `x` all points of the orbit have it. -/
theorem ae_orbit {μ : Measure X} (h : MeasurePreserving T μ μ) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ n : ℕ, p (T^[n] x) :=
  ae_all_iff.2 fun n => (h.iterate n).quasiMeasurePreserving.ae hp

end Measure

end Arche.Lessons.Next.N14Return.Words
