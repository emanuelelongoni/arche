import Arche.Lessons.Learning.Shatter
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic

/-!
# A rule that only remembers

`prob.learning.false-memory.witness`: a perfect fit to the examples does not mean a small error.
-/

namespace Arche.Lessons.Learning.FalseMemory

open MeasureTheory Shatter
open scoped unitInterval

/-- The claim of `prob.learning.false-memory`. The rule `L` turns `n` examples into a function. For
examples `(x_i, f (x_i))` this function is measurable and fits them. The `n` independent points
have the product measure. For a set that is not measurable the measure in Lean is the outer
measure, which makes the claim weaker and its refutation stronger. -/
def Claim : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∃ n : ℕ,
    ∀ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (f : X → Bool) (_ : Measurable f) (L : (Fin n → X × Bool) → X → Bool)
      (_ : ∀ x : Fin n → X, Measurable (L fun i => (x i, f (x i))))
      (_ : ∀ (x : Fin n → X) (i : Fin n), L (fun i => (x i, f (x i))) (x i) = f (x i)),
      ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin n => μ)
        {x | μ {t | L (fun i => (x i, f (x i))) t ≠ f t} ≤ ENNReal.ofReal ε}

open Classical in
/-- The rule: a point of the sample gets the label of its first occurrence, every other point
gets the label `0`. -/
noncomputable def remember {X : Type*} {n : ℕ} (e : Fin n → X × Bool) (t : X) : Bool :=
  if h : {i | (e i).1 = t}.Nonempty then (e (wellFounded_lt.min {i | (e i).1 = t} h)).2 else false

theorem remember_of_notMem {X : Type*} {n : ℕ} {e : Fin n → X × Bool} {t : X}
    (h : ∀ i, (e i).1 ≠ t) : remember e t = false := by
  rw [remember, dite_eq_right]
  rintro ⟨i, hi⟩
  exact h i hi

/-- For examples of a function the rule fits. -/
theorem remember_fits {X : Type*} {n : ℕ} (f : X → Bool) (x : Fin n → X) (i : Fin n) :
    remember (fun i => (x i, f (x i))) (x i) = f (x i) := by
  have h : {j | ((fun i => (x i, f (x i))) j).1 = x i}.Nonempty := ⟨i, rfl⟩
  rw [remember, dite_eq_left h]
  exact congrArg f (wellFounded_lt.min_mem _ h)

/-- For the constant function `1` the answer is `1` exactly at the points of the sample. -/
theorem remember_one {X : Type*} {n : ℕ} (x : Fin n → X) (t : X) :
    remember (fun i => (x i, true)) t = true ↔ t ∈ Set.range x := by
  constructor
  · intro h
    by_contra hn
    rw [remember_of_notMem fun i hi => hn ⟨i, hi⟩] at h
    exact Bool.false_ne_true h
  · rintro ⟨i, rfl⟩
    exact remember_fits (fun _ => true) x i

/-- For every sample the rule is wrong on a set of measure `1`. -/
theorem error_eq_one {n : ℕ} (x : Fin n → I) :
    (volume : Measure I) {t | remember (fun i => (x i, true)) t ≠ true} = 1 := by
  have e : {t | remember (fun i => (x i, true)) t ≠ true} = (Set.range x)ᶜ := by
    ext t
    exact not_congr (remember_one x t)
  rw [e, prob_compl_eq_one_iff (Set.finite_range x).measurableSet]
  exact (Set.finite_range x).measure_zero _

/-- The answers of the rule are measurable. -/
theorem measurable_remember {n : ℕ} (x : Fin n → I) :
    Measurable (remember fun i => (x i, true)) := by
  apply measurable_to_bool
  have e : (remember fun i => (x i, true)) ⁻¹' {true} = Set.range x := by
    ext t
    exact remember_one x t
  rw [e]
  exact (Set.finite_range x).measurableSet

/-- `prob.learning.false-memory.witness`. The claim fails for `ε = δ = 1 / 2`, for the Lebesgue
measure on `[0, 1]`, the constant function `1` and the rule that only remembers. -/
theorem not_claim : ¬ Claim := by
  intro h
  obtain ⟨n, h⟩ := h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := h I inferInstance volume inferInstance (fun _ => true) measurable_const remember
    measurable_remember (remember_fits fun _ => true)
  have e : {x : Fin n → I | (volume : Measure I)
      {t | remember (fun i => (x i, true)) t ≠ true} ≤ ENNReal.ofReal (1 / 2)} = ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, error_eq_one]
    simp only [Set.mem_empty_iff_false, iff_false, not_le]
    exact ENNReal.ofReal_lt_one.2 (by norm_num)
  rw [e, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  norm_num at h1

/-- The remark under "What is true": the rule produces the indicator function of every finite
set, and these functions shatter all finite sets. -/
theorem produces_all {X : Type*} :
    (∀ F : Finset X, ∃ (n : ℕ) (e : Fin n → X × Bool), ∀ t, remember e t = true ↔ t ∈ F) ∧
    ∀ S : Finset X, Shatters {A | ∃ (n : ℕ) (e : Fin n → X × Bool), {t | remember e t = true} = A} S
    := by
  have h : ∀ F : Finset X, ∃ (n : ℕ) (e : Fin n → X × Bool), ∀ t, remember e t = true ↔ t ∈ F := by
    intro F
    refine ⟨F.card, fun i => (F.equivFin.symm i, true), fun t => ?_⟩
    rw [remember_one]
    constructor
    · rintro ⟨i, rfl⟩
      exact (F.equivFin.symm i).2
    · intro ht
      exact ⟨F.equivFin ⟨t, ht⟩, by simp⟩
  refine ⟨h, fun S B hB => ?_⟩
  obtain ⟨F, rfl⟩ := (S.finite_toSet.subset hB).exists_finset_coe
  obtain ⟨n, e, he⟩ := h F
  refine ⟨_, ⟨n, e, rfl⟩, ?_⟩
  have : {t | remember e t = true} = (F : Set X) := by
    ext t
    exact he t
  rw [this]
  exact Set.inter_eq_left.2 hB

end Arche.Lessons.Learning.FalseMemory
