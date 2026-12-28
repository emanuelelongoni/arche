import Mathlib
open MeasureTheory Set
namespace Arche.Lessons.Astra.ProbEvidence1.Duality

variable {X Θ : Type*} [MeasurableSpace X]

def acceptance (P : Θ → Measure X) (α : ℝ) (A : Θ → Set X) : Prop :=
  ∀ θ, MeasurableSet (A θ) ∧ 1 - α ≤ (P θ).real (A θ)

def confidence (P : Θ → Measure X) (α : ℝ) (C : X → Set Θ) : Prop :=
  ∀ θ, MeasurableSet {x | θ ∈ C x} ∧ 1 - α ≤ (P θ).real {x | θ ∈ C x}

def columns (A : Θ → Set X) (x : X) : Set Θ := {θ | x ∈ A θ}

def pValue (μ : Measure X) (p : X → ℝ) : Prop :=
  Measurable p ∧ (∀ x, p x ∈ Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, μ.real {x | p x ≤ u} ≤ u

theorem duality (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (∀ A, acceptance P α A → confidence P α (columns A)) ∧
    (∀ C, confidence P α C → ∃! A, acceptance P α A ∧ columns A = C) ∧
    (∀ p : Θ → X → ℝ, (∀ θ, pValue (P θ) (p θ)) →
      confidence P α (fun x => {θ | α < p θ x})) := by
  have forward : ∀ A, acceptance P α A → confidence P α (columns A) := fun _ h => h
  refine ⟨forward, ?_, ?_⟩
  · intro C hC
    refine ⟨fun θ => {x | θ ∈ C x}, ⟨hC, rfl⟩, ?_⟩
    rintro A ⟨_, rfl⟩
    rfl
  · intro p hp
    apply forward (fun θ => {x | α < p θ x})
    intro θ
    have hm := measurableSet_le (hp θ).1 (measurable_const (a := α))
    refine ⟨measurableSet_lt measurable_const (hp θ).1, ?_⟩
    change 1 - α ≤ (P θ).real {x | α < p θ x}
    rw [show {x | α < p θ x} = {x | p θ x ≤ α}ᶜ by ext; simp, probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left ((hp θ).2.2 α ⟨hα.1.le,hα.2.le⟩) _

end Arche.Lessons.Astra.ProbEvidence1.Duality
