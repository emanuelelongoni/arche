import Arche.Lessons.MeasureTheory.Generator

namespace Arche.Lessons.Astra.AnaLengthAnalysis2.Agreement

open _root_.MeasureTheory Set
open scoped ENNReal

inductive Point where
  | first | second | third | fourth
  deriving DecidableEq

open Point

def A : Set Point := {first, second}
def B : Set Point := {second, third}
def E : Set (Set Point) := {univ, A, B}

local instance : MeasurableSpace Point := MeasurableSpace.generateFrom E

lemma pairA : MeasurableSet A :=
  MeasurableSpace.measurableSet_generateFrom (show A ∈ E by simp [E])
lemma pairB : MeasurableSet B :=
  MeasurableSpace.measurableSet_generateFrom (show B ∈ E by simp [E])

lemma overlap : A ∩ B = {second} := by
  ext x
  cases x <;> simp [A,B]

local instance : MeasurableSingletonClass Point where
  measurableSet_singleton x := by
    cases x
    · rw [show ({first} : Set Point) = A \ B by ext x; cases x <;> simp [A,B]]
      exact pairA.diff pairB
    · rw [← overlap]
      exact pairA.inter pairB
    · rw [show ({third} : Set Point) = B \ A by ext x; cases x <;> simp [A,B]]
      exact pairB.diff pairA
    · rw [show ({fourth} : Set Point) = (A ∪ B)ᶜ by ext x; cases x <;> simp [A,B]]
      exact (pairA.union pairB).compl

noncomputable def μ : Measure Point :=
  (1/4 : ℝ≥0∞) • (Measure.dirac first + Measure.dirac second +
    Measure.dirac third + Measure.dirac fourth)

noncomputable def ν : Measure Point :=
  (1/2 : ℝ≥0∞) • (Measure.dirac second + Measure.dirac fourth)

lemma values :
    μ univ = 1 ∧ ν univ = 1 ∧ μ A = 1/2 ∧ ν A = 1/2 ∧ μ B = 1/2 ∧ ν B = 1/2 ∧
    (∀ x : Point, μ {x} = 1/4) ∧ ν {first} = 0 ∧ ν {second} = 1/2 ∧
    ν {third} = 0 ∧ ν {fourth} = 1/2 := by
  have one (x : Point) : μ {x} = 1/4 := by
    cases x <;> simp [μ]
  refine ⟨?_,?_,?_,?_,?_,?_,one,?_,?_,?_,?_⟩
  all_goals norm_num [μ,ν,A,B,Measure.dirac_apply]
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

theorem agreement :
    univ ∈ E ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ univ = 1 ∧ ν univ = 1 ∧ μ A = 1/2 ∧ ν A = 1/2 ∧ μ B = 1/2 ∧ ν B = 1/2 ∧
    (∀ S ∈ E, μ S = ν S) ∧ A ∩ B = {second} ∧ MeasurableSet (A ∩ B) ∧
    (∀ x : Point, μ {x} = 1/4) ∧ ν {first} = 0 ∧ ν {second} = 1/2 ∧
    ν {third} = 0 ∧ ν {fourth} = 1/2 ∧ μ ≠ ν ∧
    (∀ {X : Type*} [m : MeasurableSpace X] (C : Set (Set X)),
      m = MeasurableSpace.generateFrom C → univ ∈ C →
      (∀ U ∈ C, ∀ V ∈ C, U ∩ V ∈ C) →
      ∀ ρ σ : Measure X, IsFiniteMeasure ρ → IsFiniteMeasure σ →
        (∀ S ∈ C, ρ S = σ S) → ρ = σ) := by
  obtain ⟨u,v,a,b,c,d,h,h₁,h₂,h₃,h₄⟩ := values
  refine ⟨by simp [E], ⟨by simp [u]⟩, ⟨by simp [v]⟩, u,v,a,b,c,d,?_,overlap,
    pairA.inter pairB,h,h₁,h₂,h₃,h₄,?_,?_⟩
  · intro S hS
    rcases hS with rfl|rfl|rfl
    · exact u.trans v.symm
    · exact a.trans b.symm
    · exact c.trans d.symm
  · intro he
    have e := h second
    rw [he,h₂] at e
    have e' := congrArg ENNReal.toReal e
    norm_num at e'
  · intro X m C gen U I ρ σ hρ hσ eq
    exact Arche.Lessons.MeasureTheory.Generator.uniqueness gen U I ρ σ eq

end Arche.Lessons.Astra.AnaLengthAnalysis2.Agreement
