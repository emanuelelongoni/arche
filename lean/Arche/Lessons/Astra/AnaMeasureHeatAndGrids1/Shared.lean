import Mathlib

/-! Measurable partitions and their refinement. The interval partitions are allowed to have empty pieces. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared

open Set MeasureTheory Filter Topology
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Weak convergence here means testing every continuous real function. -/
def Weak (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f →
    Tendsto (fun i => ∫ x, f x ∂μ i) atTop (𝓝 (∫ x, f x ∂ν))

/-- Indices start at zero, corresponding to j = n+1 in the text. -/
def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

structure Split {Y ι : Type*} [MeasurableSpace Y]
    (s : Finset ι) (D : Set Y) (a : ι → Set Y) : Prop where
  meas : ∀ i ∈ s, MeasurableSet (a i)
  inside : ∀ i ∈ s, a i ⊆ D
  cover : ∀ x ∈ D, ∃ i ∈ s, x ∈ a i
  unique : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ a i, x ∈ a j → i = j

structure Grid (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  cells : ℕ → Finset (Set X)
  split : ∀ n, Split (cells n) univ id
  live : ∀ n, ∀ A ∈ cells n, A.Nonempty
  small : ∀ n, ∀ A ∈ cells n, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ mesh n
  refines : ∀ n, ∀ B ∈ cells (n+1), ∃ A ∈ cells n, B ⊆ A

def children (P : Grid X) (n : ℕ) (A : Set X) :=
  (P.cells (n+1)).filter (· ⊆ A)

/-- A consistent assignment to the cells. This need not be the restriction of a measure. -/
structure Weights (P : Grid X) (p : Set X → ℝ) : Prop where
  nonneg : ∀ n, ∀ A ∈ P.cells n, 0 ≤ p A
  total : ∀ n, ∑ A ∈ P.cells n, p A = 1
  childSum : ∀ n, ∀ A ∈ P.cells n, ∑ B ∈ children P n A, p B = p A

def segment : Set ℝ := Ico 0 1

def slab (p a : Set X → ℝ) (A : Set X) := Ico (a A) (a A + p A)

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared
