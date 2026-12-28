import Mathlib

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Shared

noncomputable section
open CategoryTheory AlgebraicTopology Set

abbrev Z := ModuleCat.of ℤ ℤ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev H (k : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z

/-- Forget all punctures but one. -/
def keep {M : Type} [TopologicalSpace M] (P : Set M) (p : P) :
    C(↥(Pᶜ), ↥({p.val}ᶜ : Set M)) :=
  ⟨Set.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr p.property)),
    continuous_inclusion _⟩
open Metric
/-- Closed balls with disjoint closures and each puncture in the interior
of its own ball. The empty family requires no choice of a minimum. -/
theorem balls {M : Type} [MetricSpace M] (P : Set M) (hP : P.Finite) :
    ∃ r : P → ℝ, (∀ p, 0 < r p) ∧
      Pairwise (fun p q : P => Disjoint (closedBall p.val (r p)) (closedBall q.val (r q))) := by
  have small (p : P) : ∃ d : ℝ, 0 < d ∧ ball p.val d ⊆ (P \ {p.val})ᶜ :=
    Metric.isOpen_iff.mp (hP.sdiff.isClosed.isOpen_compl) p.val (by simp)
  choose d hd hs using small
  refine ⟨fun p => d p / 3, fun p => div_pos (hd p) (by norm_num), ?_⟩
  have lb (p q : P) (ne : p ≠ q) : d p ≤ dist q.val p.val := by
    by_contra! a
    exact hs p (mem_ball.mpr a) ⟨q.property,fun e => ne (Subtype.ext (Eq.symm e))⟩
  intro p q ne
  apply disjoint_left.mpr
  intro x hx hy
  have a := lb p q ne
  rw [dist_comm] at a
  have b := dist_triangle p.val x q.val
  rw [dist_comm p.val x] at b
  linarith [hd p,lb q p ne.symm,mem_closedBall.mp hx,mem_closedBall.mp hy]
end
end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Shared
