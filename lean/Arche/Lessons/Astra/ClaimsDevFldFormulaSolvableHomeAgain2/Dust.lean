import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Dust

open Set Metric

/-- The points with two rational coordinates, viewed in the complex plane. -/
noncomputable def gridPoint : ℚ × ℚ → ℂ :=
  Complex.equivRealProdCLM.symm ∘ Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))

theorem gridPoint_apply (x y : ℚ) :
    gridPoint (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
  simp [gridPoint, Complex.equivRealProdCLM_symm_apply]

/-- Every positive-radius disc meets this particular countable set. Even so, the
complement of *any* countable set in the plane is path connected. -/
theorem roomBetweenTheDust :
    (range gridPoint).Countable ∧
    (∀ z : ℂ, ∀ r : ℝ, 0 < r → (ball z r ∩ range gridPoint).Nonempty) ∧
    ¬ (∀ E : Set ℂ, E.Countable → ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ Disjoint (ball z r) E) ∧
    ∀ E : Set ℂ, E.Countable → IsPathConnected Eᶜ := by
  have axes : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have dense : DenseRange gridPoint :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (axes.prodMap axes) Complex.equivRealProdCLM.symm.continuous
  have hits := Metric.dense_iff.mp dense
  refine ⟨countable_range _, hits, ?_, fun _ h =>
    h.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)⟩
  intro free
  obtain ⟨z, r, hr, h⟩ := free _ (countable_range gridPoint)
  obtain ⟨p, hp, hq⟩ := hits z r hr
  exact disjoint_left.mp h hp hq

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Dust
