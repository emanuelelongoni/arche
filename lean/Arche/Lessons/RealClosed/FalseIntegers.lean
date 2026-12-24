import Arche.Lessons.RealClosed.Semialgebraic

/-! # The integers are not definable in `ℝ` (logic.real.false-integers.witness) -/

open FirstOrder FirstOrder.Language
namespace Arche.Lessons.RealClosed.FalseIntegers
open Formulas

/-- The set `ℤ ⊂ ℝ` has infinitely many connected components, namely its points. -/
lemma infinite_components : Infinite (ConnectedComponents {x : ℝ | ∃ n : ℤ, x = n}) := by
  have hd : DiscreteTopology {x : ℝ | ∃ n : ℤ, x = n} := by
    have h : {x : ℝ | ∃ n : ℤ, x = n} = Set.range ((↑) : ℤ → ℝ) := by
      ext x; simp [eq_comm]
    rw [h]
    exact Int.isClosedEmbedding_coe_real.toIsEmbedding.toHomeomorph.discreteTopology
  refine Infinite.of_injective
    (fun n : ℤ => ConnectedComponents.mk (⟨n, n, rfl⟩ : {x : ℝ | ∃ n : ℤ, x = n})) fun a b h => ?_
  have h1 := ConnectedComponents.coe_eq_coe'.1 h
  rw [connectedComponent_eq_singleton] at h1
  exact Int.cast_injective (α := ℝ) (congrArg Subtype.val h1)

/-- logic.real.false-integers.witness. No formula in the language of ordered rings with one free
variable is true for exactly the integers among the real numbers. -/
theorem falseIntegers : ¬ ∃ φ : L.Formula (Fin 1), ∀ x : ℝ,
    φ.Realize (fun _ => x) ↔ ∃ n : ℤ, x = n := by
  rintro ⟨φ, h⟩
  obtain ⟨N, -, hN⟩ := Semialgebraic.semialgebraic.{0} φ
  have e : {x : ℝ | φ.Realize (Fin.cons x Fin.elim0 : Fin 1 → ℝ)} = {x : ℝ | ∃ n : ℤ, x = n} := by
    ext x
    refine Iff.trans (iff_of_eq (congrArg φ.Realize (funext fun i => ?_))) (h x)
    exact Fin.cases rfl (fun j => j.elim0) i
  have h1 := (hN Fin.elim0).1
  rw [e] at h1
  have := infinite_components
  exact not_finite (ConnectedComponents {x : ℝ | ∃ n : ℤ, x = n})

end Arche.Lessons.RealClosed.FalseIntegers
