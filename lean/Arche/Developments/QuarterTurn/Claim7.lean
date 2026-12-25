import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim7

open Module.End

/-!
Certificate for the claim `m7` of `dev.lin.invariant.field.quarter-turn`, stated in the problem
"Operators that commute".
-/

/-- A finite list of commuting operators that map a subspace `E ≠ 0` into itself has a common
eigenvector in `E`. -/
theorem common {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : List (Module.End ℂ V)) : l.Pairwise Commute → ∀ E : Submodule ℂ V, E ≠ ⊥ →
      (∀ T ∈ l, ∀ v ∈ E, T v ∈ E) → ∃ v ∈ E, v ≠ 0 ∧ ∀ T ∈ l, ∃ c : ℂ, T v = c • v := by
  induction l with
  | nil =>
    intro _ E hE _
    obtain ⟨v, hv, h0⟩ := E.exists_mem_ne_zero_of_ne_bot hE
    exact ⟨v, hv, h0, by simp⟩
  | cons T l ih =>
    intro hl E hE hinv
    obtain ⟨hT, hl⟩ := List.pairwise_cons.1 hl
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hE
    obtain ⟨c, hc⟩ := exists_eigenvalue (T.restrict (hinv T (by simp)))
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    have hw1 : T w = c • (w : V) := congrArg Subtype.val hw.apply_eq_smul
    have hw0 : (w : V) ≠ 0 := fun h => hw.2 (Subtype.ext h)
    obtain ⟨v, hv, h0, h⟩ := ih hl (E ⊓ eigenspace T c)
      (Submodule.ne_bot_iff _ |>.2 ⟨w, ⟨w.2, mem_eigenspace_iff.2 hw1⟩, hw0⟩) (by
        rintro S hS v ⟨hv, hvT⟩
        refine ⟨hinv S (by simp [hS]) v hv, mem_eigenspace_iff.2 ?_⟩
        have hST : T (S v) = S (T v) := LinearMap.congr_fun (hT S hS) v
        rw [hST, mem_eigenspace_iff.1 hvT, map_smul])
    refine ⟨v, hv.1, h0, fun S hS => ?_⟩
    rcases List.mem_cons.1 hS with rfl | hS
    · exact ⟨c, mem_eigenspace_iff.1 hv.2⟩
    · exact h S hS

/-- On a complex vector space of finite dimension at least 1, each finite list of operators that
commute with each other has a common eigenvector. The operators with the matrices `(1 0; 0 2)` and
`(0 1; 1 0)` on the complex plane have no common eigenvector. -/
theorem certificate :
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      1 ≤ Module.finrank ℂ V → ∀ l : List (Module.End ℂ V), l.Pairwise Commute →
        ∃ v : V, v ≠ 0 ∧ ∀ T ∈ l, ∃ c : ℂ, T v = c • v) ∧
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ c : ℂ, Matrix.toLin' !![1, 0; 0, 2] v = c • v) ∧
      ∃ c : ℂ, Matrix.toLin' !![0, 1; 1, 0] v = c • v := by
  constructor
  · intro V _ _ _ hV l hl
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) hV
    obtain ⟨v, -, h⟩ := common l hl ⊤ top_ne_bot (fun _ _ _ _ => Submodule.mem_top)
    exact ⟨v, h⟩
  · rintro ⟨v, hv, ⟨c, hc⟩, d, hd⟩
    have c0 : v 0 = c * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have c1 : 2 * v 1 = c * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    have d0 : v 1 = d * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd 0
    have d1 : v 0 = d * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd 1
    have h01 : v 0 * v 1 = 0 := by linear_combination v 0 * c1 - v 1 * c0
    apply hv
    rcases mul_eq_zero.1 h01 with h | h
    · ext i
      fin_cases i
      · exact h
      · change v 1 = 0
        rw [d0, h, mul_zero]
    · ext i
      fin_cases i
      · change v 0 = 0
        rw [d1, h, mul_zero]
      · exact h

end Arche.Developments.QuarterTurn.Claim7
