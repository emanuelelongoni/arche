import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

open Polynomial Module
namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.MatrixSize

/-- In Mathlib the pair is stored as (v,u), with v of degree below m.
This swaps the two input blocks but leaves their total dimension unchanged. -/
theorem size_of_the_matrix (K : Type*) [Field K] :
    (∀ m n : ℕ, ∀ (f g : K[X]) (hf : f.natDegree = m) (hg : g.natDegree = n),
      (∀ (u : degreeLT K n) (v : degreeLT K m),
        ((sylvesterMap f g hf.le hg.le (v, u)) : K[X]) = (u : K[X]) * f + (v : K[X]) * g) ∧
      finrank K (degreeLT K m × degreeLT K n) = m + n ∧
      finrank K (degreeLT K (m+n)) = m + n ∧
      ((sylvesterMap f g hf.le hg.le).toMatrix
        (((degreeLT.basis K m).prod (degreeLT.basis K n)).reindex finSumFinEquiv)
        (degreeLT.basis K (m+n))).det = f.resultant g m n) ∧
    finrank K (degreeLT K (2+3)) = 5 ∧
    finrank K (degreeLT K (1+1)) = 2 ∧
    finrank K (degreeLT K (3+4)) = 7 := by
  have dim (k : ℕ) : finrank K (degreeLT K k) = k := by
    rw [finrank_eq_card_basis (degreeLT.basis K k), Fintype.card_fin]
  refine ⟨?_, dim _, dim _, dim _⟩
  intro m n f g hf hg
  refine ⟨fun u v => ?_, ?_, dim _, ?_⟩
  · change f * (u : K[X]) + g * (v : K[X]) = _
    ring
  · rw [finrank_eq_card_basis ((degreeLT.basis K m).prod (degreeLT.basis K n))]
    simp
  · rw [toMatrix_sylvesterMap', resultant]

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.MatrixSize
