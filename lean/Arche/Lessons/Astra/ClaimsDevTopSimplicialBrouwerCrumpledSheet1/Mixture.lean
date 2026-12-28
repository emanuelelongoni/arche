import Arche.Lessons.Simplicial.Brouwer

open Arche.Lessons.Simplicial.Brouwer Matrix Finset
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Mixture

/-- Normalize the population after one step and apply Brouwer on the simplex. -/
theorem certificate {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (pos : ∀ i j, 0 < A i j) :
    ∃ (x : Fin n → ℝ) (c : ℝ), (∑ i, x i) = 1 ∧ (∀ i, 0 < x i) ∧
      0 < c ∧ c = ∑ i, (A *ᵥ x) i ∧ A *ᵥ x = c • x := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let y (x : Δ (Fin n)) := A *ᵥ x.val
  have positive (x : Δ (Fin n)) (i : Fin n) : 0 < y x i := by
    obtain ⟨j,hj,ne⟩ := exists_ne_zero_of_sum_ne_zero (x.property.2.trans_ne one_ne_zero)
    exact sum_pos' (fun k _ => mul_nonneg (pos i k).le (x.property.1 k))
      ⟨j,hj,mul_pos (pos i j) (lt_of_le_of_ne (x.property.1 j) ne.symm)⟩
  let s (x : Δ (Fin n)) := ∑ i, y x i
  have hs (x) : 0 < s x := sum_pos (fun i _ => positive x i) univ_nonempty
  have cy (i) : Continuous (fun x => y x i) := by
    simp only [y,mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtypeVal)
  have cs : Continuous s := continuous_finsetSum _ fun i _ => cy i
  let step (x : Δ (Fin n)) : Δ (Fin n) :=
    ⟨fun i => y x i / s x, fun i => (div_pos (positive x i) (hs x)).le,
      by rw [← sum_div]; exact div_self (hs x).ne'⟩
  have cstep : Continuous step :=
    Continuous.subtype_mk (continuous_pi fun i => (cy i).div cs fun x => (hs x).ne') _
  obtain ⟨x,fixed⟩ := simplex step cstep
  have entry (i) : y x i / s x = x.val i := congrArg (fun z : Δ (Fin n) => z.val i) fixed
  refine ⟨x.val,s x,x.property.2,?_,hs x,rfl,?_⟩
  · intro i
    rw [← entry i]
    exact div_pos (positive x i) (hs x)
  · funext i
    exact ((div_eq_iff (hs x).ne').mp (entry i)).trans (mul_comm _ _)

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Mixture
