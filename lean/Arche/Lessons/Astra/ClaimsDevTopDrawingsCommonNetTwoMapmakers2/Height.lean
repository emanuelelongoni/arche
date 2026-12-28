import Arche.Lessons.VectorFields.PoincareHopf
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Height
noncomputable section
open Arche.Lessons.VectorFields.Surfaces
open Arche.Lessons.VectorFields.PoincareHopf

/-- Partial result for a field in the triangulated model. The labels
are pits, passes, peaks and ordinary corners, in that order. -/
theorem counts {ι : Type} [Fintype ι] (M : Surface ι) [Fintype M.Corner]
    (f : M.Field) (r : ℝ) (hr : M.Small r) (a b c d : ℕ)
    (labels : M.Corner ≃ (Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d))
    (localIndex : ∀ P, M.ind f r P =
      Sum.elim (fun _ => (1:ℝ)) (Sum.elim (fun _ => -1)
        (Sum.elim (fun _ => 1) (fun _ => 0))) (labels P)) :
    let χ : ℝ := Fintype.card M.Corner - M.edges + Fintype.card ι
    (χ = -2 → a = 3 → c = 2 → b = 7) ∧
    (Odd (a+b+c) → χ = 2 ∨ χ = 0 ∨ χ = 1 → χ = 1) := by
  intro χ
  have sum := ind_sum f hr
  simp_rw [localIndex] at sum
  rw [Equiv.sum_comp labels] at sum
  simp [Fintype.sum_sum_type] at sum
  have eq : (a:ℝ) - b + c = χ := by unfold χ; linarith
  constructor
  · intro h ha hc
    have : (b:ℝ) = 7 := by rw [ha,hc] at eq; norm_num at eq; linarith
    exact_mod_cast this
  · rintro ⟨n,hn⟩ (h|h|h)
    · have : a+c = b+2 := by exact_mod_cast (show (a:ℝ)+c = b+2 by linarith)
      omega
    · have : a+c = b := by exact_mod_cast (show (a:ℝ)+c = b by linarith)
      omega
    · exact h
end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Height
