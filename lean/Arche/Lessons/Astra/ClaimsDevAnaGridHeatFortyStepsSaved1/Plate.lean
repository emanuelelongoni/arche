import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Plate
noncomputable section

def step (s : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) :=
  (1-4*s)*v i j + s*(v (i-1) j + v (i+1) j + v i (j-1) + v i (j+1))

def board (i j : ℤ) : ℝ := if (i+j)%2 = 0 then 1 else -1

theorem certificate (s : ℝ) :
    (0 ≤ 1 - 4*s ∧ 0 ≤ s ↔ 0 ≤ s ∧ s ≤ 1/4) ∧
    (1 - 4*s) + 4*s = 1 ∧
    (∀ i j, step s board i j = (1-8*s)*board i j) ∧
    (1/4 < s → 1-8*s < -1) := by
  refine ⟨by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith,
    by ring, ?_, by intro h; linarith⟩
  intro i j
  have flip (x y : ℤ) (h : (x+y)%2 ≠ (i+j)%2) : board x y = -board i j := by
    unfold board
    split_ifs <;> first | omega | norm_num
  rw [step,flip (i-1) j (by omega),flip (i+1) j (by omega),
    flip i (j-1) (by omega),flip i (j+1) (by omega)]
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Plate
