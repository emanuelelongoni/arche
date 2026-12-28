import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Layer
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Signed defect at a node from ana.pieces.layer (b), including the critical mesh. -/
def gap (m j : ℕ) : ℝ :=
  let h : ℝ := 1/m
  let q := (2*0.05+h)/(2*0.05-h)
  if h = 2*0.05 then (if j = m then 1 else 0) else (q^j-1)/(q^m-1)

def rising (m : ℕ) := ∀ j < m, gap m j ≤ gap m (j+1)

theorem certificate :
    (∀ U : ℝ, 0.05*U*4 = 1/2 ↔ U = 2.5) ∧
    1/2 - gap 2 1 = 2.5 ∧ IsLeast {m | 2 ≤ m ∧ rising m} 10 ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ ∀ j < m, |gap m j| ≤ |gap m (j+1)|} 4 := by
  refine ⟨fun U => by constructor <;> intro h <;> linarith,
    by norm_num [gap], ⟨⟨by decide,?_⟩,?_⟩,⟨by decide,?_⟩,?_⟩
  · intro j hj
    interval_cases j <;> norm_num [gap]
  · rintro m ⟨hm,h⟩
    by_contra! bad
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    interval_cases m <;> norm_num [gap] at a <;> norm_num [gap] at b
  · intro j hj
    interval_cases j <;> norm_num [gap,abs_of_neg]
  · rintro m ⟨hm,h⟩
    by_contra! bad
    have a := h 1 (by omega)
    interval_cases m <;> norm_num [gap,abs_of_neg] at a

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Layer
