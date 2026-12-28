import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Diagonal

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def diag : Set E := {z | ∃ t ∈ Set.Icc (0 : ℝ) 1, z = !₂[t,t]}

/-- Orthogonal projection onto the diagonal lands in the segment for points of the square. -/
theorem distance (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (!₂[x,y] : E) diag = |x-y| / Real.sqrt 2 := by
  let m := (x + y) / 2
  have hm : m ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> unfold m <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have mem : (!₂[m,m] : E) ∈ diag := ⟨m,hm,rfl⟩
  have formula (t : ℝ) : dist (!₂[x,y] : E) !₂[t,t] =
      Real.sqrt ((x-y)^2 / 2 + 2 * (t-m)^2) := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    congr 1
    unfold m
    ring
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_div (sq_nonneg _)]
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem mem).trans
    rw [formula, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  · apply (Metric.le_infDist ⟨_,mem⟩).mpr
    rintro _ ⟨t,_,rfl⟩
    rw [formula]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

end
end Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Diagonal
