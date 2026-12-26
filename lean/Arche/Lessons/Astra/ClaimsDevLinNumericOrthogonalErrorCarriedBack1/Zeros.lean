import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Zeros

open Matrix

/-- Row and column labels are positions in the same ordered set. -/
def cleared {ι κ : Type*} [LinearOrder ι] (A : Matrix ι κ ℝ)
    (col : κ → ι) (p : κ) (q : ι) : Prop :=
  (∀ i j, col j < col p → col j < i → A i j = 0) ∧
  ∀ i, col p < i → i < q → A i p = 0

def rotate {ι κ : Type*} [LinearOrder ι] (A : Matrix ι κ ℝ)
    (r q : ι) (c s : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j =>
    if i = r then c * A r j + s * A q j
    else if i = q then -s * A r j + c * A q j
    else A i j

theorem certificate {ι κ : Type*} [LinearOrder ι] (A : Matrix ι κ ℝ)
    (col : κ → ι) (p : κ) (q : ι) (hp : col p < q) (c s : ℝ)
    (h : cleared A col p q) (hz : -s * A (col p) p + c * A q p = 0) :
    cleared (rotate A (col p) q c s) col p q ∧ (rotate A (col p) q c s) q p = 0 := by
  refine ⟨⟨?_, ?_⟩, by simpa [rotate, hp.ne'] using hz⟩
  · intro i j hj hi
    simp [rotate, h.1 i j hj hi, h.1 (col p) j hj hj, h.1 q j hj (hj.trans hp)]
  · intro i hi hq
    simp [rotate, hi.ne', hq.ne, h.2 i hi hq]

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Zeros
