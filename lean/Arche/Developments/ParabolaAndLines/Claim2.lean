import Mathlib.Analysis.InnerProductSpace.GramMatrix

set_option autoImplicit false

namespace Arche.Developments.ParabolaAndLines.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.nearest.steps.parabola-and-lines`, stated in the section
"The lengths of what is left".
-/

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The table of all products. The entry in the row `i` and the column `j` is the product
`⟨v j, v i⟩` of the page, which is linear in the first place. Mathlib's `inner` is linear in the
second place, so there the same number is written `inner 𝕜 (v i) (v j)`. -/
def table (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {k : ℕ} (v : Fin k → V) : Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.of fun i j => inner 𝕜 (v i) (v j)

/-- The claim `m2`: vectors are independent if and only if the determinant of the table of their
products is not `0`. -/
theorem certificate {k : ℕ} (v : Fin k → V) :
    LinearIndependent 𝕜 v ↔ (table 𝕜 v).det ≠ 0 :=
  Matrix.det_gram_ne_zero_iff_linearIndependent.symm

end Arche.Developments.ParabolaAndLines.Claim2
