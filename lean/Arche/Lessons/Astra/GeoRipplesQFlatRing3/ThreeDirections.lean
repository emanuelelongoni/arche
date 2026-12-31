import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Arche.Lessons.Astra.GeoRipplesQFlatRing3.ThreeDirections

open Matrix

def p₁ : Fin 2 → ℝ := ![1, 0]
def p₂ : Fin 2 → ℝ := ![1, 2]
def p₃ : Fin 2 → ℝ := ![1, -2]

def symmetricMatrix (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, d]

def reconstruction (l : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  l.1 • vecMulVec p₁ p₁ + l.2.1 • vecMulVec p₂ p₂ + l.2.2 • vecMulVec p₃ p₃

noncomputable def coefficients (a b d : ℝ) : ℝ × ℝ × ℝ :=
  (a - d / 4, d / 8 + b / 4, d / 8 - b / 4)

lemma compare_entries (a b d : ℝ) (l : ℝ × ℝ × ℝ) :
    reconstruction l = symmetricMatrix a b d ↔ l = coefficients a b d := by
  constructor
  · intro h
    rcases l with ⟨l₁, l₂, l₃⟩
    have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num [reconstruction, symmetricMatrix, p₁, p₂, p₃, vecMulVec] at ha hb hd
    exact Prod.ext (by dsimp [coefficients]; linarith)
      (Prod.ext (by dsimp [coefficients]; linarith) (by dsimp [coefficients]; linarith))
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reconstruction, symmetricMatrix, coefficients, p₁, p₂, p₃, vecMulVec] <;> ring

/-- geo.ripples.three-directions.proof. Exact reconstruction, positivity and identity values. -/
theorem certificate (a b d : ℝ) :
    (∀ l, reconstruction l = symmetricMatrix a b d ↔ l = coefficients a b d) ∧
    (∃! l, reconstruction l = symmetricMatrix a b d) ∧
    ((|a - 1| ≤ 1 / 4 ∧ |b| ≤ 1 / 4 ∧ |d - 1| ≤ 1 / 4) →
      0 < (coefficients a b d).1 ∧ 0 < (coefficients a b d).2.1 ∧
        0 < (coefficients a b d).2.2) ∧
    coefficients 1 0 1 = (3 / 4, 1 / 8, 1 / 8) := by
  refine ⟨compare_entries a b d, ⟨coefficients a b d, ?_, ?_⟩, ?_, ?_⟩
  · exact (compare_entries a b d _).2 rfl
  · exact fun l h => (compare_entries a b d l).1 h
  · rintro ⟨ha, hb, hd⟩
    obtain ⟨ha, _⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    dsimp [coefficients]
    exact ⟨by linarith, by linarith, by linarith⟩
  · norm_num [coefficients]

end Arche.Lessons.Astra.GeoRipplesQFlatRing3.ThreeDirections
