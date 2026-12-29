import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Shared

def area (n m : ℝ) :=
  2*n*Real.sin (Real.pi/n)*Real.sqrt (1 + m^2*(1-Real.cos (Real.pi/n))^2)

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Shared
