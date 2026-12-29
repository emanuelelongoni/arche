import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Conforming
import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Polynomial
import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.FluxBound

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Errors

open Arche.Lessons.Astra.AnaPiecesComputation3.Shared
open Arche.Lessons.Astra.AnaPiecesComputation3.Weak
open Conforming
noncomputable section

lemma table {u gx gy : F} (h : Solution u gx gy)
    (lo : 0.0351423 < energy gx gy) (hi : energy gx gy < 0.03514432) :
    |energy gx gy - 0.0351| < 0.00005 ∧
    Entry gx gy 2 0.140 0.0005 ∧ Entry gx gy 4 0.080 0.0005 ∧
    Entry gx gy 8 0.041 0.0005 ∧ Entry gx gy 16 0.021 0.0005 ∧
    Entry gx gy 32 0.0105 0.00005 := by
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply entry h lo hi (by decide) Discrete.exact2 <;> norm_num
  · apply entry h lo hi (by decide) Discrete.exact4 <;> norm_num
  · apply entry h lo hi (by decide) Discrete.exact8 <;> norm_num
  · apply entry h lo hi (by decide) Discrete.exact16 <;> norm_num
  · apply entry h lo hi (by decide) Discrete.exact32 <;> norm_num

/-- Strict half-unit bounds at the displayed precision for the energy
and the five gradient errors of the unit-load Dirichlet problem. -/
theorem certificate (u gx gy : F) (h : Solution u gx gy) :
    |energy gx gy - 0.0351| < 0.00005 ∧
    Entry gx gy 2 0.140 0.0005 ∧ Entry gx gy 4 0.080 0.0005 ∧
    Entry gx gy 8 0.041 0.0005 ∧ Entry gx gy 16 0.021 0.0005 ∧
    Entry gx gy 32 0.0105 0.00005 := by
  obtain ⟨v,dx,dy,hv,l⟩ := Polynomial.lower
  obtain ⟨a,b,hf,r⟩ := FluxBound.upper
  have he : energy gx gy = vol u := h.2 u gx gy h.1
  apply table h
  · rw [he]
    exact l.trans_le (below h hv)
  · rw [he]
    exact (above h hf).trans_lt r

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Errors
