import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.RealQR
open Filter Topology

/-- The ordering may repeat an eigenvalue, provided it lists every one. -/
theorem certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ)
    (h : ∃ z : ℂ, Module.End.HasEigenvalue ((A 0).map Complex.ofReal).mulVecLin z ∧ z.im ≠ 0)
    (l : ι → ℂ)
    (covers : ∀ z, Module.End.HasEigenvalue ((A 0).map Complex.ofReal).mulVecLin z →
      ∃ i, l i = z) :
    ¬ ∀ i, Tendsto (fun k => (A k i i : ℂ)) atTop (𝓝 (l i)) := by
  obtain ⟨z, hz, hn⟩ := h
  obtain ⟨i, hi⟩ := covers z hz
  intro conv
  have lim := conv i
  rw [hi] at lim
  apply hn
  have hm : Tendsto (fun k => (A k i i : ℂ).im) atTop (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp lim
  simp only [Complex.ofReal_im] at hm
  exact tendsto_nhds_unique hm tendsto_const_nhds

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.RealQR
