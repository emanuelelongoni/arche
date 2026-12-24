import Mathlib

open Filter
open scoped Topology
namespace Arche.Lessons.Elliptic.FalsePrescribed

/-- ana.elliptic.false-prescribed.witness. At a simple pole, the unique
residue is the nonzero limit of (z-b)f(z), so the singleton sum is nonzero. -/
theorem singletonResidue (f : ℂ → ℂ) (b : ℂ) (hf : MeromorphicAt f b)
    (hb : meromorphicOrderAt f b = -1) :
    ∃ r : ℂ, Tendsto (fun z => (z-b)*f z) (𝓝[≠] b) (𝓝 r) ∧
      (∑ _x ∈ ({b} : Finset ℂ), r) ≠ 0 := by
  have h := hf.meromorphicTrailingCoeffAt_ne_zero (by simp [hb])
  refine ⟨meromorphicTrailingCoeffAt f b, ?_, by simpa using h⟩
  simpa [hb, Pi.smul_def, smul_eq_mul, Pi.pow_def] using!
    hf.tendsto_nhds_meromorphicTrailingCoeffAt

end Arche.Lessons.Elliptic.FalsePrescribed
