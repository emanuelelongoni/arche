import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.LocalFactors
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Nonreal

/-! Complete step 5 and combine the two nonvanishing arguments. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.AtOne

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Continuation LocalFactors Ordinary
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

lemma real_case (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    {χ : X K} (hχ : χ ≠ 1) (hr : χ⁻¹ = χ) : H χ 1 ≠ 0 := by
  obtain ⟨ψ,δ,h⟩ := characters h₂ hD hχ hr
  have hc : ContinuousAt (fun s : ℂ => ψ.LFunction s * (ψ*δ).LFunction s * correction χ s) 1 :=
    ((DirichletCharacter.differentiable_LFunction h.first 1).continuousAt.mul
      (DirichletCharacter.differentiable_LFunction h.second 1).continuousAt).mul (correction_cont χ)
  have he : H χ 1 = ψ.LFunction 1 * (ψ*δ).LFunction 1 * correction χ 1 := by
    refine tendsto_nhds_unique (limit h₂ hD hχ) ?_
    have ht := hc.tendsto.comp ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun s hs =>
      (LocalFactors.compare h₂ h (s := (s : ℂ)) hs).symm)
  rw [he]
  exact mul_ne_zero (mul_ne_zero
    (ψ.LFunction_ne_zero_of_re_eq_one rfl (.inl h.first))
    ((ψ*δ).LFunction_ne_zero_of_re_eq_one rfl (.inl h.second))) (correction_nz χ)

/-- For unit-modulus characters, inversion equals conjugation. -/
theorem nonzero (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    {χ : X K} (hχ : χ ≠ 1) : H χ 1 ≠ 0 := by
  by_cases h : χ⁻¹ = χ
  · exact real_case h₂ hD hχ h
  · exact Nonreal.nonzero h₂ hD h

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.AtOne
