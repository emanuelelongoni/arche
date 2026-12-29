import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Continuation
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Logarithms

/-! Step 3. A zero cancels the sole pole, and its distinct conjugate would force the
whole product to converge to zero. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Nonreal

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Continuation Logarithms Complex
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

variable (h₂ : finrank ℚ K = 2) (hD : discr K < 0)

omit [NumberField K] in
lemma inv_nontrivial {χ : X K} (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  intro h
  apply hχ
  ext a
  have ha : (χ a)⁻¹ = 1 := DFunLike.congr_fun h a
  exact congrArg Units.val (inv_eq_one.mp ha)

include h₂ hD

lemma conjugate {χ : X K} (hχ : χ ≠ 1) : conj (H χ 1) = H χ⁻¹ 1 := by
  apply tendsto_nhds_unique _ (limit h₂ hD (inv_nontrivial hχ))
  simpa only [Function.comp_def, L_conj] using
    (continuous_conj.tendsto _).comp (limit h₂ hD hχ)

/-- Use the difference quotient at a simple pole. This avoids any assumption that
the supposed zero has order exactly one. -/
theorem nonzero {χ : X K} (hne : χ⁻¹ ≠ χ) : H χ 1 ≠ 0 := by
  have hχ : χ ≠ 1 := by
    rintro rfl
    exact hne (MonoidHom.ext fun a => (inv_one : (1 : ℂˣ)⁻¹ = 1))
  have hi := inv_nontrivial hχ
  intro h0
  let T : Finset (X K) := {1, χ, χ⁻¹}
  let U := Finset.univ \ T
  have hg : Tendsto (fun s : ℝ => ∏ ψ ∈ U, L ψ s) (𝓝[>] 1) (𝓝 (∏ ψ ∈ U, H ψ 1)) := by
    refine tendsto_finsetProd _ fun ψ hψ => limit h₂ hD ?_
    rintro rfl
    simp [U, T] at hψ
  have hi0 := limit h₂ hD hi
  rw [← conjugate h₂ hD hχ, h0, map_zero] at hi0
  have hd : ContinuousAt (dslope (H χ) 1) 1 :=
    continuousAt_dslope_same.mpr (holo h₂ hD χ (by norm_num))
  have hs : Tendsto (fun s : ℝ => dslope (H χ) 1 s) (𝓝[>] 1) (𝓝 (dslope (H χ) 1 1)) :=
    hd.tendsto.comp ((continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds)
  have hlim := hg.mul (((pole h₂ hD).mul hs).mul hi0)
  rw [mul_zero, mul_zero] at hlim
  have hz : Tendsto (fun s : ℝ => ∏ ψ : X K, L ψ s) (𝓝[>] 1) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s h
    have hh : (s : ℂ) ≠ 1 := ofReal_eq_one.not.mpr (ne_of_gt h)
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    change _ * _ = (∏ ψ ∈ U, L ψ s) * _
    apply congrArg ((∏ ψ ∈ U, L ψ s) * ·)
    rw [dslope_of_ne _ hh, slope_def_field, h0, sub_zero, ← agrees h₂ hD hχ (s := (s : ℂ)) h]
    unfold T
    rw [Finset.prod_insert (by simp [hχ.symm, hi.symm]),
      Finset.prod_insert (by simpa using hne.symm), Finset.prod_singleton]
    have := sub_ne_zero.mpr hh
    field_simp
  have h := ge_of_tendsto hz.norm (eventually_mem_nhdsWithin.mono fun s hs =>
    product_lower (K := K) (s := s) hs)
  norm_num at h

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Nonreal
