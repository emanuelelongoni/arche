import Arche.Lessons.ExplicitFormula.RiemannHypothesis

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Shared
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Symmetry Zeros
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000

def M (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ₀ n : ℝ)

def coeff (n : ℕ) : ℂ := μ₀ n

lemma inverse {s : ℂ} (hs : 1 < s.re) : LSeries coeff s = (ζ s)⁻¹ := by
  have eq := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at eq
  exact (inv_eq_of_mul_eq_one_right eq).symm

lemma series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (μ₀ n : ℂ) / (n : ℂ)^s) (ζ s)⁻¹ := by
  rw [← inverse hs]
  have h : LSeriesSummable coeff s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have h0 : coeff 0 = 0 := by simp [coeff]
  rw [show (fun n : ℕ => (μ₀ n : ℂ) / (n : ℂ)^s) = LSeries.term coeff s by
    funext n; rw [LSeries.term_def₀ h0,cpow_neg,div_eq_mul_inv]; rfl]
  exact h.LSeriesHasSum


end
end Arche.Lessons.Astra.NtExplicit1.Shared
