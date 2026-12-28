import Mathlib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsStatistics1.Fortune

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Stop at the first win by time N, or at N if there was no win. The negative
fortune is a submartingale, so optional stopping bounds the mean fortune by 1. -/
private lemma finite {ℱ : Filtration ℕ m} {F : ℕ → Ω → ℝ} (hf : Supermartingale F ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, F 0 ω = 1) (hp : ∀ n, 0 ≤ᵐ[μ] F n)
    (a : ℝ) (ha : 1 ≤ a) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, a ≤ F n ω} ≤ 1/a := by
  let τ : Ω → WithTop ℕ := fun ω => ((F · ω).hittingBtwn (Ici a) 0 N : ℕ)
  have ht : IsStoppingTime ℱ τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ N := fun ω => WithTop.coe_le_coe.mpr ((F · ω).hittingBtwn_le _ _ _)
  have hi : Integrable (stoppedValue F τ) μ :=
    (integrable_neg_iff.mp (hf.neg.integrable_stoppedValue ht hb))
  have hm := hf.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) ht
    (fun ω => WithTop.coe_le_coe.mpr (Nat.zero_le _)) hb
  have hs : (∫ ω, -(F 0 ω) ∂μ) ≤ ∫ ω, -(stoppedValue F τ ω) ∂μ := hm
  rw [integral_neg, integral_neg, integral_congr_ae h0, integral_const, probReal_univ,
    one_smul, neg_le_neg_iff] at hs
  have hn : 0 ≤ᵐ[μ] stoppedValue F τ := by
    filter_upwards [ae_all_iff.mpr hp] with ω hω
    exact hω (τ ω).untopA
  have he : {ω | ∃ n ≤ N, a ≤ F n ω} ⊆ {ω | a ≤ stoppedValue F τ ω} := by
    rintro ω ⟨n,hn',hw⟩
    exact stoppedValue_hittingBtwn_mem (u := F) (s := Ici a) (n := 0) (m := N)
      (ω := ω) ⟨n,⟨Nat.zero_le _,hn'⟩,hw⟩
  apply (measureReal_mono he).trans
  rw [le_div_iff₀ (by linarith : 0 < a), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg hn hi a).trans hs

/-- Ville's inequality, with almost sure hypotheses on the fortune.
Nonnegative martingales are included as supermartingales. -/
theorem fair_fortune {ℱ : Filtration ℕ m} {F : ℕ → Ω → ℝ}
    (hf : Martingale F ℱ μ ∨ Supermartingale F ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, F 0 ω = 1) (hp : ∀ n, 0 ≤ᵐ[μ] F n)
    (a : ℝ) (ha : 1 ≤ a) :
    μ.real {ω | ∃ n, a ≤ F n ω} ≤ 1/a := by
  let S (N : ℕ) := {ω | ∃ n ≤ N, a ≤ F n ω}
  have hm : Monotone S := by
    rintro i j hij ω ⟨n,hn,h⟩
    exact ⟨n,hn.trans hij,h⟩
  have he : {ω | ∃ n, a ≤ F n ω} = ⋃ N, S N := by
    ext ω
    simp [S]
    exact ⟨fun ⟨n,h⟩ => ⟨n,n,le_rfl,h⟩, fun ⟨_,n,_,h⟩ => ⟨n,h⟩⟩
  rw [he,measureReal_def,hm.measure_iUnion]
  apply (ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 1 / a))
  apply iSup_le
  intro N
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    (finite (hf.elim Martingale.supermartingale id) h0 hp a ha N)
