import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Hurry
noncomputable section
open MeasureTheory Filter Topology AddCircle
open scoped ENNReal

theorem square_decay {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (g : ℕ → ℝ → E) (hg : ∀ k, AEMeasurable (g k) (volume.restrict (Set.Icc (0:ℝ) 1)))
    (h : (∑' k, ∫⁻ x in Set.Icc (0:ℝ) 1, ENNReal.ofReal (‖g k x‖ ^ 2)) < ∞) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), Tendsto (fun k => g k x) atTop (𝓝 0) := by
  let u := fun k x => ENNReal.ofReal (‖g k x‖ ^ 2)
  have hm (k : ℕ) : AEMeasurable (u k) (volume.restrict (Set.Icc (0:ℝ) 1)) := ((hg k).norm.pow_const 2).ennreal_ofReal
  have hfin : (∫⁻ x in Set.Icc (0:ℝ) 1, ∑' k, u k x) ≠ ∞ := by
    rw [lintegral_tsum hm]
    exact h.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  have ht := (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [u, ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

abbrev Circle1 := AddCircle (1 : ℝ)
local instance : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
abbrev μ : Measure Circle1 := haarAddCircle

def S (f : Circle1 → ℂ) (N : ℕ) (x : Circle1) :=
  ∑ i ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), AddCircle.fourierCoeff f i * AddCircle.fourier i x

theorem subsequence (f : Circle1 → ℂ) (h : MemLp f 2 μ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => S f (N k) x) atTop (𝓝 (f x)) := by
  let F := h.toLp f
  let U := fun i : ℤ => AddCircle.fourierCoeff F i • (AddCircle.fourierLp 2 i : Lp ℂ 2 μ)
  let V := fun n : ℕ => ∑ i ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), U i
  have ht : Tendsto V atTop (𝓝 F) := (AddCircle.hasSum_fourier_series_L2 F).comp Finset.tendsto_Icc_neg
  obtain ⟨N,hN,t⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have e (n : ℕ) : ⇑(V n) =ᵐ[μ] S f n := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (AddCircle.fourierCoeff F i) (AddCircle.fourierLp 2 i : Lp ℂ 2 μ)),
      ae_all_iff.mpr (fun i => AddCircle.coeFn_fourierLp (T := (1:ℝ)) 2 i)] with x hx hy
    have hcoeff : AddCircle.fourierCoeff F = AddCircle.fourierCoeff f :=
      AddCircle.fourierCoeff_congr_ae h.coeFn_toLp
    simp only [Finset.sum_apply, U, hx, Pi.smul_apply, smul_eq_mul, hy, S]
    rw [hcoeff]
  refine ⟨N,hN,?_⟩
  filter_upwards [t, h.coeFn_toLp, ae_all_iff.mpr e] with x hx eq he
  simpa only [← he, ← eq] using hx

theorem certificate :
    (∀ g : ℕ → ℝ → ℂ, (∀ k, AEMeasurable (g k) (volume.restrict (Set.Icc (0:ℝ) 1))) →
      (∑' k, ∫⁻ x in Set.Icc (0:ℝ) 1, ENNReal.ofReal (‖g k x‖ ^ 2)) < ∞ →
      ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), Tendsto (fun k => g k x) atTop (𝓝 0)) ∧
    (∀ f : Circle1 → ℂ, MemLp f 2 μ → ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => S f (N k) x) atTop (𝓝 (f x))) :=
  ⟨square_decay, subsequence⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Hurry
