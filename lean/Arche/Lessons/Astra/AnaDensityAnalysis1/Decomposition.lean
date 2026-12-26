import Mathlib
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal symmDiff

namespace Arche.Lessons.Astra.AnaDensityAnalysis1.Decomposition
variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X)

def Splits (N : Set X) (h : X → ℝ≥0) : Prop :=
  MeasurableSet N ∧ μ N = 0 ∧ Measurable h ∧
  ∀ A, MeasurableSet A → ν A = (∫⁻ x in A, (h x : ℝ≥0∞) ∂μ) + ν (A ∩ N)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma exists_split : ∃ N h, Splits μ ν N h := by
  let ρ := μ + ν
  let u := fun x => min (ν.rnDeriv ρ x) 1
  have hu : Measurable u := (ν.measurable_rnDeriv ρ).min measurable_const
  have e : (μ.rnDeriv ρ + ν.rnDeriv ρ) =ᵐ[ρ] fun _ => 1 :=
    (rnDeriv_add μ ν ρ).symm.trans (rnDeriv_self ρ)
  have bu : u =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [e] with x hx
    exact min_eq_left ((le_add_self).trans hx.le)
  have an : ν ≪ ρ := by
    change ν ≪ μ + ν
    rw [add_comm]
    exact AbsolutelyContinuous.rfl.add_right μ
  have en : ρ.withDensity u = ν :=
    (withDensity_congr_ae bu).trans (withDensity_rnDeriv_eq ν ρ an)
  let v : X → ℝ≥0∞ := fun x => 1 - u x
  have hv : Measurable v := measurable_const.sub hu
  have em : ρ.withDensity v = μ := by
    refine (withDensity_congr_ae ?_).trans (withDensity_rnDeriv_eq μ ρ
      (AbsolutelyContinuous.rfl.add_right ν))
    filter_upwards [bu, e, ν.rnDeriv_ne_top ρ] with x hux hx hfin
    exact ENNReal.sub_eq_of_eq_add (hux ▸ hfin : u x ≠ ∞)
      (by rw [hux]; exact hx.symm)
  -- This zero set of 1-u is exactly where the clipped density u equals one.
  let N := {x | v x = 0}
  have mN : MeasurableSet N := measurableSet_eq_fun hv measurable_const
  have zN : μ N = 0 := by
    rw [← em, withDensity_apply_eq_zero hv]
    simp [N, Set.inter_def]
  let τ := ν.restrict Nᶜ
  have ac : τ ≪ μ := by
    intro A hA
    rw [← em, withDensity_apply_eq_zero hv] at hA
    rw [show τ = ν.restrict Nᶜ from rfl, restrict_apply' mN.compl, inter_comm]
    rw [← en, withDensity_apply_eq_zero hu]
    exact measure_mono_null inter_subset_right hA
  let h := fun x => (τ.rnDeriv μ x).toNNReal
  have eh : μ.withDensity (fun x => (h x : ℝ≥0∞)) = τ := by
    refine (withDensity_congr_ae ?_).trans (withDensity_rnDeriv_eq τ μ ac)
    filter_upwards [τ.rnDeriv_ne_top μ] with x hx using ENNReal.coe_toNNReal hx
  refine ⟨N, h, mN, zN, (τ.measurable_rnDeriv μ).ennreal_toNNReal, ?_⟩
  intro A hA
  rw [← withDensity_apply _ hA, eh, show τ = ν.restrict Nᶜ from rfl,
    restrict_apply' mN.compl, add_comm]
  exact (measure_inter_add_sdiff A mN).symm

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private lemma diff_null {N M : Set X} {h k : X → ℝ≥0}
    (a : Splits μ ν N h) (b : Splits μ ν M k) : ν (N \ M) = 0 := by
  have z := measure_mono_null (sdiff_subset (s := N) (t := M)) a.2.1
  rw [b.2.2.2 _ (a.1.diff b.1), Measure.restrict_eq_zero.mpr z]
  simp

theorem decompose : ∃ N h, Splits μ ν N h ∧
    ∀ M k, Splits μ ν M k → h =ᵐ[μ] k ∧ μ (N ∆ M) = 0 ∧ ν (N ∆ M) = 0 := by
  obtain ⟨N, h, a⟩ := exists_split μ ν
  refine ⟨N, h, a, ?_⟩
  intro M k b
  have e : N =ᵐ[ν] M := ae_eq_set.mpr ⟨diff_null μ ν a b, diff_null μ ν b a⟩
  refine ⟨?_, measure_symmDiff_eq_zero_iff.mpr (ae_eq_set.mpr
    ⟨measure_mono_null sdiff_subset a.2.1, measure_mono_null sdiff_subset b.2.1⟩),
    measure_symmDiff_eq_zero_iff.mpr e⟩
  have q : (fun x => (h x : ℝ≥0∞)) =ᵐ[μ] fun x => (k x : ℝ≥0∞) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite a.2.2.1.coe_nnreal_ennreal
      b.2.2.1.coe_nnreal_ennreal
    intro A hA _
    have c := (a.2.2.2 A hA).symm.trans (b.2.2.2 A hA)
    rw [measure_congr (show A ∩ N =ᵐ[ν] A ∩ M from Filter.EventuallyEqSet.inter
      (show A =ᵐ[ν] A from Filter.EventuallyEqSet.rfl) e)] at c
    exact (ENNReal.add_left_inj (measure_ne_top ν _)).mp c
  filter_upwards [q] with x hx using ENNReal.coe_injective hx

end Arche.Lessons.Astra.AnaDensityAnalysis1.Decomposition
