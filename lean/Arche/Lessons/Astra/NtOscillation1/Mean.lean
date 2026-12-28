import Mathlib
namespace Arche.Lessons.Astra.NtOscillation1.Mean
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped ComplexOrder
def wave (x u : ℝ) := Complex.exp (Complex.I * x * u)
def ker (g : ℝ → ℝ) (d x u : ℝ) :=
  (g u : ℂ) * Complex.exp (-((d : ℂ) + Complex.I*x)*u)

structure Data (g : ℝ → ℝ) (r : ℝ → ℂ) : Prop where
  bounded : ∀ A : ℝ, ∃ B : ℝ, ∀ u ∈ Icc 0 A, |g u| ≤ B
  pos : ∃ A : ℝ, ∀ u ≥ A, 0 ≤ g u
  conv : ∀ d : ℝ, 0 < d → ∀ x, IntegrableOn (ker g d x) (Ici 0)
  lim : ∀ x, Tendsto (fun d : ℝ => (d : ℂ) * ∫ u in Ici 0, ker g d x u)
    (𝓝[>] 0) (𝓝 (r x))

theorem mean {g r} (h : Data g r) {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ι → ℂ)
    (hp : ∀ u, 0 ≤ ∑ i ∈ s, c i * wave (f i) (-u)) :
    0 ≤ ∑ i ∈ s, c i * r (f i) := by
  let P (u : ℝ) := ∑ i ∈ s, c i * wave (f i) (-u)
  obtain ⟨A,hA⟩ := h.pos
  obtain ⟨B,hB⟩ := h.bounded A
  have hc : Continuous P := by unfold P wave; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) A) hc.continuousOn
  let L := (Icc 0 A).indicator (fun _ : ℝ => ((-(B*C) : ℝ) : ℂ))
  let μ := volume.restrict (Ici (0:ℝ))
  have hL : Integrable L μ := by
    apply Integrable.mono_measure _ Measure.restrict_le_self
    exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_const.integrableOn_Icc)
  have hd : Tendsto (fun d : ℝ => (d : ℂ) * ∫ u, L u ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul
      (tendsto_const_nhds (x := ∫ u, L u ∂μ))
  refine le_of_tendsto_of_tendsto hd (tendsto_finsetSum s (fun i _ =>
    (h.lim (f i)).const_mul (c i))) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd' : 0 < d)
  let F (i : ι) (u : ℝ) := c i * ker g d (f i) u
  have hi : ∀ i ∈ s, Integrable (F i) μ := fun i _ => (h.conv d hd' (f i)).const_mul _
  have eq : ∑ i ∈ s, c i * ((d : ℂ) * ∫ u, ker g d (f i) u ∂μ) =
      (d : ℂ) * ∫ u, ∑ i ∈ s, F i u ∂μ := by
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, integral_const_mul]
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by simp [Complex.nonneg_iff, hd'.le])
  apply integral_mono_ae hL (integrable_finsetSum _ hi)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : 0 ≤ u)
  have e : ∑ i ∈ s, F i u = ((g u * exp (-d*u) : ℝ) : ℂ) * P u := by
    unfold P F ker wave
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [show -((d:ℂ)+Complex.I*f i)*u = -↑d*u + Complex.I*f i*(-↑u) by ring,
      Complex.exp_add]
    ring
  change L u ≤ ∑ i ∈ s, F i u
  rw [e]
  obtain ⟨hp1,hp2⟩ := Complex.nonneg_iff.mp (hp u)
  change 0 ≤ (P u).re at hp1
  change 0 = (P u).im at hp2
  by_cases huA : u ≤ A
  · have hm := hB u ⟨hu,huA⟩
    have hc' := (Complex.re_le_norm (P u)).trans (hC u ⟨hu,huA⟩)
    simp only [L, indicator_of_mem (show u ∈ Icc 0 A from ⟨hu,huA⟩), Complex.le_def,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, ← hp2,
      mul_zero, zero_mul, add_zero, sub_zero, and_true]
    have he : exp (-d*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hh := mul_le_mul (mul_le_mul hm he (exp_pos _).le ((abs_nonneg _).trans hm))
      hc' hp1 (by simpa using (abs_nonneg _).trans hm)
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (g u))
      (mul_nonneg (exp_pos (-d*u)).le hp1)]
  · simp only [L, indicator_of_notMem (show u ∉ Icc 0 A from fun hh => huA hh.2)]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨mul_nonneg (hA u (le_of_not_ge huA))
      (exp_pos _).le,rfl⟩) (hp u)

end
end Arche.Lessons.Astra.NtOscillation1.Mean
