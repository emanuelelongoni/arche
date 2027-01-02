import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Variation
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

def blend (s : ℝ) (μ ν : Measure ℂ) : Measure ℂ :=
  ENNReal.ofReal (1-s) • μ + ENNReal.ofReal s • ν

variable {S : Set ℂ} {s : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma blend_prob (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : 0 ≤ s) (h : s ≤ 1) : IsProbabilityMeasure (blend s μ ν) := by
  constructor
  simp [blend,← ENNReal.ofReal_add (sub_nonneg.mpr h) p]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma blend_on (hμ : OnSet S μ) (hν : OnSet S ν) (s : ℝ) : OnSet S (blend s μ ν) := by
  unfold OnSet at *
  simp [blend,hμ,hν]

lemma mix_comm (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (M : ℝ) :
    mix M μ ν = mix M ν μ := by
  unfold mix
  rw [← Measure.prod_swap,integral_map measurable_swap.aemeasurable (kCont M).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  simp only [kM,Prod.fst_swap,Prod.snd_swap,norm_sub_rev]

lemma mix_left {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (hS : IsCompact S) (hμ : OnSet S μ) (hν : OnSet S ν) (hρ : OnSet S ρ)
    (p : 0 ≤ s) (h : s ≤ 1) (M : ℝ) :
    mix M (blend s μ ν) ρ = (1-s)*mix M μ ρ + s*mix M ν ρ := by
  have i := (int_mix hS hμ hρ M).smul_measure (ENNReal.ofReal_ne_top (r := 1-s))
  have j := (int_mix hS hν hρ M).smul_measure (ENNReal.ofReal_ne_top (r := s))
  unfold mix blend
  rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    integral_add_measure i j,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h),ENNReal.toReal_ofReal p,smul_eq_mul,smul_eq_mul]

lemma expand (hS : IsCompact S) (hμ : OnSet S μ) (hν : OnSet S ν)
    (p : 0 ≤ s) (h : s ≤ 1) (M : ℝ) :
    mix M (blend s μ ν) (blend s μ ν) =
      (1-s)^2 * mix M μ μ + 2*s*(1-s)*mix M ν μ + s^2*mix M ν ν := by
  have := blend_prob μ ν p h
  rw [mix_left hS hμ hν (blend_on hμ hν _) p h, mix_comm μ (blend s μ ν),
    mix_comm ν (blend s μ ν),mix_left hS hμ hν hμ p h,mix_left hS hμ hν hν p h,
    mix_comm μ ν]
  ring

lemma first {b v c : ℝ} (h : ∀ s : ℝ, 0 < s → s < 1 →
    v ≤ (1-s)^2*v + 2*s*(1-s)*c + s^2*b) : v ≤ c := by
  have t : Tendsto (fun s : ℝ => c + s*((v-2*c+b)/2)) (𝓝[>] 0) (𝓝 c) := by
    simpa [ContinuousWithinAt] using (continuous_iff_continuousAt.mp
      (show Continuous (fun s : ℝ => c + s*((v-2*c+b)/2)) by fun_prop) 0).continuousWithinAt
        (s := Ioi 0)
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s ps hs
  have sp : 0 < s := ps
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  linarith only [h s sp hs]

/-- First variation of the energy. Expand on continuous truncations,
then pass to the full energy of the competitor by monotone convergence. -/
theorem variation (hS : IsCompact S) (hμ : OnSet S μ) (hν : OnSet S ν)
    {v b c : ℝ} (hv : V S = v) (e : I μ μ = v) (f : I ν ν ≤ b)
    (hc : c < v) : ∃ M, c < mix M ν μ := by
  obtain ⟨R,pR,hR⟩ := radius hS
  by_contra! h
  apply hc.not_ge
  apply first (b := b)
  intro s ps hs
  have := blend_prob μ ν ps.le hs.le
  have g := blend_on hμ hν s
  have z : (v:EReal) ≤ I (blend s μ ν) (blend s μ ν) := by
    rw [← hv]
    exact sInf_le ⟨_,inferInstance,g,rfl⟩
  apply EReal.coe_le_coe_iff.mp
  apply z.trans
  apply leOf g pR hR
  intro m
  let M := (m:ℝ) - Real.log R
  change (mix M (blend s μ ν) (blend s μ ν) : EReal) ≤ _
  rw [expand hS hμ hν ps.le hs.le,EReal.coe_le_coe_iff]
  have l : mix M μ μ ≤ v := EReal.coe_le_coe_iff.mp ((kLe hμ pR hR m).trans_eq e)
  have t : mix M ν ν ≤ b := EReal.coe_le_coe_iff.mp ((kLe hν pR hR m).trans f)
  have : 0 ≤ 1-s := sub_nonneg.mpr hs.le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left l (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (by positivity))) (mul_le_mul_of_nonneg_left t (sq_nonneg _))

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Variation
