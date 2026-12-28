import Arche.Lessons.Statistics.SteinParadox
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Center

open MeasureTheory ProbabilityTheory WithLp
open Arche.Lessons.Statistics.SteinParadox
open scoped InnerProductSpace

noncomputable section

variable {d k : ℕ}

def mean (y : Fin d → ℝ) : ℝ := (∑ i, y i) / d

def residual (y : Fin d → ℝ) : Fin d → ℝ := fun i => y i - mean y

def V (y : Fin d → ℝ) := ∑ i, (y i - mean y)^2

def estimate (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  mean y + (1 - ((d : ℝ)-3) / V y) * (y i - mean y)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Rotation (n : ℕ) := E n ≃ₗᵢ[ℝ] E n

private def rotate (L : Rotation d) (y : Fin d → ℝ) := ofLp (L (toLp 2 y))

private lemma rotate_sub (L : Rotation d) (x y : Fin d → ℝ) :
    rotate L (x - y) = rotate L x - rotate L y := by
  simp [rotate]

private lemma rotate_smul (L : Rotation d) (a : ℝ) (x : Fin d → ℝ) :
    rotate L (a • x) = a • rotate L x := by
  simp [rotate]

private abbrev std (n : ℕ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

private lemma rotation_std (L : Rotation d) : MeasurePreserving (rotate L) (std d) (std d) := by
  have h₁ : MeasurePreserving (toLp 2 : (Fin d → ℝ) → E d) (std d)
      (stdGaussian (E d)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h₂ : MeasurePreserving L (stdGaussian (E d)) (stdGaussian (E d)) :=
    ⟨by fun_prop, stdGaussian_map L⟩
  have h₃ : MeasurePreserving (ofLp : E d → Fin d → ℝ) (stdGaussian (E d)) (std d) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  exact h₃.comp (h₂.comp h₁)

private lemma translate (μ : Fin d → ℝ) : MeasurePreserving (· + μ) (std d) (law μ 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun i x => x + μ i) (fun _ => by fun_prop)
  simpa only [gaussianReal_map_add_const, zero_add, law, normal, one_pow, Real.toNNReal_one]
    using h

private lemma rotatedLaw (L : Rotation d) (μ : Fin d → ℝ) :
    MeasurePreserving (rotate L) (law μ 1) (law (rotate L μ) 1) := by
  refine ⟨(rotation_std L).measurable, ?_⟩
  rw [← (translate μ).map_eq, Measure.map_map (rotation_std L).measurable (translate μ).measurable]
  have h : rotate L ∘ (· + μ) = (· + rotate L μ) ∘ rotate L := by
    funext x
    simp [rotate]
  rw [h]
  exact ((translate (rotate L μ)).comp (rotation_std L)).map_eq

/-- Drop the first coordinate in the rotated axes. -/
private def B (L : Rotation (k+1)) (y : Fin (k+1) → ℝ) (i : Fin k) :=
  rotate L y ((0 : Fin (k+1)).succAbove i)

private lemma tailLaw (L : Rotation (k+1)) (μ : Fin (k+1) → ℝ) :
    MeasurePreserving (B L) (law μ 1) (law (B L μ) 1) := by
  have h := measurePreserving_piFinSuccAbove (fun i => normal (rotate L μ i) 1) 0
  exact (measurePreserving_snd.comp h).comp (rotatedLaw L μ)

private lemma splitRisk (L : Rotation (k+1)) (x y : Fin (k+1) → ℝ) :
    nsq (x - y) = (rotate L x 0 - rotate L y 0)^2 + nsq (B L x - B L y) := by
  have h : nsq (x - y) = nsq (rotate L (x - y)) := by
    change (∑ i, ((toLp 2 (x-y) : E (k+1)) i)^2) =
      ∑ i, (L (toLp 2 (x-y)) i)^2
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, L.norm_map]
  rw [h, rotate_sub, nsq, Fin.sum_univ_succAbove _ 0]
  rfl

/-- The first axis is parallel to the all-ones vector. -/
private def ones (n : ℕ) : E n := toLp 2 (fun _ => (1 : ℝ))

private def Aligned (L : Rotation (k+1)) :=
  L (ones (k+1)) = EuclideanSpace.single 0 ‖ones (k+1)‖

private lemma alignment (k : ℕ) : ∃ L : Rotation (k+1), Aligned L := by
  let a := ones (k+1)
  let b := EuclideanSpace.single (0 : Fin (k+1)) ‖a‖
  have he : ‖a‖ = ‖b‖ := by simp [b, EuclideanSpace.single]
  exact ⟨(ℝ ∙ (a - b))ᗮ.reflection, Submodule.reflection_sub he⟩

private lemma centered {L : Rotation (k+1)} (hl : Aligned L) (y : Fin (k+1) → ℝ) :
    rotate L (residual y) 0 = 0 ∧ B L (residual y) = B L y ∧ V y = nsq (B L y) := by
  have hm : ∑ i, residual y i = 0 := by
    simp only [residual, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mean]
    field_simp
    <;> ring
  have ho : ⟪ones (k+1), toLp 2 (residual y)⟫_ℝ = 0 := by
    simpa [ones, PiLp.inner_apply] using hm
  have hn : ones (k+1) ≠ 0 := by
    intro h
    have hu := congrArg (fun x : E (k+1) => x 0) h
    simp [ones] at hu
  unfold Aligned at hl
  rw [← L.inner_map_map, hl, EuclideanSpace.inner_single_left] at ho
  have hz : rotate L (residual y) 0 = 0 := by
    exact (mul_eq_zero.mp ho).resolve_left (by simp [hn])
  have ht : B L (residual y) = B L y := by
    have he : residual y = y - mean y • (fun _ => (1:ℝ)) := by ext; simp [residual]
    funext i
    unfold B
    rw [he, rotate_sub, rotate_smul]
    have hr : rotate L (fun _ => 1) = Pi.single 0 ‖ones (k+1)‖ :=
      congrArg (fun x : E (k+1) => ofLp x) hl
    simp [hr, Pi.single_apply, Fin.succAbove_ne]
  refine ⟨hz, ht, ?_⟩
  have hz' : rotate L 0 = 0 := by simp [rotate]
  have hb : B L 0 = 0 := by funext i; rw [B, hz']; rfl
  change nsq (residual y) = _
  simpa only [sub_zero, hz', hb, hz, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    zero_add, ht] using splitRisk L (residual y) 0

private lemma decomposition {L : Rotation (k+1)} (hl : Aligned L) (μ y : Fin (k+1) → ℝ) :
    nsq (estimate y - μ) =
    nsq (y - μ) - nsq (B L y - B L μ) + nsq (delta 1 (B L y) - B L μ) := by
  obtain ⟨hz, ht, hv⟩ := centered hl y
  let c := ((k : ℝ)-2) / V y
  have he : estimate y = y - c • residual y := by
    funext i
    simp only [estimate, residual, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have e0 : rotate L (estimate y) 0 = rotate L y 0 := by
    rw [he, rotate_sub, rotate_smul]
    simp [hz]
  have e1 : B L (estimate y) = delta 1 (B L y) := by
    have hb : B L (estimate y) = B L y - c • B L (residual y) := by
      funext i
      unfold B
      rw [he, rotate_sub, rotate_smul]
      rfl
    rw [hb, ht]
    unfold c
    rw [hv]
    unfold delta
    split_ifs with h
    · simp [h]
    · ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [splitRisk L (estimate y) μ, splitRisk L y μ, e0, e1]
  ring

private lemma transfer (L : Rotation (k+1)) (μ : Fin (k+1) → ℝ)
    (g : (Fin k → ℝ) → ℝ) (hg : Integrable g (law (B L μ) 1)) :
    Integrable (fun y => g (B L y)) (law μ 1) ∧
    (∫ y, g (B L y) ∂law μ 1) = ∫ z, g z ∂law (B L μ) 1 := by
  have hp := tailLaw L μ
  refine ⟨hp.integrable_comp_of_integrable hg, ?_⟩
  have hm := hg.aestronglyMeasurable
  rw [← hp.map_eq] at hm ⊢
  exact (integral_map hp.measurable.aemeasurable hm).symm

/-- Shrink the deviations from the observed mean. The unchanged first coordinate
contributes the same risk to the original and the new estimate. The other coordinates
form an ordinary James–Stein problem of dimension d − 1. -/
theorem certificate {d : ℕ} (hd : 4 ≤ d) (μ : Fin d → ℝ) :
    law μ 1 {y | V y = 0} = 0 ∧
    Integrable (fun y => ∑ i, (estimate y i - μ i)^2) (law μ 1) ∧
    (∫ y, ∑ i, (estimate y i - μ i)^2 ∂law μ 1) < d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨L, hl⟩ := alignment k
  obtain ⟨hz, _, _, hδ, he, hlt, _, _⟩ :=
    steinParadox (by omega : 3 ≤ k) zero_lt_one (B L μ)
  constructor
  · have hset : {y | V y = 0} = B L ⁻¹' ({0} : Set (Fin k → ℝ)) := by
      ext y
      simp only [Set.mem_ofPred, (centered hl y).2.2, nsq_eq_zero, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset, ← hz, ← (tailLaw L μ).map_eq,
      Measure.map_apply (tailLaw L μ).measurable (measurableSet_singleton _)]
  obtain ⟨hu, eu⟩ := plain μ 1
  obtain ⟨hv, ev⟩ := plain (B L μ) 1
  obtain ⟨h₁, e₁⟩ := transfer L μ (fun z => nsq (z - B L μ)) hv
  obtain ⟨h₂, e₂⟩ := transfer L μ (fun z => nsq (delta 1 z - B L μ)) hδ
  have eu' : (∫ y, nsq (y - μ) ∂law μ 1) = ((k+1:ℕ):ℝ) := by
    simpa only [one_pow, mul_one] using eu
  have ev' : (∫ y, nsq (B L y - B L μ) ∂law μ 1) = k := by
    simpa only [one_pow, mul_one] using e₁.trans ev
  have eδ : (∫ y, nsq (delta 1 (B L y) - B L μ) ∂law μ 1) < k := by
    simpa only [one_pow, mul_one] using e₂.trans_lt (he.trans_lt hlt)
  change Integrable (fun y => nsq (estimate y - μ)) (law μ 1) ∧
    (∫ y, nsq (estimate y - μ) ∂law μ 1) < _
  simp_rw [decomposition hl]
  have hu' : Integrable (fun y => nsq (y - μ)) (law μ 1) := hu
  refine ⟨(hu'.sub h₁).add h₂, ?_⟩
  rw [integral_add (hu'.sub h₁) h₂, integral_sub hu' h₁, eu', ev']
  linarith

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Center
