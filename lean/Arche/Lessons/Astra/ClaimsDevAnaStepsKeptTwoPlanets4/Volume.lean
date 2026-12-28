import Mathlib
import Arche.Lessons.Mechanics.FlowDerivative
import Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Jacobi
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Volume
open Set
noncomputable section
open Filter Topology MeasureTheory
open Arche.Lessons.Mechanics FlowMap FlowDerivative

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
abbrev P (n : ℕ) := V n × V n
def field (a b : V n → V n) (z : P n) : P n := (a z.2, b z.1)

private lemma offDiag {a b : V n → V n} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (z : P n) : LinearMap.trace ℝ (P n) (fderiv ℝ (field a b) z).toLinearMap = 0 := by
  let A := (fderiv ℝ a z.2).toLinearMap
  let B := (fderiv ℝ b z.1).toLinearMap
  let L := A.comp (LinearMap.snd ℝ (V n) (V n))
  let R := B.comp (LinearMap.fst ℝ (V n) (V n))
  let i := LinearMap.inl ℝ (V n) (V n)
  let j := LinearMap.inr ℝ (V n) (V n)
  have e : (fderiv ℝ (field a b) z).toLinearMap = i.comp L + j.comp R := by
    have d := (((ha.differentiable (by decide)) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        (((hb.differentiable (by decide)) z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ)))
    have df : HasFDerivAt (field a b) _ z := d
    rw [df.fderiv]
    ext x <;> simp [i,j,L,R,A,B]
  have li : L.comp i = 0 := by ext x; simp [L,i]
  have rj : R.comp j = 0 := by ext x; simp [R,j]
  rw [e, map_add, LinearMap.trace_comp_comm' L i, LinearMap.trace_comp_comm' R j,
    li, rj, map_zero, zero_add]

private lemma forward {f : P n → P n} (hf : ContDiff ℝ 1 f)
    (tr : ∀ z, LinearMap.trace ℝ (P n) (fderiv ℝ f z).toLinearMap = 0)
    {T : ℝ} (ht : 0 ≤ T) {x} (h : Reaches f univ T x) :
    DifferentiableAt ℝ (flow f univ T) x ∧ (fderiv ℝ (flow f univ T) x).det = 1 := by
  obtain ⟨W,oW,xW,_,diff,sol⟩ := flowDerivative isOpen_univ hf.contDiffOn ht h
  have hT : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  refine ⟨((diff T hT).contDiffAt (oW.mem_nhds xW)).differentiableAt (by decide), ?_⟩
  obtain ⟨⟨start,eq⟩,_⟩ := sol x xW
  have d : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => (fderiv ℝ (flow f univ r) x).det)
      0 (Icc 0 T) t := fun t h' => Jacobi.zero (eq t h') (tr _)
  have c := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) d (by simp) ⟨le_rfl,ht⟩ hT
  rw [zero_mul] at c
  have e := sub_eq_zero.mp (norm_le_zero_iff.mp c)
  dsimp only at e start
  rw [e,start]
  simp [ContinuousLinearMap.det]

theorem certificate {a b : V n → V n} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (t : ℝ) :
    (∀ x, Reaches (field a b) univ t x →
      DifferentiableAt ℝ (flow (field a b) univ t) x ∧
      (fderiv ℝ (flow (field a b) univ t) x).det = 1) ∧
    ∀ B, NullMeasurableSet B volume → (∀ x ∈ B, Reaches (field a b) univ t x) →
      volume (flow (field a b) univ t '' B) = volume B := by
  have hf : ContDiff ℝ 1 (field a b) := (ha.comp contDiff_snd).prodMk (hb.comp contDiff_fst)
  have jac (x) (h : Reaches (field a b) univ t x) :
      DifferentiableAt ℝ (flow (field a b) univ t) x ∧
      (fderiv ℝ (flow (field a b) univ t) x).det = 1 := by
    rcases le_total 0 t with ht | ht
    · exact forward hf (offDiag ha hb) ht h
    have hn := neg_nonneg.mpr ht
    have h' := reaches_neg h
    obtain ⟨W,oW,xW,near,_⟩ := flowDerivative (f := -field a b) isOpen_univ hf.neg.contDiffOn hn h'
    have same : flow (field a b) univ t =ᶠ[𝓝 x] flow (-field a b) univ (-t) := by
      filter_upwards [oW.mem_nhds xW] with z hz
      have r := reaches_neg (near z hz (-t) ⟨hn, le_rfl⟩)
      rw [neg_neg, neg_neg] at r
      exact (flow_neg isOpen_univ hf.contDiffOn r).symm
    rw [same.differentiableAt_iff, same.fderiv_eq]
    exact forward hf.neg (offDiag ha.neg hb.neg) hn h'
  refine ⟨jac, fun B hB h => ?_⟩
  have : (volume : Measure (P n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image₀ (volume : Measure (P n)) hB
    (fun x hx => (jac x (h x hx)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun x hx y hy e => flow_injective isOpen_univ hf.contDiffOn (h x hx) (h y hy) e)]
  have one : ∀ x ∈ B, ENNReal.ofReal |(fderiv ℝ (flow (field a b) univ t) x).det| = 1 := by
    intro x hx
    rw [(jac x (h x hx)).2, abs_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun₀ hB one, setLIntegral_one]
end
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Volume
