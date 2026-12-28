import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Weights
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {e f : Fin n → Ω → ℝ} {v : ℝ}

structure Noise (μ : Measure Ω) (e f : Fin n → Ω → ℝ) (v : ℝ) : Prop where
  old : ∀ i, MemLp (e i) 2 μ
  fresh : ∀ i, MemLp (f i) 2 μ
  mean : ∀ i, ∫ z, e i z ∂μ = 0
  mean' : ∀ i, ∫ z, f i z ∂μ = 0
  cov : ∀ i j, ∫ z, e i z * e j z ∂μ = if i = j then v else 0
  var : ∀ i, ∫ z, f i z ^ 2 ∂μ = v
  cross : ∀ i j, ∫ z, f i z * e j z ∂μ = 0

theorem weighted (h : Noise μ e f v) (i : Fin n) (w : Fin n → ℝ) (d : ℝ) :
    Integrable (fun z => (d + f i z - ∑ j, w j * e j z)^2) μ ∧
      (∫ z, (d + f i z - ∑ j, w j * e j z)^2 ∂μ) = d^2 + v * (1 + ∑ j, w j ^ 2) := by
  let L (z : Ω) := ∑ j, w j * e j z
  have hl : MemLp L 2 μ := memLp_finsetSum _ fun j _ => (h.old j).const_mul (w j)
  have hm (g : Ω → ℝ) (hg : MemLp g 2 μ) :
      (∫ z, g z * L z ∂μ) = ∑ j, w j * ∫ z, g z * e j z ∂μ := by
    simp only [L, Finset.mul_sum, mul_left_comm (g _) (w _)]
    rw [integral_finsetSum (f := fun j z => w j * (g z * e j z)) _ fun j _ => (hg.integrable_mul (h.old j)).const_mul (w j)]
    simp only [integral_const_mul]
  have hm0 : (∫ z, L z ∂μ) = 0 := by
    simpa [h.mean] using hm (fun _ => 1) (memLp_const 1)
  have hc : (∫ z, f i z * L z ∂μ) = 0 := by
    simp [hm _ (h.fresh i), h.cross]
  have h2 : (∫ z, L z ^ 2 ∂μ) = v * ∑ j, w j ^ 2 := by
    simp only [sq, hm _ hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_comm (L _) (e j _), hm _ (h.old j), h.cov]
    simp [mul_ite]
    ring
  let D (z : Ω) := f i z - L z
  have hd : MemLp D 2 μ := (h.fresh i).sub hl
  have hd0 : (∫ z, D z ∂μ) = 0 := by
    unfold D
    rw [integral_sub ((h.fresh i).integrable (by norm_num)) (hl.integrable (by norm_num)),
      h.mean', hm0, sub_zero]
  have hd2 : (∫ z, D z ^ 2 ∂μ) = v + v * ∑ j, w j ^ 2 := by
    have hij : Integrable (fun z => f i z * L z) μ := (h.fresh i).integrable_mul hl
    simp only [D, sub_sq]
    simp_rw [mul_assoc (2 : ℝ) (f i _) (L _)]
    rw [integral_add (f := fun z => f i z ^ 2 - 2 * (f i z * L z)) ((h.fresh i).integrable_sq.sub (hij.const_mul 2)) hl.integrable_sq,
      integral_sub (h.fresh i).integrable_sq (hij.const_mul 2), integral_const_mul, hc, h2, h.var]
    ring
  simp_rw [add_sub_assoc]
  have hd1 : Integrable D μ := hd.integrable (by norm_num)
  refine ⟨((memLp_const d).add hd).integrable_sq, ?_⟩
  change (∫ z, (d + D z)^2 ∂μ) = _
  simp only [add_sq]
  rw [integral_add (f := fun z => d^2 + 2*d*D z) ((integrable_const _).add (hd1.const_mul (2*d))) hd.integrable_sq,
    integral_add (integrable_const _) (hd1.const_mul (2*d)), integral_const_mul, hd0, hd2]
  simp
  ring

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Weights
