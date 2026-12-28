import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Arche.Lessons.Astra.ProbFamilies4.Uniform

/-- Normalized Lebesgue measure on [0,a]. -/
noncomputable def law (a : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Icc 0 a)

lemma probability {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (law a) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr ha).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

lemma different {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    law a (Ioc a b) = 0 ∧ 0 < law b (Ioc a b) := by
  have empty : Icc 0 a ∩ Ioc a b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x h
    exact h.2.1.not_ge h.1.2
  have sub : Ioc a b ⊆ Icc 0 b :=
    fun _ h => ⟨le_of_lt (ha.trans h.1), h.2⟩
  constructor
  · rw [law, cond_apply measurableSet_Icc,empty,measure_empty,mul_zero]
  · rw [law, cond_apply measurableSet_Icc,inter_eq_self_of_subset_right sub,
      Real.volume_Icc,Real.volume_Ioc]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

/-- Different right endpoints rule out even two positive densities relative to
the same measure. No restriction on the dimension of a statistic is needed. -/
theorem uniform : ∀ a b : ℝ, 0 < a → a < b →
    ¬ ∃ (μ : Measure ℝ) (p q : ℝ → ℝ),
      Measurable p ∧ (∀ x, 0 < p x) ∧ Measurable q ∧ (∀ x, 0 < q x) ∧
      law a = μ.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      law b = μ.withDensity (fun x => ENNReal.ofReal (q x)) := by
  rintro a b ha hab ⟨μ,p,q,hp,hpos,_,_,e,f⟩
  have left : μ ≪ law a := by
    rw [e]
    exact withDensity_absolutelyContinuous' hp.ennreal_ofReal.aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  have right : law b ≪ μ := by
    rw [f]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨hz,hb⟩ := different ha hab
  exact hb.ne' (right (left hz))

def Exclusion : Prop := ∀ (a b : ℝ), 0 < a → a < b → ∀ (d : ℕ)
    (μ : Measure ℝ) (T : ℝ → Fin d → ℝ), Measurable T → ∀
    (A : (Fin d → ℝ) → ℝ) (η ξ : Fin d → ℝ),
    ¬ (law a = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (η ⬝ᵥ T x - A η))) ∧
       law b = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ξ ⬝ᵥ T x - A ξ))))

theorem exponential : Exclusion := by
  intro a b ha hab d μ T hT A η ξ
  rintro ⟨e,f⟩
  have meas (v : Fin d → ℝ) : Measurable (fun x => Real.exp (v ⬝ᵥ T x - A v)) := by
    unfold dotProduct
    fun_prop
  exact uniform a b ha hab ⟨μ,_,_,meas η,fun _ => Real.exp_pos _,meas ξ,
    fun _ => Real.exp_pos _,e,f⟩

end Arche.Lessons.Astra.ProbFamilies4.Uniform
