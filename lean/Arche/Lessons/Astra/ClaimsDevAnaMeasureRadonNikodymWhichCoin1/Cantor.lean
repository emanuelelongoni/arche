import Arche.Lessons.MeasureTheory.CantorSet

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
open Arche.Lessons.MeasureTheory.CantorSet
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Cantor

/-- The j-th toss, starting at zero, contributes 0 or 2 times 3^(-(j+1)). -/
theorem certificate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ → Ω → Bool) (mb : ∀ i, Measurable (b i)) (ind : iIndepFun b P)
    (fair : ∀ i d, P (b i ⁻¹' {d}) = (2 : ℝ≥0∞)⁻¹) :
    let X := fun ω => value (fun i => b i ω)
    (∀ ω, Summable (term (fun i => b i ω))) ∧ Measurable X ∧
    (∀ x : ℝ, P.map X {x} = 0) ∧
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E = 0 ∧ P.map X E = 1 := by
  intro X
  have summ (ω : Ω) : Summable (term (fun i => b i ω)) := by
    have g := summable_geometric_of_lt_one (r := (1/3:ℝ)) (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ (g.mul_left 2)
    · intro i
      unfold term r
      split <;> positivity
    intro i
    unfold term r
    rw [pow_succ]
    split <;> nlinarith [show 0 ≤ (1/3:ℝ)^i by positivity]
  have mx : Measurable X := by
    have part (n : ℕ) : Measurable (fun ω => left (fun i => b i ω) n) := by
      unfold left
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (show Measurable (fun d : Bool => (if d then 2 else 0 : ℝ) * r (i+1))
        from Measurable.of_discrete).comp (mb i)
    exact measurable_of_tendsto_metrizable part
      (tendsto_pi_nhds.mpr fun ω => (summ ω).hasSum.tendsto_sum_nat)
  refine ⟨summ, mx, ?_, range value, compact.measurableSet, null, ?_⟩
  · intro x
    rw [Measure.map_apply mx (measurableSet_singleton x)]
    rcases (X ⁻¹' {x}).eq_empty_or_nonempty with e | ⟨ω,hω⟩
    · simp [e]
    have lim : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹)^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' lim fun n => ?_)
    let S := Finset.range n
    have sub : X ⁻¹' {x} ⊆ ⋂ i ∈ S, b i ⁻¹' {b i ω} := by
      intro y hy
      have eq := uniqueDigits (a₁ := fun i => b i y) (a₂ := fun i => b i ω)
        ((show X y = x from hy).trans (show X ω = x from hω).symm)
      exact mem_iInter₂.mpr fun i _ => congrFun eq i
    refine (measure_mono sub).trans_eq ?_
    rw [ind.measure_inter_preimage_eq_mul S (sets := fun i => {b i ω})
      (fun i _ => measurableSet_singleton _)]
    simp [fair,S]
  · rw [Measure.map_apply mx compact.measurableSet]
    have all : X ⁻¹' range value = univ := eq_univ_of_forall fun ω => ⟨fun i => b i ω,rfl⟩
    rw [all,measure_univ]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Cantor
