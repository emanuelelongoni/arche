import Arche.Lessons.FourierPointwise.Gibbs

open Filter Set MeasureTheory Topology
open scoped Real
open Arche.Lessons.FourierPointwise Kernel Gibbs
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Saw

lemma mean :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, |s n x - w x|^2) atTop (𝓝 0) := by
  have mw : Measurable w :=
    measurable_of_tendsto_metrizable (f := s) (fun n => (s_cont n).measurable)
      (tendsto_pi_nhds.mpr converge)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := fun n x => |s n x - w x|^2) (f := fun _ => (0:ℝ)) (fun _ => 4)
    (fun n => (((s_cont n).measurable.sub mw).abs.pow_const 2).aestronglyMeasurable)
    (by simp) (fun n => Eventually.of_forall fun x => by
      have h1 : |s n x| ≤ 1 := by
        rw [s,abs_div,abs_of_pos Real.pi_pos,div_le_one Real.pi_pos]
        exact sines_bound n x
      have h2 : |w x| ≤ 1 := by
        unfold w
        split
        · norm_num
        · rw [abs_le]; constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]
      have hu : |s n x - w x| ≤ 2 := by linarith [abs_sub (s n x) (w x)]
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (s n x - w x)])
    (Eventually.of_forall fun x => by simpa using (((converge x).sub_const (w x)).abs.pow 2))
  simpa using h

theorem answers :
    (∀ x, Tendsto (fun n => s n x) atTop (𝓝 (w x))) ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ x, |s n x - w x| < ε) ∧
    (∃ M : ℕ → ℝ, (∀ n, IsGreatest (range (s n)) (M n)) ∧
      ¬ Tendsto M atTop (𝓝 (1/2))) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, |s n x - w x|^2) atTop (𝓝 0) := by
  obtain ⟨M,hm,ht⟩ := gibbs.2.2.2.1
  simp only [partialSum,Complex.ofReal_re] at hm
  refine ⟨converge,?_,⟨M,hm,fun h => ?_⟩,mean⟩
  · intro hyp
    obtain ⟨m,h⟩ := hyp 0.08 (by norm_num)
    obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop m).and (ht.eventually (lt_mem_nhds G_big))).exists
    obtain ⟨x,hx⟩ := (hm n).1
    linarith [(abs_lt.mp (h n hn x)).2,w_lt x]
  · linarith [tendsto_nhds_unique ht h,G_big]
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Saw
