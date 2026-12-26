import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Roof

open MeasureTheory
noncomputable section

def cell (n : ℕ) := Ico (n:ℝ) (n+1)
def block (n : ℕ) := (cell n).indicator (fun _ => 1 / (n:ℝ))

private lemma disj : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  intro i j h
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  rcases h.lt_or_gt with h|h
  · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact hi.2.not_ge (t.trans hj.1)
  · have t : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    exact hj.2.not_ge (t.trans hi.1)

theorem certificate :
    (∀ n x, 0 ≤ block n x) ∧ (∀ n, Integrable (block n)) ∧
    (∀ n, (∫ x, block n x) = 1 / (n:ℝ)) ∧
    (∀ x, Tendsto (fun n => block n x) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ x, block n x) atTop (𝓝 0) ∧
    (∀ n, ∀ x ∈ cell n, IsGreatest (range fun k => block k x) (1 / (n:ℝ))) ∧
    ¬ ∃ g : ℝ → ℝ, Integrable g ∧ ∀ n : ℕ, 1 ≤ n → ∀ x, block n x ≤ g x := by
  have hn (n : ℕ) (x : ℝ) : 0 ≤ block n x :=
    indicator_nonneg (fun _ _ => by positivity) _
  have ar (n : ℕ) : (∫ x, block n x) = 1 / (n:ℝ) := by
    rw [block, cell, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico]
    simp
  refine ⟨hn, ?_, ar, ?_, by simpa only [ar] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)), ?_, ?_⟩
  · intro n
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n h
    exact (indicator_of_notMem (show x ∉ cell n from fun hx => h.not_ge hx.1) _).symm
  · intro n x hx
    refine ⟨⟨n,indicator_of_mem hx _⟩, ?_⟩
    rintro _ ⟨k,rfl⟩
    by_cases h : k = n
    · subst k
      exact le_of_eq (indicator_of_mem hx _)
    · change block k x ≤ 1 / (n:ℝ)
      rw [block, indicator_of_notMem (show x ∉ cell k from fun hk =>
        Set.disjoint_left.mp (disj h) hk hx)]
      positivity
  · rintro ⟨g,hg,h⟩
    have sum := (hasSum_integral_iUnion (s := cell) (fun _ => measurableSet_Ico)
      disj hg.integrableOn).summable
    apply Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) sum
    have ge (x : ℝ) : 0 ≤ g x := (hn 1 x).trans (h 1 le_rfl x)
    by_cases he : n = 0
    · subst n
      simp only [Nat.cast_zero, div_zero]
      exact integral_nonneg ge
    · rw [← ar n, block, integral_indicator (show MeasurableSet (cell n) from measurableSet_Ico)]
      apply setIntegral_mono_on (integrableOn_const (by simp)) hg.integrableOn measurableSet_Ico
      intro x hx
      change x ∈ cell n at hx
      simpa only [block, indicator_of_mem hx] using h n (by omega) x

end

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Roof
