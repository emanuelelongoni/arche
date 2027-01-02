import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arche.Lessons.Astra.AnaLengthAnalysis3.Small

noncomputable def cover (q : ℕ → ℚ) (ε : ℝ) : Set ℝ :=
  ⋃ k : ℕ, Ioo ((q k : ℝ) - ε / 2 / 2 ^ k / 2) ((q k : ℝ) + ε / 2 / 2 ^ k / 2)

theorem two_kinds :
    ∃ q : ℕ → ℚ, Function.Surjective q ∧
    (∀ ε : ℝ, 0 < ε → IsOpen (cover q ε) ∧ Dense (cover q ε) ∧
      volume (cover q ε) ≤ ENNReal.ofReal ε) ∧
    let N := ⋂ m : ℕ, cover q (1 / (m + 1 : ℝ))
    let F := fun m : ℕ => (cover q (1 / (m + 1 : ℝ)))ᶜ
    volume N = 0 ∧ Nᶜ = ⋃ m, F m ∧ N ∪ (⋃ m, F m) = univ ∧
      ∀ m, IsClosed (F m) ∧ ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ F m := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  have good (ε : ℝ) (he : 0 < ε) : IsOpen (cover q ε) ∧ Dense (cover q ε) ∧
      volume (cover q ε) ≤ ENNReal.ofReal ε := by
    refine ⟨isOpen_iUnion fun _ => isOpen_Ioo, ?_, ?_⟩
    · refine Dense.mono ?_ (Rat.denseRange_cast (𝕜 := ℝ))
      rintro _ ⟨p,rfl⟩
      obtain ⟨k,rfl⟩ := hq p
      have hp : 0 < ε / 2 / 2 ^ k / 2 := by positivity
      exact mem_iUnion.mpr ⟨k, sub_lt_self _ hp, lt_add_of_pos_right _ hp⟩
    · refine (measure_iUnion_le _).trans ?_
      calc
        _ = ∑' k : ℕ, ENNReal.ofReal (ε / 2 / 2 ^ k) := by
          apply tsum_congr
          intro k
          rw [Real.volume_Ioo]
          congr 1
          ring
        _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (hasSum_geometric_two' ε).summable, (hasSum_geometric_two' ε).tsum_eq]
  refine ⟨q, hq, good, ?_⟩
  intro N F
  have g (m : ℕ) := good (1 / (m + 1 : ℝ)) (by positivity)
  have e : Nᶜ = ⋃ m, F m := compl_iInter _
  refine ⟨?_, e, by rw [← e, union_compl_self], fun m => ⟨(g m).1.isClosed_compl, ?_⟩⟩
  · have t := ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at t
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' t fun m =>
      (measure_mono (iInter_subset _ m)).trans (g m).2.2)
  · intro a b h sub
    obtain ⟨x, hx, hab⟩ := (g m).2.1.exists_between h
    exact sub hab hx

end Arche.Lessons.Astra.AnaLengthAnalysis3.Small
