import Arche.Lessons.FourierSeries.Unique

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Finite
open Arche.Lessons.FourierSeries Bessel Fejer Filter Topology
noncomputable section

def partialSum (f : F) (N : ℕ) := poly (band N) (a f)
def Q : F := (1/3 : ℂ) • (e 3 - e 9) + (1/2 : ℂ) • (e 4 - e 8) + (e 5 - e 7)

lemma eval (n : ℤ) (N : ℕ) :
    (∑ i ∈ band N, inner ℂ (L (e i)) (L (e n))) = if n ∈ band N then 1 else 0 := by
  simp [orth]

lemma atZero (f : F) (N : ℕ) :
    partialSum f N 0 = ∑ i ∈ band N, inner ℂ (L (e i)) (L f) := by
  simp [partialSum,poly,sum_apply,smul_apply,coord,e]

theorem cut_a_block :
    partialSum Q 6 0 = 11/6 ∧ partialSum Q 7 0 = 5/6 ∧ partialSum Q 9 0 = 0 := by
  simp only [atZero,Q,map_add,map_sub,map_smul,inner_add_right,inner_sub_right,inner_smul_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eval]
  norm_num [band]

lemma coefficient (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    a (poly s c) n = if n ∈ s then c n else 0 := by
  rw [← coord]
  simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right, orth]
  simp

theorem without_completeness (s : Finset ℤ) (c : ℤ → ℂ) :
    (∀ᶠ N in atTop, partialSum (poly s c) N = poly s c) ∧
    BddAbove (Set.range fun N => ‖partialSum (poly s c) N 0‖) := by
  have ev : ∀ᶠ N in atTop, partialSum (poly s c) N = poly s c := by
    filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with N hN
    apply Unique.averages
    funext n
    rw [partialSum,coefficient]
    split
    · rfl
    · next h =>
        have hn : n ∉ s := by
          intro hs
          have := (Finset.le_sup (f := Int.natAbs) hs).trans hN
          simp only [band,Finset.mem_Icc] at h
          omega
        rw [coefficient,ite_eq_right hn]
  refine ⟨ev, ?_⟩
  have ht : Tendsto (fun N => partialSum (poly s c) N 0) atTop (𝓝 (poly s c 0)) :=
    tendsto_const_nhds.congr' (ev.mono fun N h => by dsimp; rw [h])
  exact ht.norm.bddAbove_range

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Finite
