import Arche.Lessons.EntirePaths.ResiduePaths
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Holes

open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.ComplexAnalysis.Residue
theorem certificate {γ : ℝ → ℂ} {a b : ℝ} (p : Closed γ a b)
    (h : 1 ∉ trace γ a b) (k : -1 ∉ trace γ a b)
    (u : wind γ a b 1 = 2) (v : wind γ a b (-1) = -1) :
    (2*π*I)⁻¹ * along (fun z => 3/(z-1) + 4/(z+1) + 5/(z-1)^2) γ a b = 2 := by
  let B : ℕ → ℂ := fun i => if i = 0 then 3 else 5
  let C : ℕ → ℂ := fun _ => 4
  have it (s : ℂ) (hs : s ∉ trace γ a b) (n : ℕ) (d : ℕ → ℂ) :
      IntervalIntegrable (fun t => part n d s (γ t) * deriv γ t) volume a b := by
    apply integrable p
    unfold part
    exact continuousOn_finsetSum _ fun j _ t ht =>
      (termDiff (d j) (-(j:ℤ)-1) (show γ t ≠ s from fun e => hs ⟨t,ht,e⟩)).continuousAt.comp_continuousWithinAt (p.cont t ht)
  have e : along (fun z => 3/(z-1) + 4/(z+1) + 5/(z-1)^2) γ a b =
      along (part 1 B 1) γ a b + along (part 0 C (-1)) γ a b := by
    unfold along
    rw [← intervalIntegral.integral_add (it _ h 1 B) (it _ k 0 C)]
    apply intervalIntegral.integral_congr
    intro t _
    simp [part,B,C,Finset.sum_range_succ,div_eq_mul_inv,sub_neg_eq_add,
      show (-1-1:ℤ) = -↑(2:ℕ) by decide,zpow_neg]
    ring
  rw [e,principal p h,principal p k,u,v,← mul_add,inv_mul_cancel_left₀ two_pi_I_ne_zero]
  norm_num [B,C]
end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Holes
