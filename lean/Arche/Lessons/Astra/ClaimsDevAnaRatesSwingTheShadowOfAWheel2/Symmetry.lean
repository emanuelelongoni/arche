import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Symmetry
open Set

theorem reflect {V : ℝ → ℝ} {a h : ℝ} {x : ℝ → ℝ} {U : Set ℝ} {K : NNReal}
    (lip : LipschitzOnWith K (deriv V) U) (hx : Shared.Motion V a h x)
    (stay : ∀ t, x t ∈ U) (s : ℝ) (hs : deriv x s = 0) (t : ℝ) :
    x (2*s-t) = x t := by
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p => (p.2, -deriv V p.1)
  have hF (r : ℝ) : LipschitzOnWith (K+1) (F r) (U ×ˢ univ) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    change dist (p.2, -deriv V p.1) (q.2, -deriv V q.1) ≤ _
    rw [Prod.dist_eq, Prod.dist_eq, dist_neg_neg, NNReal.coe_add, NNReal.coe_one,
      add_mul, one_mul]
    have ha := lip.dist_le_mul p.1 hp.1 q.1 hq.1
    have hb : dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
    have hc : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    have hd := mul_le_mul_of_nonneg_left hb K.coe_nonneg
    exact max_le (hc.trans (le_add_of_nonneg_left (by positivity)))
      ((ha.trans hd).trans (le_add_of_nonneg_right (by positivity)))
  have dr (r : ℝ) : HasDerivAt (fun r => 2*s-r) (-1) r :=
    (hasDerivAt_id' r).const_sub _
  have dx (r : ℝ) : HasDerivAt (fun u => x (2*s-u)) (-deriv x (2*s-r)) r :=
    ((hx.2.2 (2*s-r)).1.comp r (dr r)).congr_deriv (by ring)
  have dv (r : ℝ) : HasDerivAt (fun u => -deriv x (2*s-u)) (-deriv V (x (2*s-r))) r :=
    ((hx.2.2 (2*s-r)).2.comp r (dr r)).neg.congr_deriv (by ring)
  have eq := ODE_solution_unique_univ (v := F) (s := fun _ => U ×ˢ univ) (t₀ := s)
    (f := fun u => (x (2*s-u), -deriv x (2*s-u))) (g := fun u => (x u, deriv x u)) hF
    (fun r => ⟨(dx r).prodMk (dv r), stay _, mem_univ _⟩)
    (fun r => ⟨(hx.2.2 r).1.prodMk (hx.2.2 r).2, stay _, mem_univ _⟩)
    (by simp [two_mul, hs])
  exact congrArg Prod.fst (congrFun eq t)

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Symmetry
