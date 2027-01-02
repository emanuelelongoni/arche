import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Camera

open Set Function
open scoped Real
noncomputable section

/-- Index the arcs by their left endpoint. -/
def average (l : ℝ) (f : ℝ → ℂ) (x : ℝ) := (∫ u in x..x+l, f u) / (l : ℂ)

private lemma kernel {f : ℝ → ℂ} (hc : Continuous f) (hp : Periodic f 1)
    {l : ℝ} (hl : Irrational l) (h : ∀ x : ℝ, (∫ u in x..x+l, f u) = 0) :
    f = fun _ => 0 := by
  let F (x : ℝ) := ∫ u in (0:ℝ)..x, f u
  have per : Periodic F l := by
    intro x
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+l)), h, add_zero]
  have per' : Periodic f l := by
    have e : deriv F = f := funext fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv
    rw [← e]
    intro x
    have eq : (fun u => F (u+l)) = F := funext per
    rw [← deriv_comp_add_const,eq]
  have dense := dense_addSubgroupClosure_pair_iff (a := l) (b := 1) |>.mpr (by simpa)
  have eq : f = fun _ => f 0 := by
    funext x
    have sub : (AddSubgroup.closure {l,1} : Set ℝ) ⊆ {u | f u = f 0} := by
      intro u hu
      obtain ⟨m,k,rfl⟩ := AddSubgroup.mem_closure_pair.mp hu
      have t := ((per'.zsmul m).add_period (hp.zsmul k)) 0
      simpa using t
    exact (closure_minimal sub (isClosed_eq hc continuous_const)) (dense x)
  have n := h 0
  have ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne_zero
  rw [eq] at n
  have h0 : f 0 = 0 := by simpa [intervalIntegral.integral_const, Complex.real_smul, ne] using n
  exact eq.trans (funext fun _ => h0)

/-- Equality of every arc average determines every continuous one-periodic
pattern precisely when the arc length is irrational. -/
theorem certificate {l : ℝ} (hl : 0 < l) (_hl' : l < 1) :
    (∀ f g : ℝ → ℂ, Continuous f → Periodic f 1 → Continuous g → Periodic g 1 →
      average l f = average l g → f = g) ↔ Irrational l := by
  constructor
  · intro unique
    by_contra h
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational h
    let w := (q.den : ℝ) * (2 * π)
    have hw : w ≠ 0 := by have := q.den_pos; unfold w; positivity
    let f (x : ℝ) : ℂ := Real.cos (w*x)
    have hp : Periodic f 1 := by
      intro x
      unfold f
      rw [mul_add,mul_one]
      exact congrArg Complex.ofReal (Real.cos_add_nat_mul_two_pi (w*x) q.den)
    have shift (x : ℝ) : w*(x+l) = w*x + (q.num : ℝ)*(2*π) := by
      have nd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [mul_add,hq,Rat.cast_def]
      unfold w
      field_simp
    have a : average l f = average l (fun _ => 0) := by
      funext x
      unfold average f
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_mul_left _ hw,
        integral_cos, shift, Real.sin_add_int_mul_two_pi]
      simp
    have bad := congrFun (unique f _ (by unfold f; fun_prop) hp continuous_const
      (fun _ => rfl) a) 0
    simp [f] at bad
  · intro irr f g cf pf cg pg h
    have hp : Periodic (fun x => f x - g x) 1 := fun x => by simp only [pf x,pg x]
    have e := kernel (f := fun x => f x - g x) (cf.sub cg) hp irr fun x => by
      have a := congrFun h x
      unfold average at a
      rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      exact sub_eq_zero.mpr ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr hl.ne')).mp a)
    exact funext fun x => sub_eq_zero.mp (congrFun e x)

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Camera
