import Arche.Lessons.Pde.PoissonBall

/-! The Dirichlet problem for a ball has a solution for each continuous function on the border. This
is `ana.pde.poisson-ball` for the unit ball, moved to any ball by the mean value property; it is used
in `prob.brownian.dirichlet`. -/

open MeasureTheory Metric Set Filter
open scoped Topology

namespace Arche.Lessons.Brownian.BallProblem
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.PoissonBall

variable {n : ℕ}

theorem exists_solution (hn : 0 < n) (a : E n) {r : ℝ} (hr : 0 < r) {g : E n → ℝ}
    (cg : ContinuousOn g (sphere a r)) :
    ∃ u : E n → ℝ, ContinuousOn u (closedBall a r) ∧ Harm (ball a r) u ∧ EqOn u g (sphere a r) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the function `f` for the unit ball, with the values `g(a + rθ)`
  let g' : S n → ℝ := fun θ => g (a + r • θ.1)
  have cg' : Continuous g' := cg.comp_continuous (by fun_prop) fun θ => by
    simp [norm_smul, hr.le]
  let f := extG g'
  let T : E n → E n := fun z => r⁻¹ • (z - a)
  have cT : Continuous T := by fun_prop
  have nT (z : E n) : ‖T z‖ = r⁻¹ * dist z a := by
    simp only [T, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm]
  have T1 : MapsTo T (closedBall a r) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, nT, inv_mul_le_iff₀ hr, mul_one]; exact hz
  have T2 : MapsTo T (ball a r) (B n) := fun z hz => by
    rw [mem_ball_zero_iff, nT, inv_mul_lt_iff₀ hr, mul_one]; exact hz
  have cu : ContinuousOn (f ∘ T) (closedBall a r) := (extCont cg').comp cT.continuousOn T1
  refine ⟨f ∘ T, cu, ((meanValue isOpen_ball).2 (cu.mono ball_subset_closedBall) ?_).2, fun z hz => ?_⟩
  · intro z t ht sub
    have hrt : 0 < r⁻¹ * t := by positivity
    have sub' : closedBall (T z) (r⁻¹ * t) ⊆ B n := by
      intro w hw
      have h1 : a + r • w ∈ closedBall z t := by
        have : a + r • w - z = r • (w - T z) := by
          simp only [T, smul_sub, smul_inv_smul₀ hr.ne']; abel
        rw [mem_closedBall, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hr.le]
        rw [mem_closedBall, dist_eq_norm] at hw
        calc r * ‖w - T z‖ ≤ r * (r⁻¹ * t) := by gcongr
          _ = t := by field_simp
      have h2 := T2 (sub h1)
      simpa [T, inv_smul_smul₀ hr.ne'] using h2
    have m := (means isOpen_ball (extHarm cg') hrt sub').1
    rw [fixedScale _ _ hrt] at m
    have m' := mul_left_cancel₀ (pow_pos hrt n).ne' m
    rw [fixedScale _ _ ht, Function.comp_apply, ← m']
    congr 2
    ext y
    simp only [Function.comp, T]
    congr 1
    rw [add_sub_right_comm, smul_add, smul_smul]
  · have h1 : T z ∈ S n := by
      rw [mem_sphere_zero_iff_norm, nT, mem_sphere.1 hz, inv_mul_cancel₀ hr.ne']
    simp only [Function.comp, f, extG, dite_eq_left h1, g']
    congr 1
    simp only [T, smul_inv_smul₀ hr.ne', add_sub_cancel]

end Arche.Lessons.Brownian.BallProblem
