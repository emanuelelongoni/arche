import Arche.Lessons.Astra.AnaPiecesComputation1.LayerBounds
import Arche.Lessons.Astra.AnaPiecesComputation1.LayerGrid
namespace Arche.Lessons.Astra.AnaPiecesComputation1.Layer
open MeasureTheory Set Real Filter Topology
noncomputable section

lemma flat (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g 0 x) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    g x = g 0 := by
  rcases hx.1.eq_or_lt with e|e
  · rw [← e]
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) e
    (hg.mono (Icc_subset_Icc le_rfl hx.2))
    (fun y hy => hd y ⟨hy.1,hy.2.trans_le hx.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr e.ne'))

def ClassicalSol (ε : ℝ) (u v : ℝ → ℝ) :=
  ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x) x ∧ HasDerivAt v ((v x - 1)/ε) x

lemma formula (ε : ℝ) (he : 0 < ε) (u v : ℝ → ℝ) (sol : ClassicalSol ε u v)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    u x = x - (exp (x/ε)-1)/(exp (1/ε)-1) := by
  obtain ⟨cu,cv,u0,u1,ode⟩ := sol
  let w := fun t => u t - t
  let g := fun t => w t - ε*(v t-1)
  let C := g 0
  have cw : ContinuousOn w (Icc 0 1) := cu.sub continuousOn_id
  have dw (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt w (v t-1) t :=
    (ode t ht).1.sub (hasDerivAt_id' t)
  have const (t) (ht : t ∈ Icc (0:ℝ) 1) : g t = C := by
    apply flat g (cw.sub (continuousOn_const.mul (cv.sub continuousOn_const))) _ t ht
    intro y hy
    convert (dw y hy).sub (((ode y hy).2.sub_const 1).const_mul ε) using 1
    field_simp
    ring
  let F := fun t => (w t - C) * exp (-(t/ε))
  have eq (t) (ht : t ∈ Icc (0:ℝ) 1) : w t = C*(1-exp (t/ε)) := by
    have aux : F t = F 0 := by
      apply flat F ((cw.sub continuousOn_const).mul (by fun_prop)) _ t ht
      intro y hy
      have z := const y (Ioo_subset_Icc_self hy)
      change w y - ε*(v y-1) = C at z
      convert ((dw y hy).sub_const C).mul (((hasDerivAt_id' y).div_const ε).neg.exp) using 1
      rw [← z]
      field_simp
      ring
    change (w t - C) * exp (-(t/ε)) = (u 0 - 0 - C)*exp (-(0/ε)) at aux
    rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos _).ne', u0] at aux
    simp only [zero_div, neg_zero, exp_zero] at aux
    linarith
  have endpt := eq 1 (by simp)
  change u 1 - 1 = _ at endpt
  rw [u1] at endpt
  have val := eq x hx
  change u x - x = _ at val
  have den : 0 < exp (1/ε) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  suffices x - u x = (exp (x/ε)-1)/(exp (1/ε)-1) by linarith
  rw [eq_div_iff den.ne']
  linear_combination (1-exp (1/ε))*val + (exp (x/ε)-1)*endpt

def localResidual (ε h : ℝ) (U V : ℕ → ℝ) (i : ℕ) : ℝ :=
  let d := (U (i+1)-U i)/h
  let c := (V (i+1)-V i)/h
  ∫ t in (0:ℝ)..h, ε*d*c + (d-1)*(V i+c*t)

lemma affine (ε h d c v : ℝ) :
    (∫ t in (0:ℝ)..h, ε*d*c + (d-1)*(v+c*t)) =
      ε*d*c*h + (d-1)*(h/2)*(v+(v+c*h)) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  · simp only [smul_eq_mul]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

open LayerBounds LayerGrid

theorem certificate (ε : ℝ) (he : 0 < ε) :
    (∀ u v, ClassicalSol ε u v → ∀ x ∈ Icc (0:ℝ) 1,
      u x = x - (exp (x/ε)-1)/(exp (1/ε)-1)) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ U : ℕ → ℝ, U 0 = 0 → U m = 0 →
      (∀ V : ℕ → ℝ, V 0 = 0 → V m = 0 →
        ∑ i ∈ Finset.range m, localResidual ε (1/m) U V i = 0) →
      Claims ε (1/m) m U) ∧
    (∀ u v, Hzero u → Hzero v →
      ε * slopeNorm u ^ 2 = form ε u u ∧ |form ε u v| ≤ (1+ε) * slopeNorm u * slopeNorm v) := by
  refine ⟨formula ε he, ?_, bounds ε he⟩
  intro m hm U u0 um hw
  apply grid ε he m hm U
  refine ⟨u0,um,?_⟩
  intro V v0 vm
  rw [← hw V v0 vm]
  apply Finset.sum_congr rfl
  intro i _
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have nz : (1:ℝ)/m ≠ 0 := by positivity
  unfold cell localResidual
  dsimp only
  rw [affine, div_mul_cancel₀ _ nz]
  ring

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Layer
