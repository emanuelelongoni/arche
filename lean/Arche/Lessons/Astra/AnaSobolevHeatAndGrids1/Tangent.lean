import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Hessian
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Green

/-! Step 3. Vanishing tangential derivatives and cancellation of the flux on a straight side. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Tangent

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Divergence Divergence.Flow Hessian
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {p n x : Plane} {u : Scalar}

def τ (n : Plane) := (-n 1) • unit (0 : Fin 2) + (n 0) • unit (1 : Fin 2)

lemma orth (n : Plane) : ⟪τ n,n⟫ = 0 := by
  have t (i : Fin 2) : ⟪unit i, n⟫ = n i := by
    rw [real_inner_comm]
    simpa [SobolevSpaces.Basic.unit] using EuclideanSpace.inner_basisFun_real (Fin 2) n i
  rw [τ, inner_add_left, real_inner_smul_left, real_inner_smul_left, t, t]
  ring

lemma direction (s : DifferentiableAt ℝ u x) (h : height p n x = 0)
    (k : ∀ᶠ y in 𝓝 x, height p n y = 0 → u y = 0) :
    fderiv ℝ u x (τ n) = 0 := by
  let l := fun t : ℝ => x + t • τ n
  have z : l 0 = x := by simp [l]
  have d : HasDerivAt l (τ n) 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const (τ n)).const_add x)
  have a : u ∘ l =ᶠ[𝓝 0] 0 := by
    have m := d.continuousAt.tendsto
    rw [z] at m
    filter_upwards [m.eventually k] with t ht
    apply ht
    unfold l height
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, orth, mul_zero, add_zero]
    exact h
  have t := (show DifferentiableAt ℝ u (l 0) by rwa [z]).hasFDerivAt.comp_hasDerivAt 0 d
  rw [z] at t
  exact t.deriv.symm.trans (a.deriv_eq.trans (by simp))

lemma directional_second (o : IsOpen U) (s : Smooth U u) (hx : x ∈ U)
    (h : height p n x = 0) (k : ∀ y ∈ U, height p n y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) x (τ n) (τ n) = 0 := by
  rw [← Frames.second ((s _ hx).of_le (by simp))]
  refine direction (((s _ hx).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero |>.clm_apply (differentiableAt_const _)) h ?_
  filter_upwards [o.mem_nhds hx] with y hy h'
  apply direction ((s _ hy).differentiableAt (by simp)) h'
  filter_upwards [o.mem_nhds hy] with z hz using k z hz

/-- In coordinates (a,b), the gradient (X,Y) and its tangential derivative
are both normal, so their two by two determinant is zero. -/
lemma cancellation (a b X Y A B C : ℝ) (e : a ^ 2 + b ^ 2 = 1)
    (k : -b * X + a * Y = 0) (l : b ^ 2 * A - 2 * a * b * B + a ^ 2 * C = 0) :
    (X*C - Y*B)*a + (Y*A - X*B)*b = 0 := by
  linear_combination (X*a + Y*b)*l + (a*(b*A-a*B) + b*(b*B-a*C))*k -
    ((X*C - Y*B)*a + (Y*A - X*B)*b)*e

lemma normal_zero (o : IsOpen U) (s : Smooth U u) (hx : x ∈ U)
    (m : ‖n‖ = 1) (h : height p n x = 0)
    (k : ∀ y ∈ U, height p n y = 0 → u y = 0) :
    (cofactor u).normal n x = 0 := by
  have a := direction ((s _ hx).differentiableAt (by simp)) h
    (show ∀ᶠ y in 𝓝 x, height p n y = 0 → u y = 0 from
      Filter.eventually_of_mem (o.mem_nhds hx) k)
  have b := directional_second o s hx h k
  have e : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by
    have w := real_inner_self_eq_norm_sq n
    rw [m, PiLp.inner_apply, Fin.sum_univ_two] at w
    simpa [sq] using w
  simp only [τ, map_add, map_smul, smul_eq_mul] at a
  have t : ContDiffAt ℝ 2 u x := (s _ hx).of_le (by simp)
  have v := symmetry (s _ hx) 1 0
  change dy (dx u) x = dx (dy u) x at v
  change (dx u x * dy (dy u) x - dy u x * dy (dx u) x) * n 0 +
    (dy u x * dx (dx u) x - dx u x * dx (dy u) x) * n 1 = 0
  rw [v]
  apply cancellation _ _ _ _ _ _ _ e a
  have plus (A B : Plane →L[ℝ] ℝ) (v : Plane) : (A+B) v = A v + B v := rfl
  have times (d : ℝ) (A : Plane →L[ℝ] ℝ) (v : Plane) : (d • A) v = d * A v := rfl
  simp only [τ, map_add, map_smul, plus, times, smul_eq_mul,
    ← partial_two t, symmetry (s _ hx) 1 0] at b
  unfold dx dy
  linear_combination b

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Tangent
