import Arche.Lessons.LinearOde.Exponential
import Arche.Lessons.Mechanics.FlowDerivative
import Arche.Lessons.Next.N14Fixed.Eigenvalues
import Arche.Lessons.Next.N14Fixed.FlowBySteps
import Arche.Lessons.PlaneFlows.Defs

/-! # One growing direction is enough in every dimension

`f` is a continuously differentiable field on an open set `U` of a real normed space of finite
dimension, with the equilibrium `p`. The words are those of `ana.plane-flows.flow`, as defined in
`PlaneFlows/Defs.lean`. -/

namespace Arche.Lessons.Next.N14Fixed.Equilibrium

open Set Metric Filter Topology
open Arche.Lessons.Next.N14Fixed.FittingNorm
open Arche.Lessons.Mechanics Arche.Lessons.Mechanics.Solutions
open Arche.Lessons.Mechanics.FlowMap Arche.Lessons.Mechanics.LinearEquation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → E} {U : Set E} {p : E}

omit [FiniteDimensional ℝ E] in
/-- The solution that begins at `p` is constant. -/
lemma sol_const (hp : PlaneFlows.Equilibrium f U p) (T : ℝ) : Sol f U T fun _ => p :=
  fun s _ => ⟨hp.1, by rw [hp.2]; exact hasDerivWithinAt_const s _ p⟩

/-! ## Step 1: the map after one unit of time -/

open Classical in
/-- The map `F`: the flow after the time `1` in the ball of radius `r` about `p`, and the identity
elsewhere. -/
noncomputable def timeOne (f : E → E) (U : Set E) (p : E) (r : ℝ) (x : E) : E :=
  if x ∈ ball p r then flow f U 1 x else x

/-! ## Step 2: its derivative -/

/-- `t ↦ exp(tA)` solves `M' = AM`, `M(0) = 1`, by `ana.ode.exponential`. -/
lemma linear_exp (A : E →L[ℝ] E) :
    Linear (fun _ => A) 1 fun t => NormedSpace.exp (t • A) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨by simp [ContinuousLinearMap.one_def], fun t _ => ?_⟩
  obtain ⟨h1, h2⟩ := LinearOde.Exponential.differentiate A t
  rw [h2] at h1
  exact h1.hasDerivWithinAt

/-- Steps 1 and 2. For a ball `B` about `p` in `U` the solutions from `B` exist up to the time `1`,
and `F` has the fixed point `p` and there the derivative `exp(A)`. -/
theorem steps12 (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hp : PlaneFlows.Equilibrium f U p) :
    ∃ r > 0, ball p r ⊆ U ∧ (∀ x ∈ ball p r, Reaches f U 1 x) ∧ timeOne f U p r p = p ∧
      HasFDerivAt (timeOne f U p r) (NormedSpace.exp (fderiv ℝ f p)) p := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have rest : ∀ t ∈ Icc (0 : ℝ) 1, flow f U t p = p := flow_sol hU hf (sol_const hp 1)
  obtain ⟨W, oW, pW, reach, smooth, der⟩ := FlowDerivative.flowDerivative hU hf zero_le_one
    ((reaches_iff zero_le_one).2 ⟨_, rfl, sol_const hp 1⟩)
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 oW p pW
  have near : timeOne f U p r =ᶠ[𝓝 p] flow f U 1 := by
    filter_upwards [ball_mem_nhds p hr] with x hx using ite_eq_left hx
  refine ⟨r, hr, fun x hx => ?_, fun x hx => reach x (hB hx) 1 one,
    near.self_of_nhds.trans (rest 1 one), ?_⟩
  · obtain ⟨y, rfl, hy⟩ := reach x (hB hx) 1 one
    exact (hy 0 left_mem_uIcc).1
  · -- `M(t) = Dφ_t(p)` solves `M' = AM`, so `M(t) = exp(tA)`
    have hN : Linear (fun t => fderiv ℝ f (flow f U t p)) 1
        fun t => NormedSpace.exp (t • fderiv ℝ f p) := by
      refine ⟨(linear_exp _).1, fun t ht => ?_⟩
      simp only [rest t ht]
      exact (linear_exp _).2 t ht
    have hM := (der p pW).2 _ hN 1 one
    rw [one_smul] at hM
    rw [hM]
    exact (((smooth 1 one).differentiableOn one_ne_zero).differentiableAt
      (oW.mem_nhds pW)).hasFDerivAt.congr_of_eventuallyEq near

/-! ## Step 3: compare the two motions -/

open scoped Matrix.Norms.Operator in
/-- `exp(A)` has the eigenvalue `e^μ` if `A` has the eigenvalue `μ`: `top.fixed.flow-by-steps` (c)
for the matrix of `A` in a basis. -/
lemma eig_exp (A : E →L[ℝ] E) {μ : ℂ} (hμ : Eig (A : E →ₗ[ℝ] E) μ) :
    Eig ((NormedSpace.exp A : E →L[ℝ] E) : E →ₗ[ℝ] E) (Complex.exp μ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := Module.finBasis ℝ E
  let Φ : (E →L[ℝ] E) →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (Module.End.toContinuousLinearMap E).symm.toAlgHom
  have hΦ (T : E →L[ℝ] E) (z : ℂ) : Eig (T : E →ₗ[ℝ] E) z ↔
      z ∈ spectrum ℂ (FlowBySteps.cplx (Φ T)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Eig, ← LinearMap.charpoly_toMatrix _ b,
      show FlowBySteps.cplx (Φ T) = (LinearMap.toMatrix b b (T : E →ₗ[ℝ] E)).map
        (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
  have hc : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  have hexp : Φ (NormedSpace.exp A) = NormedSpace.exp ((1 : ℝ) • Φ A) := by
    rw [one_smul]
    let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact NormedSpace.map_exp Φ hc A
  rw [hΦ] at hμ ⊢
  rw [hexp, (FlowBySteps.flow_by_steps.{0}.2 _ (Φ A) 1 one_pos).2.2.1]
  exact ⟨μ, hμ, by simp⟩

/-- The times `0, 1, 2, …` of a solution that stays in the ball are the orbit under `F`. -/
lemma iterate (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {r : ℝ} {x : ℝ → E}
    (hx : PlaneFlows.IsSol f U x (Ici 0)) (hr : ∀ t, 0 ≤ t → x t ∈ ball p r) (k : ℕ) :
    (timeOne f U p r)^[k] (x 0) = x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : Sol f U 1 fun t => x (t + k) :=
      hx.shift (J := Icc 0 1) k fun t ht => add_nonneg ht.1 k.cast_nonneg
    have h := flow_sol hU hf hs 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_add] at h
    rw [Function.iterate_succ_apply', ih, timeOne, ite_eq_left (hr k k.cast_nonneg), h]
    push_cast
    rw [add_comm]

/-- If `p` is a stable equilibrium, it is a stable fixed point of `F`. -/
lemma stable_timeOne (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {r : ℝ} (hr : 0 < r)
    (hB : ball p r ⊆ U) (h : PlaneFlows.Stable f U p) : Shared.Stable (timeOne f U p r) p := by
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := h.2 (min ε r) (lt_min hε hr)
  refine ⟨min δ r, lt_min hδ hr, fun y hy k => ?_⟩
  obtain ⟨x, hx, rfl, hnear⟩ := hst y (hB (hy.trans_le (min_le_right _ _)))
    (by rw [← dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
  rw [iterate hU hf hx fun t ht => by
    rw [mem_ball, dist_eq_norm]; exact (hnear t ht).trans_le (min_le_right _ _), dist_eq_norm]
  exact (hnear k k.cast_nonneg).trans_le (min_le_left _ _)

/-- Certifies `top.fixed.equilibrium.proof`: let `f` be continuously differentiable on the open set
`U`, and `p ∈ U` with `f(p) = 0`. If the derivative of `f` at `p` has a complex eigenvalue with a
positive real part, then `p` is not a stable equilibrium of `x' = f(x)`. -/
theorem equilibrium (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hpU : p ∈ U) (hp : f p = 0)
    (hμ : ∃ μ : ℂ, Eig (fderiv ℝ f p : E →ₗ[ℝ] E) μ ∧ 0 < μ.re) :
    ¬ PlaneFlows.Stable f U p := by
  intro hst
  obtain ⟨μ, hμ, hre⟩ := hμ
  have : Nontrivial E := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h1 := (LinearMap.charpoly_monic (fderiv ℝ f p : E →ₗ[ℝ] E)).natDegree_eq_zero.1
      (by rw [LinearMap.charpoly_natDegree]; exact Module.finrank_zero_of_subsingleton)
    rw [Eig, h1, map_one] at hμ
    exact one_ne_zero hμ
  obtain ⟨r, hr, hB, -, hF, hD⟩ := steps12 hU hf ⟨hpU, hp⟩
  refine ((Eigenvalues.eigenvalues hF hD).2.1 ⟨Complex.exp μ, eig_exp _ hμ, ?_⟩).1
    (stable_timeOne hU hf hr hB hst)
  rw [Complex.norm_exp]
  exact Real.one_lt_exp_iff.2 hre

/-- The statement in the words of the atom, for a real matrix `A = Df(p)` on `ℝⁿ` with the Euclidean
norm; an eigenvalue is one of the complex matrix. -/
theorem equilibrium_matrix {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hpU : p ∈ U) (hp : f p = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : (fderiv ℝ f p : _ →ₗ[ℝ] _) = Matrix.toEuclideanLin A)
    (hμ : ∃ μ : ℂ, Module.End.HasEigenvalue (A.map ((↑) : ℝ → ℂ)).mulVecLin μ ∧ 0 < μ.re) :
    ¬ PlaneFlows.Stable f U p := by
  obtain ⟨μ, h, hre⟩ := hμ
  refine equilibrium hU hf hpU hp ⟨μ, ?_, hre⟩
  rw [← eig_matrix, Eig, Matrix.charpoly_mulVecLin] at h
  rw [hA, Eig, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  exact h

end Arche.Lessons.Next.N14Fixed.Equilibrium
