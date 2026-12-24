import Mathlib

namespace Arche.Lessons.Surfaces.GaussBonnet
open Real Set
open scoped RealInnerProductSpace
noncomputable section

section Frame
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def tangent (e f : ℝ → V) (θ : ℝ → ℝ) (t : ℝ) :=
  cos (θ t) • e t + sin (θ t) • f t

/-- geo.surfaces.gauss-bonnet.proof, step 1 in an orthonormal frame. -/
theorem turning (e f : ℝ → V) (θ : ℝ → ℝ) (t : ℝ)
    (he : DifferentiableAt ℝ e t) (hf : DifferentiableAt ℝ f t)
    (ht : DifferentiableAt ℝ θ t)
    (ee : ∀ s, ⟪e s, e s⟫ = 1) (ff : ∀ s, ⟪f s, f s⟫ = 1)
    (ef : ∀ s, ⟪e s, f s⟫ = 0) :
    ⟪deriv (tangent e f θ) t, -sin (θ t) • e t + cos (θ t) • f t⟫ =
      deriv θ t + ⟪deriv e t, f t⟫ := by
  have dt := ((ht.hasDerivAt.cos.smul he.hasDerivAt).add
    (ht.hasDerivAt.sin.smul hf.hasDerivAt)).deriv
  have de := (he.hasDerivAt.inner ℝ he.hasDerivAt).deriv
  have df := (hf.hasDerivAt.inner ℝ hf.hasDerivAt).deriv
  have def' := (he.hasDerivAt.inner ℝ hf.hasDerivAt).deriv
  simp only [ee, ff, ef, deriv_const', real_inner_comm (deriv e t) (e t),
    real_inner_comm (deriv f t) (f t), real_inner_comm (deriv f t) (e t)] at de df def'
  change deriv (tangent e f θ) t = _ at dt
  rw [dt]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ee, ff, ef, real_inner_comm (e t) (f t)]
  have tr := sin_sq_add_cos_sq (θ t)
  linear_combination
    (deriv θ t + ⟪deriv e t, f t⟫) * tr +
    sin (θ t) * cos (θ t) / 2 * de - sin (θ t) * cos (θ t) / 2 * df +
    sin (θ t)^2 * def'
end Frame

-- Components in the positive orthonormal basis e₁,e₂,N.
abbrev Triple := ℝ × ℝ × ℝ
def dot (a b : Triple) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

-- The two columns of the patch differential in the tangent frame.
def applyShape (a b c d x y : ℝ) : ℝ × ℝ := (a*x+b*y,c*x+d*y)

/-- geo.surfaces.gauss-bonnet.proof, step 2 after frame differentiation.
The two connection coefficients are r and s. -/
theorem curvatureTerm (a b c d x y z w r s : ℝ) (mixed : Triple) :
    let U := applyShape a b c d x y
    let V := applyShape a b c d z w
    let e₁u : Triple := (0,r,U.1)
    let e₁v : Triple := (0,s,V.1)
    let e₂u : Triple := (-r,0,U.2)
    let e₂v : Triple := (-s,0,V.2)
    (mixed.2.1 + dot e₁v e₂u) - (mixed.2.1 + dot e₁u e₂v) =
      -(a*d-b*c)*(x*w-y*z) := by
  intro U V e₁u e₁v e₂u e₂v
  have normalParts : dot e₁v e₂u - dot e₁u e₂v = V.1*U.2-U.1*V.2 := by
    simp [dot, e₁v, e₁u, e₂u, e₂v]
  rw [add_sub_add_left_eq_sub, normalParts]
  simp only [U, V, applyShape]
  ring

-- A continuous variation through whole turns is constant.
lemma wholeTurns (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, cos (g s) = 1) : g 1 = g 0 := by
  have mult := (cos_eq_one_iff _).mp (h 0 (by simp))
  obtain ⟨k,hk⟩ := mult
  obtain ⟨j,hj⟩ := (cos_eq_one_iff _).mp (h 1 (by simp))
  have noHalf : ∀ x ∈ Icc (0:ℝ) 1, g x ≠ g 0 + π ∧ g x ≠ g 0 - π := by
    intro x hx
    constructor <;> intro heq <;>
      have bad := h x hx <;>
      simp [heq, cos_add, cos_sub, h 0 (by simp)] at bad <;> norm_num at bad
  rcases lt_trichotomy j k with lt | eq | gt
  · have step : (j:ℝ) + 1 ≤ k := by exact_mod_cast lt
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one hg
      (show g 0 - π ∈ Icc (g 1) (g 0) from
        ⟨by nlinarith [pi_pos], by linarith [pi_pos]⟩)
    exact ((noHalf x hx).2 he).elim
  · rw [← hj, ← hk, eq]
  · have step : (k:ℝ) + 1 ≤ j := by exact_mod_cast gt
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hg
      (show g 0 + π ∈ Icc (g 0) (g 1) from
        ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
    exact ((noHalf x hx).1 he).elim

end
end Arche.Lessons.Surfaces.GaussBonnet
