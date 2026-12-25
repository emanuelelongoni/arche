import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim6

open scoped ContDiff

/-!
Certificate for the claim `m6` of `dev.lin.invariant.lines.ten-times`, stated in the problem
"Functions that the derivative keeps". The independence is proved as on the page: the functions are
eigenvectors of the derivative, or of the second derivative, on the space of smooth functions.
-/

/-- The space of all functions from `ℝ` to `ℝ` that can be differentiated as often as one likes. -/
def Smooth : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' {f g} hf hg := by
    have hf' : ContDiff ℝ ∞ f := hf
    have hg' : ContDiff ℝ ∞ g := hg
    have h : ContDiff ℝ ∞ (fun x => f x + g x) := hf'.add hg'
    exact h
  zero_mem' := by
    have h : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
    exact h
  smul_mem' c f hf := by
    have hf' : ContDiff ℝ ∞ f := hf
    have h : ContDiff ℝ ∞ (fun x => c * f x) := contDiff_const.mul hf'
    exact h

/-- Membership in `Smooth`. -/
theorem mem_smooth {f : ℝ → ℝ} : f ∈ Smooth ↔ ContDiff ℝ ∞ f := Iff.rfl

/-- The derivative as an operator on `Smooth`. -/
noncomputable def D : Module.End ℝ Smooth where
  toFun f := ⟨deriv f.1, mem_smooth.2 (contDiff_infty_iff_deriv.1 (mem_smooth.1 f.2)).2⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    deriv_add ((contDiff_infty_iff_deriv.1 (mem_smooth.1 f.2)).1 x) ((contDiff_infty_iff_deriv.1 (mem_smooth.1 g.2)).1 x)
  map_smul' c f := Subtype.ext <| funext fun x =>
    deriv_const_smul c ((contDiff_infty_iff_deriv.1 (mem_smooth.1 f.2)).1 x)

/-- A differentiable function with `f' = c f` is `f(0) e^(cx)`. -/
theorem eq_exp {f : ℝ → ℝ} {c : ℝ} (hf : ∀ x, HasDerivAt f (c * f x) x) (x : ℝ) :
    f x = f 0 * Real.exp (c * x) := by
  have hg : ∀ y, HasDerivAt (fun y => f y * Real.exp (-(c * y))) 0 y := by
    intro y
    have he : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * y)) * -(c * 1)) y :=
      (((hasDerivAt_id y).const_mul c).neg).exp
    convert (hf y).mul he using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
    (fun y => (hg y).deriv) x 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add]
  simp

/-- The functions `e^x, ..., e^(mx)` are linearly independent. -/
theorem exp_independent (m : ℕ) :
    LinearIndependent ℝ (fun (k : Fin m) (x : ℝ) => Real.exp (((k : ℕ) + 1 : ℝ) * x)) := by
  let e : Fin m → Smooth := fun k =>
    ⟨fun x => Real.exp (((k : ℕ) + 1 : ℝ) * x), mem_smooth.2 (contDiff_const.mul contDiff_id).exp⟩
  have he : LinearIndependent ℝ e := by
    refine Module.End.eigenvectors_linearIndependent' D (fun k : Fin m => ((k : ℕ) + 1 : ℝ)) ?_ e ?_
    · intro i j h
      exact Fin.ext (by simpa using h)
    · intro k
      refine Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
      · refine Subtype.ext (funext fun x => ?_)
        have hd : HasDerivAt (fun x => Real.exp (((k : ℕ) + 1 : ℝ) * x))
            (Real.exp (((k : ℕ) + 1 : ℝ) * x) * (((k : ℕ) + 1 : ℝ) * 1)) x :=
          ((hasDerivAt_id x).const_mul _).exp
        change deriv (fun x => Real.exp (((k : ℕ) + 1 : ℝ) * x)) x =
          ((k : ℕ) + 1 : ℝ) * Real.exp (((k : ℕ) + 1 : ℝ) * x)
        rw [hd.deriv]
        ring
      · exact (Real.exp_pos _).ne' (congrFun (congrArg Subtype.val h) 0)
  exact he.map' Smooth.subtype (Submodule.ker_subtype _)

/-- The functions `sin x, ..., sin(mx)` are linearly independent. -/
theorem sin_independent (m : ℕ) :
    LinearIndependent ℝ (fun (k : Fin m) (x : ℝ) => Real.sin (((k : ℕ) + 1 : ℝ) * x)) := by
  let e : Fin m → Smooth := fun k =>
    ⟨fun x => Real.sin (((k : ℕ) + 1 : ℝ) * x), mem_smooth.2 (contDiff_const.mul contDiff_id).sin⟩
  have he : LinearIndependent ℝ e := by
    refine Module.End.eigenvectors_linearIndependent' (D * D)
      (fun k : Fin m => -((k : ℕ) + 1 : ℝ) ^ 2) ?_ e ?_
    · intro i j h
      have h' : ((i : ℕ) + 1 : ℝ) ^ 2 = ((j : ℕ) + 1 : ℝ) ^ 2 := neg_injective h
      have h2 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h'
      exact Fin.ext (by simpa using h2)
    · intro k
      refine Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
      · have h1 : deriv (fun x => Real.sin (((k : ℕ) + 1 : ℝ) * x)) =
            fun x => Real.cos (((k : ℕ) + 1 : ℝ) * x) * (((k : ℕ) + 1 : ℝ) * 1) :=
          funext fun x => (((hasDerivAt_id x).const_mul _).sin).deriv
        refine Subtype.ext (funext fun x => ?_)
        change deriv (deriv (fun x => Real.sin (((k : ℕ) + 1 : ℝ) * x))) x =
          -((k : ℕ) + 1 : ℝ) ^ 2 * Real.sin (((k : ℕ) + 1 : ℝ) * x)
        have h2 : HasDerivAt
            (fun x => Real.cos (((k : ℕ) + 1 : ℝ) * x) * (((k : ℕ) + 1 : ℝ) * 1))
            (-Real.sin (((k : ℕ) + 1 : ℝ) * x) * (((k : ℕ) + 1 : ℝ) * 1) *
              (((k : ℕ) + 1 : ℝ) * 1)) x :=
          (((hasDerivAt_id x).const_mul _).cos).mul_const _
        rw [h1, h2.deriv]
        ring
      · have hk : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        have h0 : Real.sin (((k : ℕ) + 1 : ℝ) * (Real.pi / 2 / ((k : ℕ) + 1 : ℝ))) = 0 :=
          congrFun (congrArg Subtype.val h) _
        rw [mul_div_cancel₀ _ hk, Real.sin_pi_div_two] at h0
        exact one_ne_zero h0
  exact he.map' Smooth.subtype (Submodule.ker_subtype _)

/-- If `f` is a differentiable real function with `f' = c f`, then `f(x) = f(0) e^(cx)` for all `x`.
For each `m` the functions `e^x, ..., e^(mx)` are linearly independent over the real numbers, and so
are `sin x, ..., sin(mx)`. (The index `k` runs from `0` to `m - 1` and stands for `k + 1`.) -/
theorem certificate :
    (∀ (f : ℝ → ℝ) (c : ℝ), Differentiable ℝ f → (∀ x, deriv f x = c * f x) →
      ∀ x, f x = f 0 * Real.exp (c * x)) ∧
    (∀ m : ℕ, LinearIndependent ℝ
      (fun (k : Fin m) (x : ℝ) => Real.exp (((k : ℕ) + 1 : ℝ) * x))) ∧
    ∀ m : ℕ, LinearIndependent ℝ
      (fun (k : Fin m) (x : ℝ) => Real.sin (((k : ℕ) + 1 : ℝ) * x)) :=
  ⟨fun _ _ hf h => eq_exp fun x => h x ▸ (hf x).hasDerivAt, exp_independent, sin_independent⟩

end Arche.Developments.TenTimes.Claim6
