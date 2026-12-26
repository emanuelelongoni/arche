import Arche.Lessons.LinearOde.SplitExponential

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Border

open Arche.Lessons.LinearOde.Exponential Arche.Lessons.LinearOde.SplitExponential

variable {n : ℕ} {A : M n}

def Bounded (A : M n) : Prop :=
  ∀ x : ℝ → V n, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C

def Border (A : M n) : Prop :=
  ∀ μ : ℂ, Eigenvalue A μ → μ.re = 0 →
    let B := A - μ • (1 : M n)
    LinearMap.ker (toLin' B) = LinearMap.ker (toLin' (B ^ 2))

private lemma linearSolution {μ : ℂ} {v w : V n}
    (hv : A *ᵥ v = μ • v + w) (hw : A *ᵥ w = μ • w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * μ) • (v + (s : ℂ) • w))
      (A *ᵥ Complex.exp (t * μ) • (v + (t : ℂ) • w)) t := by
  have ds := (hasDerivAt_id' t).ofReal_comp
  have d := (ds.mul_const μ).cexp.smul ((ds.smul_const w).const_add v)
  convert d using 1
  simp only [mulVec_smul, mulVec_add, hv, hw, smul_add, smul_smul, Complex.ofReal_one,
    one_mul, one_smul]
  module

private lemma necessary (h : Bounded A) : Border A := by
  intro μ _ hμ B
  ext v
  simp only [LinearMap.mem_ker, toLin'_apply, sq, ← mulVec_mulVec]
  refine ⟨fun e => by rw [e, mulVec_zero], fun e => ?_⟩
  let w := B *ᵥ v
  have hv : A *ᵥ v = μ • v + w := by
    simp only [w, B, sub_mulVec, smul_mulVec, one_mulVec]
    abel
  change B *ᵥ w = 0 at e
  have hw : A *ᵥ w = μ • w := by
    simpa [B, sub_mulVec, smul_mulVec, sub_eq_zero] using e
  obtain ⟨C, hC⟩ := h _ (linearSolution hv hw)
  change w = 0
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  let t := (|C| + ‖v‖ + 1) / ‖w‖
  have ht : 0 ≤ t := by unfold t; positivity
  have b := hC t ht
  rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hμ, mul_zero, Real.exp_zero,
    one_mul] at b
  have q := norm_sub_le (v + (t : ℂ) • w) v
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
    show t * ‖w‖ = _ from div_mul_cancel₀ (|C| + ‖v‖ + 1) pos.ne'] at q
  linarith [le_abs_self C]

#check Matrix.mulVec_sum
#check Matrix.mulVec_sum_apply
#check Matrix.toLin'_apply
#check Matrix.smul_mulVec
