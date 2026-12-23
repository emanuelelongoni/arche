import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic
import Arche.Lessons.MeasureTheory.HahnBanach

/-! Extension of linear functions with the same bound, over the real and the complex numbers. -/

namespace Arche.Lessons.Duality.Extension

open Complex

universe u

/-- Step 1. Real spaces: extend below the sublinear function `C ‖x‖`, then use `-x`. -/
theorem real {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Submodule ℝ X)
    {C : ℝ} (hC : 0 ≤ C) (f : U →ₗ[ℝ] ℝ) (hf : ∀ x : U, |f x| ≤ C * ‖(x : X)‖) :
    ∃ F : X →ₗ[ℝ] ℝ, (∀ x : U, F x = f x) ∧ ∀ x, |F x| ≤ C * ‖x‖ := by
  obtain ⟨F, hF, hle⟩ := MeasureTheory.HahnBanach.extend (fun x : X => C * ‖x‖)
    (fun x y => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le x y) hC)
    (fun t ht x => by rw [norm_smul, Real.norm_of_nonneg ht]; ring)
    U f (fun x => (le_abs_self _).trans (hf x))
  refine ⟨F, hF, fun x => abs_le.2 ⟨?_, hle x⟩⟩
  have := hle (-x)
  rw [map_neg, norm_neg] at this
  linarith

/-- Step 2, the formula: a complex linear function is determined by its real part. -/
theorem formula {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] ℂ) (x : V) :
    f x = ((f x).re : ℂ) - I * ((f (I • x)).re : ℂ) := by
  have h : (f (I • x)).re = -(f x).im := by
    rw [map_smul, smul_eq_mul, I_mul_re]
  rw [h]
  apply Complex.ext <;> simp

/-- Step 2, the construction: `x ↦ G x - i G (i x)` is complex linear. -/
noncomputable def complexify {V : Type*} [AddCommGroup V] [Module ℂ V] (G : V →ₗ[ℝ] ℝ) :
    V →ₗ[ℂ] ℂ where
  toFun x := (G x : ℂ) - I * (G (I • x) : ℂ)
  map_add' x y := by
    simp only [smul_add, map_add, ofReal_add]
    ring
  map_smul' c x := by
    -- it is real linear, and it commutes with `i`
    have hreal (t : ℝ) (y : V) : G ((t : ℂ) • y) = t * G y := by
      rw [Complex.coe_smul, map_smul, smul_eq_mul]
    have e1 : c • x = (c.re : ℂ) • x + (c.im : ℂ) • (I • x) := by
      rw [smul_smul, ← add_smul, re_add_im]
    have e2 : I • (c • x) = (c.re : ℂ) • (I • x) + (c.im : ℂ) • (-x) := by
      rw [e1, smul_add, smul_comm I (c.re : ℂ) x, smul_comm I (c.im : ℂ) (I • x), smul_smul I I,
        I_mul_I, neg_one_smul]
    rw [e2, e1]
    simp only [map_add, hreal, map_neg, RingHom.id_apply, smul_eq_mul, ofReal_add, ofReal_mul,
      ofReal_neg]
    conv_rhs => rw [← re_add_im c]
    ring_nf
    rw [I_sq]
    ring

theorem complexify_re {V : Type*} [AddCommGroup V] [Module ℂ V] (G : V →ₗ[ℝ] ℝ) (x : V) :
    (complexify G x).re = G x := by
  simp [complexify]

/-- Step 2. Complex spaces: extend the real part, and turn `F x` to the positive axis. -/
theorem complex {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] (U : Submodule ℂ X)
    {C : ℝ} (hC : 0 ≤ C) (f : U →ₗ[ℂ] ℂ) (hf : ∀ x : U, ‖f x‖ ≤ C * ‖(x : X)‖) :
    ∃ F : X →ₗ[ℂ] ℂ, (∀ x : U, F x = f x) ∧ ∀ x, ‖F x‖ ≤ C * ‖x‖ := by
  let _ : NormedSpace ℝ X := NormedSpace.complexToReal
  -- the real part `g`, on `U` as a real space, and its extension `G`
  let g : U.restrictScalars ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun x => (f ⟨x, x.2⟩).re
      map_add' := fun x y => by
        rw [← add_re, ← map_add]
        rfl
      map_smul' := fun t x => by
        have : f ⟨(t • x : U.restrictScalars ℝ), (t • x).2⟩ = (t : ℂ) • f ⟨x, x.2⟩ := by
          rw [← map_smul]
          rfl
        rw [this, smul_eq_mul, re_ofReal_mul]
        rfl }
  obtain ⟨G, hG, hle⟩ := real (U.restrictScalars ℝ) hC g
    fun x => (abs_re_le_norm _).trans (hf ⟨x, x.2⟩)
  refine ⟨complexify G, fun x => ?_, fun x => ?_⟩
  · have h1 : G x = (f x).re := hG ⟨x, x.2⟩
    have h2 : G (I • (x : X)) = (f (I • x)).re := hG ⟨I • (x : X), U.smul_mem I x.2⟩
    rw [formula f x, ← h1, ← h2]
    rfl
  · -- choose `λ` of absolute value `1` with `λ F x = |F x|`
    obtain ⟨l, hl, hlx⟩ : ∃ l : ℂ, ‖l‖ = 1 ∧ l * complexify G x = ‖complexify G x‖ := by
      by_cases h0 : complexify G x = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · have hn : ((‖complexify G x‖ : ℝ) : ℂ) ≠ 0 := by simpa using h0
        refine ⟨‖complexify G x‖ / complexify G x, ?_, div_mul_cancel₀ _ h0⟩
        rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    have h1 : ‖complexify G x‖ = G (l • x) := by
      rw [← complexify_re G (l • x), map_smul, smul_eq_mul, hlx, ofReal_re]
    calc ‖complexify G x‖ = G (l • x) := h1
      _ ≤ C * ‖l • x‖ := (le_abs_self _).trans (hle _)
      _ = C * ‖x‖ := by rw [norm_smul, hl, one_mul]

/-- `ana.duality.extension.proof`. A linear function on a subspace of a real or a complex normed
space with `|f x| ≤ C ‖x‖`, where `C ≥ 0`, extends to the whole space with the same bound. -/
theorem extension :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Submodule ℝ X) (C : ℝ),
      0 ≤ C → ∀ f : U →ₗ[ℝ] ℝ, (∀ x : U, |f x| ≤ C * ‖(x : X)‖) →
        ∃ F : X →ₗ[ℝ] ℝ, (∀ x : U, F x = f x) ∧ ∀ x, |F x| ≤ C * ‖x‖) ∧
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] (U : Submodule ℂ X) (C : ℝ),
      0 ≤ C → ∀ f : U →ₗ[ℂ] ℂ, (∀ x : U, ‖f x‖ ≤ C * ‖(x : X)‖) →
        ∃ F : X →ₗ[ℂ] ℂ, (∀ x : U, F x = f x) ∧ ∀ x, ‖F x‖ ≤ C * ‖x‖) :=
  ⟨fun _ _ _ U _ hC f hf => real U hC f hf, fun _ _ _ U _ hC f hf => complex U hC f hf⟩

/-- The extension of a real function as a continuous linear function of norm at most `C`. -/
theorem real_continuous {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Submodule ℝ X)
    {C : ℝ} (hC : 0 ≤ C) (f : U →ₗ[ℝ] ℝ) (hf : ∀ x : U, |f x| ≤ C * ‖(x : X)‖) :
    ∃ F : X →L[ℝ] ℝ, (∀ x : U, F x = f x) ∧ ‖F‖ ≤ C := by
  obtain ⟨F, hF, hle⟩ := real U hC f hf
  exact ⟨F.mkContinuous C hle, hF, F.mkContinuous_norm_le hC hle⟩

/-- For `x ≠ 0` some continuous linear function of norm `1` has the value `‖x‖` at `x`: extend
`t x ↦ t ‖x‖` from the line through `x`. -/
theorem norming {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (hx : x ≠ 0) :
    ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1 ∧ f x = ‖x‖ := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ X x hx
  have he (y : Submodule.span ℝ {x}) : (y : X) = e.symm y • x := by
    conv_lhs => rw [← e.apply_symm_apply y]
    rfl
  obtain ⟨F, hF, hn⟩ := real_continuous (Submodule.span ℝ {x}) zero_le_one
    (‖x‖ • (e.symm : _ →ₗ[ℝ] ℝ)) (fun y => by
      rw [he y, norm_smul, one_mul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_norm,
        mul_comm, Real.norm_eq_abs]
      rfl)
  have hFx : F x = ‖x‖ := by
    have h := hF (e 1)
    have h1 : ((e 1 : Submodule.span ℝ {x}) : X) = x := one_smul ℝ x
    rw [h1] at h
    rw [h, LinearMap.smul_apply]
    change ‖x‖ * e.symm (e 1) = _
    rw [e.symm_apply_apply, mul_one]
  refine ⟨F, le_antisymm hn ?_, hFx⟩
  have := F.le_opNorm x
  rw [hFx, norm_norm] at this
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hx)

end Arche.Lessons.Duality.Extension
