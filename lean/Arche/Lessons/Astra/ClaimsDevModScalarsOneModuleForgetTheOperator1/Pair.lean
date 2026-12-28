import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Pair

open Matrix
open scoped Classical
noncomputable section

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K : Type*} [Field K]

def scalarOnly (X : M K) := ∃ a : K, X = a • (1 : M K)

def twice (R : Subalgebra K (M K)) (C : M K) :=
  ∀ Y : M K, (∀ X ∈ R, X * Y = Y * X) → Y * C = C * Y

def triangular (R : Subalgebra K (M K)) :=
  ∃ P Q : M K, P * Q = 1 ∧ Q * P = 1 ∧ ∀ X, X ∈ R ↔ (Q * X * P) 1 0 = 0

private lemma scalar_comm {X : M K} (h : scalarOnly X) (Y : M K) : X * Y = Y * X := by
  obtain ⟨a,rfl⟩ := h
  simp [smul_mul_assoc, mul_smul_comm]

private lemma scalar_mem (R : Subalgebra K (M K)) (a : K) : a • (1 : M K) ∈ R :=
  R.smul_mem (one_mem R) a

private lemma entries {X : M K} (h : ¬ scalarOnly X) :
    X 0 1 ≠ 0 ∨ X 1 0 ≠ 0 ∨ X 0 0 - X 1 1 ≠ 0 := by
  by_contra! h'
  apply h
  refine ⟨X 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h'.1, h'.2.1, sub_eq_zero.mp h'.2.2]

/-- The centralizer of any nonscalar two-by-two matrix consists of its affine polynomials. -/
private lemma affine {X Y : M K} (hx : ¬ scalarOnly X) (h : X * Y = Y * X) :
    ∃ a b : K, Y = a • (1 : M K) + b • X := by
  have eq (i j : Fin 2) := congrFun (congrFun h i) j
  have h₀ := eq 0 0
  have h₁ := eq 0 1
  have h₂ := eq 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  suffices ∃ b : K, Y 0 1 = b * X 0 1 ∧ Y 1 0 = b * X 1 0 ∧
      Y 0 0 - Y 1 1 = b * (X 0 0 - X 1 1) by
    obtain ⟨b, hb, hc, hd⟩ := this
    refine ⟨Y 1 1 - b * X 1 1, b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc] <;> linear_combination hd
  rcases entries hx with u | u | u
  · refine ⟨Y 0 1 / X 0 1, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h₀
    · field_simp
      linear_combination -h₁
  · refine ⟨Y 1 0 / X 1 0, ?_, ?_, ?_⟩
    · field_simp
      linear_combination -h₀
    · field_simp
    · field_simp
      linear_combination h₂
  · refine ⟨(Y 0 0 - Y 1 1) / (X 0 0 - X 1 1), ?_, ?_, ?_⟩
    · field_simp
      linear_combination h₁
    · field_simp
      linear_combination -h₂
    · field_simp

private lemma affine_inj {X : M K} (hx : ¬ scalarOnly X) :
    Function.Injective (fun p : K × K => p.1 • (1 : M K) + p.2 • X) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change a • (1 : M K) + b • X = c • (1 : M K) + d • X at he
  have h : b = d := by
    by_contra hne
    have hu : (b-d) • X = (c-a) • (1 : M K) := by
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) he
    apply hx
    refine ⟨(b-d)⁻¹ * (c-a), ?_⟩
    rw [mul_smul, ← hu, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  subst d
  have ha := congrFun (congrFun (add_right_cancel he) 0) 0
  simpa using ha
