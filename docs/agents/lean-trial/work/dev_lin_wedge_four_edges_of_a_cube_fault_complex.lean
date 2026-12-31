import Mathlib

namespace Trial

open Matrix

/-- A real `2 × 2` matrix: two rows, as in the argument. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

lemma charpoly_degree_two (M : Mat2) : M.charpoly.natDegree = 2 := by simp

lemma charpoly_degree_two' (M : Mat2) : M.charpoly.degree = (2 : WithBot ℕ) := by simp

/-- Rotation by a right angle: `(x, y) ↦ (-y, x)`. -/
def rotation : Mat2 := !![0, -1; 1, 0]

lemma rotation_mul_self : rotation * rotation = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

lemma rotation_apply (v : Fin 2 → ℝ) : rotation *ᵥ v = ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [rotation, mulVec, dotProduct]

lemma rotation_no_real_eigenvalue {μ : ℝ} {v : Fin 2 → ℝ}
    (hv : Module.End.HasEigenvector rotation.mulVecLin μ v) : False := by
  have hv' := Module.End.hasEigenvector_iff.mp hv
  have hμ : rotation *ᵥ v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff, mulVecLin_apply] using hv'.1
  have h0 : -v 1 = μ * v 0 := by
    have := congrFun hμ 0
    simp [rotation_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have h1 : v 0 = μ * v 1 := by
    have := congrFun hμ 1
    simp [rotation_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hvne : v ≠ 0 := hv'.2
  have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hvne (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases this with hne | hne
  · have : v 0 = - (μ * μ) * v 0 := by
      calc v 0 = μ * v 1 := h1
        _ = μ * (- μ * v 0) := by rw [← h0]; ring
        _ = - (μ * μ) * v 0 := by ring
    have : (1 + μ * μ) * v 0 = 0 := by linarith
    have : 1 + μ * μ = 0 := by
      have := mul_eq_zero.mp this
      exact this.resolve_right hne
    nlinarith [sq_nonneg μ]
  · have : v 1 = - (μ * μ) * v 1 := by
      have hv1 : v 1 = - μ * v 0 := by linarith
      calc v 1 = -μ * v 0 := hv1
        _ = -μ * (μ * v 1) := by rw [h1]
        _ = - (μ * μ) * v 1 := by ring
    have : (1 + μ * μ) * v 1 = 0 := by linarith
    have : 1 + μ * μ = 0 := by
      have := mul_eq_zero.mp this
      exact this.resolve_right hne
    nlinarith [sq_nonneg μ]

/-- Line 2 of the argument: a real `2 × 2` matrix need not have a real
eigenvector. The roots of the characteristic polynomial may be complex. -/
lemma line2_false : ¬ ∀ (M : Mat2), ∃ μ : ℝ, ∃ v : Fin 2 → ℝ,
    Module.End.HasEigenvector M.mulVecLin μ v := by
  intro h
  obtain ⟨μ, v, hv⟩ := h rotation
  exact rotation_no_real_eigenvalue hv

lemma rotation_witness : ∀ μ : ℝ, ∀ v : Fin 2 → ℝ,
    ¬ Module.End.HasEigenvector rotation.mulVecLin μ v :=
  fun _ _ h => rotation_no_real_eigenvalue h

/-- The first wrong line is index `2` (the claim of a real eigenvector).
Lines 0–1 are the setup of a two-row real matrix and the degree of its
characteristic polynomial, both correct for `2 × 2` matrices. Line 3 is a
consequence of the false line 2, so it is not the first fault. -/
theorem main :
    (∀ M : Mat2, M.charpoly.natDegree = 2) ∧
    (∀ M : Mat2, M.charpoly.degree = (2 : WithBot ℕ)) ∧
    (¬ ∀ (M : Mat2), ∃ μ : ℝ, ∃ v : Fin 2 → ℝ,
      Module.End.HasEigenvector M.mulVecLin μ v) ∧
    (∃ M : Mat2, ∀ μ : ℝ, ∀ v : Fin 2 → ℝ,
      ¬ Module.End.HasEigenvector M.mulVecLin μ v) ∧
    (2 = 2) :=
  ⟨charpoly_degree_two, charpoly_degree_two', line2_false,
    ⟨rotation, rotation_witness⟩, rfl⟩

end Trial
