import Arche.Lessons.Quantum.Shared

/-! ana.quantum.eg-qubit. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Qubit

/-- `(1 + x X + y Y + z Z) / 2`. -/
def ball (x y z : ℝ) : Op (Fin 2) :=
  (1 / 2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z)

theorem ball_eq (x y z : ℝ) : ball x y z =
    !![(1 + (z : ℂ)) / 2, ((x : ℂ) - y * Complex.I) / 2;
      ((x : ℂ) + y * Complex.I) / 2, (1 - (z : ℂ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ball, X, Y, Z] <;> ring

theorem ball_herm (x y z : ℝ) : (ball x y z).IsHermitian ∧ (ball x y z).trace = 1 := by
  rw [ball_eq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
    ring
  · rw [trace_fin_two_of]
    ring

/-- The self-adjoint matrices of trace 1 are the `ball x y z`. -/
theorem hermitian_iff (ρ : Op (Fin 2)) :
    (ρ.IsHermitian ∧ ρ.trace = 1) ↔ ∃ x y z : ℝ, ρ = ball x y z := by
  constructor
  · rintro ⟨h, t⟩
    rw [trace_fin_two] at t
    have h00 := h.apply 0 0
    have h10 := h.apply 1 0
    have t1 := congrArg Complex.re t
    refine ⟨2 * (ρ 1 0).re, 2 * (ρ 1 0).im, 2 * (ρ 0 0).re - 1, ?_⟩
    rw [ball_eq]
    have i00 := Complex.conj_eq_iff_im.mp h00
    have h01 : ρ 0 1 = star (ρ 1 0) := (h.apply 0 1).symm
    have e00 : ρ 0 0 = ((ρ 0 0).re : ℂ) := Complex.ext rfl (by simpa using i00)
    have e11 : ρ 1 1 = 1 - ((ρ 0 0).re : ℂ) := by rw [← e00]; linear_combination t
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
      rw [e00]; push_cast; simp
    · simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      rw [h01]
      exact Complex.ext (by simp) (by simp; ring)
    · simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one]
      exact Complex.ext (by simp) (by simp)
    · simp only [Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one]
      rw [e11]; push_cast; ring
  · rintro ⟨x, y, z, rfl⟩
    exact ball_herm x y z

/-- The determinant. -/
theorem ball_det (x y z : ℝ) :
    (ball x y z).det = (((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) : ℂ) := by
  rw [ball_eq, det_fin_two_of]
  push_cast
  linear_combination (y ^ 2 / 4 : ℂ) * Complex.I_sq

/-- The eigenvalues of a self-adjoint matrix of trace 1 have the sum 1 and the product `det`. -/
theorem eig (x y z : ℝ) (h : (ball x y z).IsHermitian) :
    h.eigenvalues 0 + h.eigenvalues 1 = 1 ∧
    h.eigenvalues 0 * h.eigenvalues 1 = (1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 := by
  constructor
  · have := h.trace_eq_sum_eigenvalues
    rw [(ball_herm x y z).2, Fin.sum_univ_two] at this
    exact Complex.ofReal_injective (by push_cast; exact this.symm)
  · have := h.det_eq_prod_eigenvalues
    rw [ball_det, Fin.prod_univ_two] at this
    exact Complex.ofReal_injective (by push_cast at this ⊢; exact this.symm)

/-- A state exactly in the ball. -/
theorem state_iff (x y z : ℝ) : IsState (ball x y z) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  obtain ⟨h, t⟩ := ball_herm x y z
  obtain ⟨s, p⟩ := eig x y z h
  constructor
  · intro hs
    nlinarith [mul_nonneg (hs.pos.eigenvalues_nonneg 0) (hs.pos.eigenvalues_nonneg 1)]
  · intro le
    refine ⟨h.posSemidef_iff_eigenvalues_nonneg.mpr ?_, t⟩
    have pr : 0 ≤ h.eigenvalues 0 * h.eigenvalues 1 := by rw [p]; linarith
    intro i
    change 0 ≤ h.eigenvalues i
    fin_cases i
    · change 0 ≤ h.eigenvalues 0
      by_contra! n
      nlinarith
    · change 0 ≤ h.eigenvalues 1
      by_contra! n
      nlinarith

/-- Pure exactly on the sphere. -/
theorem pure_iff (x y z : ℝ) :
    (∃ v, IsUnitVec v ∧ ball x y z = ketbra v) ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  constructor
  · rintro ⟨v, -, e⟩
    have d := ball_det x y z
    rw [e, det_fin_two] at d
    simp only [ketbra_apply] at d
    have : ((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) = 0 := by
      apply Complex.ofReal_injective
      rw [← d, Complex.ofReal_zero]
      ring
    linarith
  · intro one
    obtain ⟨h, -⟩ := ball_herm x y z
    obtain ⟨s, p⟩ := eig x y z h
    obtain ⟨u, hu, e⟩ := spectral_sum h
    rw [Fin.sum_univ_two] at e
    have z0 : h.eigenvalues 0 * h.eigenvalues 1 = 0 := by rw [p]; linarith
    rcases mul_eq_zero.mp z0 with q | q
    · refine ⟨u 1, (hu 1 1).trans (by simp), ?_⟩
      rw [q, zero_add] at s
      rw [q, s] at e
      simpa using e
    · refine ⟨u 0, (hu 0 0).trans (by simp), ?_⟩
      rw [q, add_zero] at s
      rw [q, s] at e
      simpa using e

/-- The results `i`, `j` of the two measurements of the Bell state in the basis `e₀, e₁`. -/
theorem bell_results (i j : Fin 2) :
    mean (ketbra bell) (ketbra (Pi.single i 1) ⊗ₖ ketbra (Pi.single j 1)) =
      if i = j then 1 / 2 else 0 := by
  have hs : star rt⁻¹ * rt⁻¹ = 1 / 2 := by
    rw [star_inv₀, rt_star, ← mul_inv, rt_mul]
    norm_num
  rw [mean_ketbra]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, bell_apply, kroneckerMap_apply,
    ketbra_apply, Pi.star_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp at hs ⊢ <;> exact hs

/-- ana.quantum.eg-qubit. -/
theorem qubits :
    (∀ ρ : Op (Fin 2), (ρ.IsHermitian ∧ ρ.trace = 1) ↔
      ∃ x y z : ℝ, ρ = (1 / 2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z)) ∧
    (∀ x y z : ℝ,
      ((1 / 2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z)).det =
        ((1 / 4 * (1 - x ^ 2 - y ^ 2 - z ^ 2) : ℝ) : ℂ) ∧
      (IsState ((1 / 2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z)) ↔
        x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) ∧
      ((∃ v, IsUnitVec v ∧
          (1 / 2 : ℂ) • (1 + (x : ℂ) • X + (y : ℂ) • Y + (z : ℂ) • Z) = ketbra v) ↔
        x ^ 2 + y ^ 2 + z ^ 2 = 1)) ∧
    IsUnitVec bell ∧
    (∀ i j : Fin 2, mean (ketbra bell) (ketbra (Pi.single i 1) ⊗ₖ ketbra (Pi.single j 1)) =
      if i = j then 1 / 2 else 0) ∧
    ¬ ∃ v w : Fin 2 → ℂ, bell = tmul v w := by
  refine ⟨hermitian_iff, fun x y z => ⟨?_, state_iff x y z, pure_iff x y z⟩, bell_unit,
    bell_results, not_product zero_ne_one (inv_ne_zero rt_ne)⟩
  exact (ball_det x y z).trans (by rw [show (1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 =
    1 / 4 * (1 - x ^ 2 - y ^ 2 - z ^ 2) by ring])

end Arche.Lessons.Quantum.Qubit
