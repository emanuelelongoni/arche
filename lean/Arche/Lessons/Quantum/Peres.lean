import Arche.Lessons.Quantum.Shared2

/-! ana.quantum.peres.proof. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Quantum.Peres

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `ρ` is a finite sum `∑ p_k ρ_k ⊗ τ_k` with states `ρ_k`, `τ_k` and `p_k ≥ 0`. -/
def Separable (ρ : Op (ι × κ)) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (σ : Fin r → Op ι) (τ : Fin r → Op κ),
    (∀ k, 0 ≤ p k ∧ IsState (σ k) ∧ IsState (τ k)) ∧ ρ = ∑ k, (p k : ℂ) • (σ k ⊗ₖ τ k)

/-- A state that is not separable. -/
def Entangled (ρ : Op (ι × κ)) : Prop := IsState ρ ∧ ¬ Separable ρ

/-- `ρ ↦ ρ^Γ`, the transposition of the second factor. -/
def pt : Op (ι × κ) →ₗ[ℂ] Op (ι × κ) where
  toFun ρ := of fun p q => ρ (p.1, q.2) (q.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [Fintype κ] in
theorem pt_kronecker (S : Op ι) (T : Op κ) : pt (S ⊗ₖ T) = S ⊗ₖ Tᵀ := rfl

omit [Fintype ι] [Fintype κ] in
/-- This determines the map. -/
theorem pt_unique [Finite ι] [Finite κ] (Ψ : Op (ι × κ) →ₗ[ℂ] Op (ι × κ))
    (h : ∀ S T, Ψ (S ⊗ₖ T) = S ⊗ₖ Tᵀ) : Ψ = pt := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  ext1 T
  rw [matrix_eq_sum_single T]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have : single p q (T p q) = single p.1 q.1 (T p q) ⊗ₖ single p.2 q.2 (1 : ℂ) := by
    rw [single_kronecker_single, mul_one]
  rw [this, h, pt_kronecker]

open scoped MatrixOrder in
/-- A positive matrix has the form `S*S`. -/
theorem root {A : Op ι} (hA : A.PosSemidef) : ∃ S : Op ι, A = Sᴴ * S := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg

/-- Step 1: `S*S ⊗ T*T = (S ⊗ T)*(S ⊗ T)`, so products of positive matrices are positive. -/
theorem kronecker_pos {S : Op ι} {T : Op κ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (S ⊗ₖ T).PosSemidef := by
  classical
  obtain ⟨A, rfl⟩ := root hS
  obtain ⟨B, rfl⟩ := root hT
  rw [mul_kronecker_mul, ← conjTranspose_kronecker]
  exact posSemidef_conjTranspose_mul_self _

/-- Step 1, part (a). -/
theorem partA {ρ : Op (ι × κ)} (h : Separable ρ) : (pt ρ).PosSemidef := by
  obtain ⟨r, p, σ, τ, hk, rfl⟩ := h
  have e : pt (∑ k, (p k : ℂ) • (σ k ⊗ₖ τ k)) = ∑ k, (p k : ℂ) • (σ k ⊗ₖ (τ k)ᵀ) := by
    simp only [map_sum, map_smul, pt_kronecker]
  rw [e]
  refine posSemidef_sum _ fun k _ => ?_
  obtain ⟨hp, hσ, hτ⟩ := hk k
  exact (kronecker_pos hσ.pos hτ.pos.transpose).smul (by exact_mod_cast hp)

/-- `ρ_p = p Φ Φ* + (1 - p) / 4`. -/
def mix (p : ℝ) : Op (Fin 2 × Fin 2) := (p : ℂ) • ketbra bell + (((1 - p) / 4 : ℝ) : ℂ) • 1

theorem mix_state {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsState (mix p) := by
  constructor
  · refine ((ketbra_state bell_unit).pos.smul (by exact_mod_cast h0)).add (PosSemidef.one.smul ?_)
    have : 0 ≤ (1 - p) / 4 := by linarith
    exact_mod_cast this
  · rw [mix, trace_add, trace_smul, trace_smul, (ketbra_state bell_unit).tr, trace_one]
    simp

/-- `Φ Φ* = ½ ∑ e_ij ⊗ e_ij`. -/
theorem ketbra_bell : ketbra bell =
    (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2, single i j (1 : ℂ) ⊗ₖ single i j (1 : ℂ) := by
  have h : rt⁻¹ * star rt⁻¹ = 1 / 2 := by
    rw [star_inv₀, rt_star, ← mul_inv, rt_mul]
    norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [ketbra_apply, bell_apply, Matrix.smul_apply, smul_eq_mul, ← h, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Step 2: `(Φ Φ*)^Γ = ½ J`. -/
theorem pt_bell : pt (ketbra bell) = (1 / 2 : ℂ) • exchange (Fin 2) := by
  rw [ketbra_bell, map_smul]
  simp only [map_sum, pt_kronecker, transpose_single]
  rw [exchange, Finset.sum_comm]

/-- Step 2: `ρ_p^Γ` has the eigenvalue `(1 - 3p) / 4`. -/
theorem pt_mix (p : ℝ) : pt (mix p) *ᵥ anti = (((1 - 3 * p) / 4 : ℝ) : ℂ) • anti := by
  have one : pt (1 : Op (Fin 2 × Fin 2)) = 1 := by
    rw [← one_kronecker_one, pt_kronecker, transpose_one]
  rw [mix, map_add, map_smul, map_smul, pt_bell, one, add_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, exchange_anti, one_mulVec, smul_neg, smul_neg, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- Step 2, part (b). -/
theorem partB {p : ℝ} (h0 : 1 / 3 < p) (h1 : p ≤ 1) : Entangled (mix p) :=
  ⟨mix_state (by linarith) h1, fun h =>
    not_pos anti_ne (c := (1 - 3 * p) / 4) (by linarith) (pt_mix p) (partA h)⟩

/-- ana.quantum.peres.proof. -/
theorem peres {m n : ℕ} :
    (∀ ρ : Op (Fin m × Fin n), IsState ρ → Separable ρ → (pt ρ).PosSemidef) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → IsState (mix p)) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 1 / 3 < p → Entangled (mix p) :=
  ⟨fun _ _ => partA, fun _ => mix_state, fun _ _ h1 h => partB h h1⟩

end Arche.Lessons.Quantum.Peres
