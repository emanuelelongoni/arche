import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaTransform1.Decay

open Matrix

variable {n : ℕ}

private theorem lattice :
    Summable fun m : Fin n → ℤ => (1 + ‖fun i => (m i : ℝ)‖)⁻¹ ^ (n + 1) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have rank : Module.finrank ℤ L = n := by
    rw [Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin n)).restrictScalars ℤ), Fintype.card_fin]
  let inc : (Fin n → ℤ) → L := fun m =>
    ⟨fun i => (m i : ℝ), by
      apply ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ _).mpr
      intro i
      rw [Pi.basisFun_repr]
      exact ⟨m i, by simp⟩⟩
  have inj : Function.Injective inc := by
    intro m k h
    funext i
    exact Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val h) i)
  have summ : Summable (fun z : L => (1 + ‖z‖)⁻¹ ^ (n + 1)) := by
    classical
    have h := ZLattice.summable_norm_pow_inv L (n+1) (by omega)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (h.add (hasSum_ite_eq (0:L) (1:ℝ)).summable)
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · simp only [ite_eq_right hz, add_zero]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (norm_pos_iff.mpr hz) (by linarith)) _
  have h := summ.comp_injective inj
  simpa only [Function.comp_def, ← Submodule.norm_coe, inc] using h

/-- Uniform in the shift on each bounded ball, including a possibly singular zero term
of the lattice p-series by using 1 + norm throughout. -/
theorem majorant {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {f : (Fin n → ℝ) → ℂ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)^(n+1)) (R : ℝ) :
    ∃ M : (Fin n → ℤ) → ℝ, Summable M ∧ ∀ m s, ‖s‖ ≤ R →
      ‖f (A *ᵥ (s + fun i => (m i : ℝ)))‖ ≤ M m := by
  let B := (A⁻¹).mulVecLin.toContinuousLinearMap
  let K := 1 + |R| + ‖B‖
  refine ⟨_, lattice.mul_left (|C| * K^(n+1)), ?_⟩
  intro m s hs
  let z : Fin n → ℝ := fun i => m i
  let y := A *ᵥ (s + z)
  have inv : B y = s + z := by
    change A⁻¹ *ᵥ (A *ᵥ (s+z)) = _
    rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have bound : 1 + ‖z‖ ≤ K * (1 + ‖y‖) := by
    have e : B y - s = z := by rw [inv, add_sub_cancel_left]
    have h := norm_sub_le (B y) s
    rw [e] at h
    unfold K
    nlinarith [B.le_opNorm y, hs.trans (le_abs_self R), norm_nonneg B, norm_nonneg y,
      mul_nonneg (abs_nonneg R) (norm_nonneg y)]
  refine (hf y).trans ?_
  change C / (1 + ‖y‖)^(n+1) ≤ |C| * K^(n+1) * (1 + ‖z‖)⁻¹ ^ (n+1)
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
    (abs_nonneg C)

end Arche.Lessons.Astra.AnaTransform1.Decay
