import Arche.Lessons.LinearOde.SplitExponential

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
open Arche.Lessons.LinearOde.Exponential Arche.Lessons.LinearOde.SplitExponential

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Components
variable {n : ℕ}

lemma truncation {N : M n} (h : IsNilpotent N) : N ^ n = 0 := by
  obtain ⟨m, hm⟩ := h
  have hk := Module.End.ker_pow_le_ker_pow_finrank (toLinAlgEquiv' N) m
  rw [Module.finrank_fin_fun, ← map_pow, hm, map_zero, LinearMap.ker_zero,
    top_le_iff, LinearMap.ker_eq_top, ← map_pow, ← map_zero toLinAlgEquiv'] at hk
  exact toLinAlgEquiv'.injective hk

theorem certificate (A : M n) (x : ℝ → V n)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) :
    ∃ (d : Fin n → ℂ) (c : Fin n → ℕ → Fin n → ℂ), (∀ i, Eigenvalue A (d i)) ∧
      ∀ (j : Fin n) (t : ℝ), x t j = ∑ k ∈ Finset.range n, ∑ i : Fin n,
        c j k i * (t : ℂ)^k * Complex.exp (d i * t) := by
  obtain ⟨S, d, N, hs⟩ := exists_split A
  refine ⟨d, fun j k i => S.val j i * (S.inv *ᵥ (N ^ k *ᵥ x 0)) i / k.factorial,
    hs.eigenvalue, fun j t => ?_⟩
  have h := congrFun ((initialValue A 0 (x 0)).2.2 x rfl hx) t
  simp only [sub_zero] at h
  have hn : (t • N) ^ n = 0 := by rw [smul_pow, truncation hs.nil, smul_zero]
  rw [h, hs.exp_eq, exp_diagonalisable, exp_nilpotent hn, ← mulVec_mulVec, sum_mulVec,
    mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_smul, mulVec_smul, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec_diagonal, mulVec_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, mul_comm (t : ℂ) (d i), div_eq_mul_inv]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Components
