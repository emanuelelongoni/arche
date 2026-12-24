import Arche.Lessons.LinearOde.Exponential
import Arche.Lessons.Operator.JordanChevalley

/-!
A complex matrix is `D + N` with a diagonalisable `D`, a nilpotent `N` and `D N = N D`, written with
matrices, and what this says about `exp (tA)`. The proofs of ana.ode.stability and ana.ode.logarithm
both begin here. The splitting itself is lin.operator.jordan-chevalley.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.SplitExponential
open Exponential
variable {n : ℕ}

/-- `μ` is an eigenvalue of the complex matrix `A`. -/
def Eigenvalue (A : M n) (μ : ℂ) : Prop := ∃ v : V n, v ≠ 0 ∧ A *ᵥ v = μ • v

/-- `A = S diag(d) S⁻¹ + N`, where the two parts commute and `N` is nilpotent. -/
structure Split (A : M n) (S : (M n)ˣ) (d : Fin n → ℂ) (N : M n) : Prop where
  sum : A = S.val * diagonal d * S.inv + N
  comm : Commute (S.val * diagonal d * S.inv) N
  nil : IsNilpotent N

/-- lin.operator.jordan-chevalley for a complex matrix, in a basis of eigenvectors of `D`. -/
theorem exists_split (A : M n) : ∃ S d N, Split A S d N := by
  obtain ⟨⟨⟨D, N⟩, ⟨sum, comm, ⟨b₀, hb₀⟩, nil⟩, -⟩, -⟩ :=
    Operator.JordanChevalley.decomposition (toLin' A) (IsAlgClosed.splits _)
  let b := b₀.reindex (finCongr (Module.finrank_fin_fun ℂ))
  have hb : ∀ i, ∃ a : ℂ, D (b i) = a • b i := fun i => by
    simpa [b] using hb₀ ((finCongr (Module.finrank_fin_fun ℂ)).symm i)
  choose d hd using hb
  -- the columns of `S` are the eigenvectors
  let S₀ : M n := (of fun i => b i)ᵀ
  have hS : IsUnit S₀ := by
    rw [← linearIndependent_col_iff_isUnit]
    exact b.linearIndependent
  obtain ⟨S, eS⟩ := hS
  have key : LinearMap.toMatrix' D * S.val = S.val * diagonal d := by
    rw [eS]
    ext k i
    rw [mul_diagonal]
    have := congrFun ((LinearMap.toMatrix'_mulVec D (b i)).trans (hd i)) k
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  have key' : S.val * diagonal d * S.inv = LinearMap.toMatrix' D := by
    rw [← key, mul_assoc, S.val_inv, mul_one]
  refine ⟨S, d, LinearMap.toMatrix' N, ?_, ?_, ?_⟩
  · rw [key', ← map_add, ← sum]
    exact (Matrix.toMatrix'_mulVecLin A).symm
  · rw [key', Commute, SemiconjBy, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, comm.eq]
  · exact nil.map LinearMap.toMatrixAlgEquiv'

/-- The eigenvalues of `D` are eigenvalues of `A`: the nilpotent part maps an eigenspace of `D` to
itself, so it is zero on some nonzero vector there. -/
theorem Split.eigenvalue {A : M n} {S d N} (h : Split A S d N) (i : Fin n) :
    Eigenvalue A (d i) := by
  classical
  obtain ⟨m, hm⟩ := h.nil
  let v : V n := S.val *ᵥ Pi.single i 1
  have back : S.inv *ᵥ v = Pi.single i 1 := by
    simp only [v]
    rw [mulVec_mulVec, S.inv_val, one_mulVec]
  have v0 : v ≠ 0 := by
    intro e
    rw [e, mulVec_zero] at back
    simpa using congrFun back i
  have Dv : (S.val * diagonal d * S.inv) *ᵥ v = d i • v := by
    rw [← mulVec_mulVec, back, ← mulVec_mulVec, diagonal_mulVec_single, mul_one,
      ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have ex : ∃ k, N ^ k *ᵥ v = 0 := ⟨m, by rw [hm, zero_mulVec]⟩
  have pos : Nat.find ex ≠ 0 := fun e => v0 (by simpa [e] using Nat.find_spec ex)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨N ^ k *ᵥ v, Nat.find_min ex (by rw [hk]; exact k.lt_succ_self), ?_⟩
  have Nw : N *ᵥ N ^ k *ᵥ v = 0 := by
    have := Nat.find_spec ex
    rwa [hk, pow_succ', ← mulVec_mulVec] at this
  rw [congrArg (· *ᵥ N ^ k *ᵥ v) h.sum]
  rw [add_mulVec, Nw, add_zero, mulVec_mulVec, (h.comm.pow_right k).eq, ← mulVec_mulVec, Dv,
    mulVec_smul]

/-- `exp (tA) = exp (tD) exp (tN)`. -/
theorem Split.exp_eq {A : M n} {S d N} (h : Split A S d N) (t : ℝ) :
    exp (t • A) = exp (t • (S.val * diagonal d * S.inv)) * exp (t • N) := by
  refine Eq.trans ?_ (addition _ _ ((h.comm.smul_left t).smul_right t))
  rw [← smul_add, ← h.sum]
  rfl

/-- In a basis of eigenvectors `exp (tD)` is diagonal with the entries `exp (t dᵢ)`. -/
theorem exp_diagonalisable (S : (M n)ˣ) (d : Fin n → ℂ) (t : ℝ) :
    exp (t • (S.val * diagonal d * S.inv)) =
      S.val * diagonal (fun i => Complex.exp (t * d i)) * S.inv := by
  have e : t • (S.val * diagonal d * S.inv) =
      S.val * diagonal (fun i => (t : ℂ) * d i) * S.inv := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [e, similarity, exp_diagonal]
  congr 3
  ext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The series for a nilpotent element ends. -/
theorem exp_nilpotent {N : M n} {m : ℕ} (h : N ^ m = 0) :
    exp N = ∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ • N ^ k := by
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) N).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [pow_eq_zero_of_le hk h, smul_zero]

/-- `‖exp (tN)‖` is at most a polynomial in `t ≥ 0`. -/
theorem norm_exp_nilpotent {N : M n} {m : ℕ} (h : N ^ m = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • N)‖ ≤ ∑ k ∈ Finset.range m, ‖N ^ k‖ * (t ^ k / k.factorial) := by
  rw [exp_nilpotent (N := t • N) (m := m) (by rw [smul_pow, h, smul_zero])]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  rw [smul_pow, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  ring

/-- `e^{-αt} ‖exp (tN)‖` is bounded for `t ≥ 0`. -/
theorem nilpotent_bounded {N : M n} (h : IsNilpotent N) {α : ℝ} (hα : 0 < α) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(α * t)) * ‖exp (t • N)‖ ≤ C := by
  obtain ⟨m, hm⟩ := h
  refine ⟨∑ k ∈ Finset.range m, ‖N ^ k‖ * (α ^ k)⁻¹, by positivity, fun t ht => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_exp_nilpotent hm ht) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have e := Real.pow_div_factorial_le_exp (α * t) (by positivity) k
  have p : t ^ k / k.factorial ≤ (α ^ k)⁻¹ * Real.exp (α * t) := by
    rw [mul_pow, mul_div_assoc] at e
    rwa [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  calc Real.exp (-(α * t)) * (‖N ^ k‖ * (t ^ k / k.factorial))
      ≤ Real.exp (-(α * t)) * (‖N ^ k‖ * ((α ^ k)⁻¹ * Real.exp (α * t))) := by gcongr
    _ = ‖N ^ k‖ * (α ^ k)⁻¹ * (Real.exp (-(α * t)) * Real.exp (α * t)) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end Arche.Lessons.LinearOde.SplitExponential
