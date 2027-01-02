import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Eigen

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Hahn

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.HahnDefs
open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Eigen
open Finset
open Matrix hiding J

noncomputable section

variable {n m : ℕ} {w : ℕ → ℝ}

/-- Coefficients in the falling factorial basis. Start with a constant
coefficient of one and cancel each lower term against the next one. -/
private def coeff (n m k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => coeff n m k j * (eig n j - eig n k) / lowerCoeff n m (j + 1)

private lemma coeff_step (hm : m ≤ n) (k : ℕ) {j : ℕ} (hj : j + 1 < n + m) :
    coeff n m k (j + 1) * lowerCoeff n m (j + 1) = coeff n m k j * (eig n j - eig n k) := by
  rw [coeff, div_mul_cancel₀ _ (lowerCoeff_pos hm hj).ne']

private lemma coeff_ne (hm : m ≤ n) {k : ℕ} (hk : k < n + m) (j : ℕ) (hj : j ≤ k) :
    coeff n m k j ≠ 0 := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff]
    exact div_ne_zero (mul_ne_zero (ih (by omega))
      (sub_ne_zero.mpr (eig_lt n m hm (by omega : j < k) hk).ne))
      (lowerCoeff_pos hm (by omega : j + 1 < n + m)).ne'

private def truncation (n m : ℕ) (w : ℕ → ℝ) (k j : ℕ) : Fin (n + m) → ℝ :=
  ∑ r ∈ range (j + 1), coeff n m k r • U n m w r

/-- After j cancellations, only the degree-j term can remain. -/
private lemma residual (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1))
    (k j : ℕ) (hj : j < n + m) :
    J n m *ᵥ truncation n m w k j = eig n k • truncation n m w k j +
      (coeff n m k j * (eig n j - eig n k)) • U n m w j := by
  induction j with
  | zero =>
    simp only [truncation, sum_range_succ, range_zero, sum_empty, zero_add, coeff, one_smul,
      one_mul, action_zero hm hr]
    simp [eig]
  | succ j ih =>
    have step : truncation n m w k (j + 1) =
        truncation n m w k j + coeff n m k (j + 1) • U n m w (j + 1) := by
      unfold truncation
      rw [sum_range_succ]
    rw [step, mulVec_add, mulVec_smul, ih (by omega), action_succ hm hr,
      ← coeff_step hm k hj]
    module

private def raw (n m : ℕ) (w : ℕ → ℝ) (k : Fin (n + m)) := truncation n m w k.val k.val

private lemma raw_eigen (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1))
    (k : Fin (n + m)) :
    J n m *ᵥ raw n m w k = eig n k.val • raw n m w k := by
  simp only [raw, residual hm hr k.val k.val k.isLt, sub_self, mul_zero, zero_smul, add_zero]

private lemma raw_zero (hn : 0 < n) (w : ℕ → ℝ) (k : Fin (n + m)) :
    raw n m w k ⟨0, by omega⟩ = Real.sqrt (w 0) := by
  simp [raw, truncation, U, fall_at_zero, ite_mul, mul_ite, coeff]

private lemma raw_pos (hn : 0 < n) (hw : ∀ i, i < n + m → 0 < w i) (k : Fin (n + m)) :
    0 < raw n m w k ⬝ᵥ raw n m w k := by
  apply sum_pos' (fun y _ => mul_self_nonneg _)
  refine ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
  rw [raw_zero hn]
  exact mul_pos (Real.sqrt_pos.mpr (hw 0 (by omega))) (Real.sqrt_pos.mpr (hw 0 (by omega)))

/-- Normalize the eigenvectors in the ordinary Euclidean norm. -/
private def vec (n m : ℕ) (w : ℕ → ℝ) (k : Fin (n + m)) :=
  (Real.sqrt (raw n m w k ⬝ᵥ raw n m w k))⁻¹ • raw n m w k

private lemma unit (hn : 0 < n) (hw : ∀ i, i < n + m → 0 < w i) (k : Fin (n + m)) :
    vec n m w k ⬝ᵥ vec n m w k = 1 := by
  have pos := raw_pos hn hw k
  rw [vec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

private lemma vec_eigen (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1))
    (k : Fin (n + m)) :
    J n m *ᵥ vec n m w k = eig n k.val • vec n m w k := by
  rw [vec, mulVec_smul, raw_eigen hm hr, smul_comm]

private lemma orthogonal (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1))
    {i j : Fin (n + m)} (h : i ≠ j) :
    vec n m w i ⬝ᵥ vec n m w j = 0 := by
  have ne : eig n j.val ≠ eig n i.val := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (eig_lt n m hm h j.isLt).ne'
    · exact (eig_lt n m hm h i.isLt).ne
  have sym : (J n m)ᵀ = J n m := Matrix.ext fun a b => symmetric n m b a
  have e := (J n m).dotProduct_transpose_mulVec (vec n m w i) (vec n m w j)
  rw [sym, vec_eigen hm hr, vec_eigen hm hr, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (vec n m w j), smul_eq_mul, smul_eq_mul] at e
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne)
  rw [sub_mul, e, sub_self]

/-- Triangular back substitution. The coefficient of the highest falling
factorial in the k-th eigenvector never vanishes. -/
private lemma contains_U (hn : 0 < n) (hm : m ≤ n) (hw : ∀ i, i < n + m → 0 < w i)
    (V : Submodule ℝ (Fin (n + m) → ℝ))
    (hv : ∀ i : Fin n, vec n m w (Fin.castAdd m i) ∈ V) (j : ℕ) (hj : j < n) :
    U n m w j ∈ V := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let i : Fin n := ⟨j, hj⟩
    let k := Fin.castAdd m i
    have ne := inv_ne_zero (Real.sqrt_pos.mpr (raw_pos hn hw k)).ne'
    have hraw : raw n m w k ∈ V := (V.smul_mem_iff ne).mp (hv i)
    change (∑ r ∈ range (j + 1), coeff n m j r • U n m w r) ∈ V at hraw
    rw [sum_range_succ] at hraw
    have lower : (∑ r ∈ range j, coeff n m j r • U n m w r) ∈ V := by
      apply V.sum_mem
      intro r hr
      have lt := mem_range.mp hr
      exact V.smul_mem _ (ih r lt (lt.trans hj))
    have top := coeff_ne hm (by omega : j < n + m) j le_rfl
    exact (V.smul_mem_iff top).mp ((V.add_mem_iff_right lower).mp hraw)

/-- Multiplication by l+y raises the falling factorial degree by one and
adds a multiple of the current term. -/
private lemma shifted (V : Submodule ℝ (Fin (n + m) → ℝ))
    (hu : ∀ k < n, U n m w k ∈ V) (l : ℝ) (r k : ℕ) (h : r + k < n) :
    (fun y : Fin (n + m) => (l + y.val : ℝ)^r * U n m w k y) ∈ V := by
  induction r generalizing k with
  | zero => simpa using hu k (by omega)
  | succ r ih =>
    have step : (fun y : Fin (n + m) => (l + y.val : ℝ)^(r + 1) * U n m w k y) =
        (fun y : Fin (n + m) => (l + y.val : ℝ)^r * U n m w (k + 1) y) +
          (l + k) • (fun y : Fin (n + m) => (l + y.val : ℝ)^r * U n m w k y) := by
      funext y
      simp only [U, fall_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    rw [step]
    exact V.add_mem (ih (k + 1) (by omega)) (V.smul_mem _ (ih k (by omega)))

/-- The finite Hahn eigenbasis. The first n vectors span every weighted
shifted power of degree less than n. -/
theorem basis (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) (w : ℕ → ℝ)
    (hw : ∀ i, i < n + m → 0 < w i)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1)) (l : ℝ) :
    ∃ v : Fin (n + m) → Fin (n + m) → ℝ,
      (∀ i j, ∑ y, v i y * v j y = if i = j then 1 else 0) ∧
      (∀ k y, ∑ z, J n m y z * v k z = eig n k.val * v k y) ∧
      (∃ C : Matrix (Fin n) (Fin n) ℝ, ∀ (i : Fin n) (y : Fin (n + m)),
        (l + y.val : ℝ)^i.val * Real.sqrt (w y.val) =
          ∑ k : Fin n, C i k * v (Fin.castAdd m k) y) := by
  refine ⟨vec n m w, ?_, ?_, ?_⟩
  · intro i j
    split
    · subst j; exact unit hn hw i
    · exact orthogonal hm hr (by assumption)
  · intro k y
    exact congrFun (vec_eigen hm hr k) y
  · let low := fun i : Fin n => vec n m w (Fin.castAdd m i)
    let V := Submodule.span ℝ (Set.range low)
    have hv (i : Fin n) : low i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have hu := contains_U hn hm hw V hv
    have powers (i : Fin n) :
        (fun y : Fin (n + m) => (l + y.val : ℝ)^i.val * Real.sqrt (w y.val)) ∈ V := by
      simpa only [U, fall_zero, one_mul] using shifted V hu l i.val 0 (by omega)
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ (v := low)).mp (powers i)
    refine ⟨Matrix.of c, ?_⟩
    intro i y
    simpa [low] using congrFun (hc i).symm y

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Hahn
