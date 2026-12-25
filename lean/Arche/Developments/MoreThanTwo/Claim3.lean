import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
paragraph "The matrices".

Columns are functions `Fin 2 → ℝ`, and `M *ᵥ w` is the matrix `M` times the column `w`. The line of
a column `u ≠ 0` is its span `ℝ ∙ u`.
-/

open Matrix

/-- The matrix with the rows `(t, 1 - t²)` and `(1, -t)`. -/
def mirror (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, 1 - t ^ 2; 1, -t]

/-- Two columns are linearly independent exactly if their determinant is not `0`. -/
theorem indep_iff (u v : Fin 2 → ℝ) :
    LinearIndependent ℝ ![u, v] ↔ u 0 * v 1 - v 0 * u 1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hd
    have h1 := h (v 1) (-u 1) (by
      ext i; fin_cases i <;> simp
      · linear_combination hd
      · ring)
    have h2 := h (v 0) (-u 0) (by
      ext i; fin_cases i <;> simp
      · ring
      · linear_combination -hd)
    have h3 := h 1 0 (by
      ext i; fin_cases i <;> simp
      · linarith [h2.2]
      · linarith [h1.2])
    exact one_ne_zero h3.1
  · intro hd s t hst
    have h0 : s * u 0 + t * v 0 = 0 := by simpa using congrFun hst 0
    have h1 : s * u 1 + t * v 1 = 0 := by simpa using congrFun hst 1
    constructor
    · refine (mul_eq_zero.mp (?_ : s * (u 0 * v 1 - v 0 * u 1) = 0)).resolve_right hd
      linear_combination v 1 * h0 - v 0 * h1
    · refine (mul_eq_zero.mp (?_ : t * (u 0 * v 1 - v 0 * u 1) = 0)).resolve_right hd
      linear_combination u 0 * h1 - u 1 * h0

/-- A matrix is known from what it does to two linearly independent columns. -/
theorem agree {u v : Fin 2 → ℝ} (h : LinearIndependent ℝ ![u, v])
    {M N : Matrix (Fin 2) (Fin 2) ℝ} (hu : M *ᵥ u = N *ᵥ u) (hv : M *ᵥ v = N *ᵥ v) : M = N := by
  have hd := (indep_iff u v).mp h
  ext i j
  have h0 := congrFun hu i
  have h1 := congrFun hv i
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  refine sub_eq_zero.mp ((mul_eq_zero.mp
    (?_ : (M i j - N i j) * (u 0 * v 1 - v 0 * u 1) = 0)).resolve_right hd)
  fin_cases j
  · change (M i 0 - N i 0) * _ = 0
    linear_combination v 1 * h0 - u 1 * h1
  · change (M i 1 - N i 1) * _ = 0
    linear_combination u 0 * h1 - v 0 * h0

/-- For linearly independent `u`, `v` some matrix fixes `u` and turns `v` into its negative. -/
theorem exists_mirror {u v : Fin 2 → ℝ} (h : LinearIndependent ℝ ![u, v]) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M *ᵥ u = u ∧ M *ᵥ v = -v := by
  have hd := (indep_iff u v).mp h
  refine ⟨(u 0 * v 1 - v 0 * u 1)⁻¹ • !![u 0 * v 1 + v 0 * u 1, -2 * u 0 * v 0;
    2 * u 1 * v 1, -(u 0 * v 1 + v 0 * u 1)], ?_, ?_⟩
  all_goals
    rw [smul_mulVec, inv_smul_eq_iff₀ hd]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- A matrix with `M² = 1` on the two columns has the square `1`. -/
theorem mirror_sq {u v : Fin 2 → ℝ} (h : LinearIndependent ℝ ![u, v])
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hu : M *ᵥ u = u) (hv : M *ᵥ v = -v) : M ^ 2 = 1 := by
  refine agree h ?_ ?_
  · rw [pow_two, ← mulVec_mulVec, hu, hu, one_mulVec]
  · rw [pow_two, ← mulVec_mulVec, hv, mulVec_neg, hv, neg_neg, one_mulVec]

/-- If `M` fixes `u` and turns `v` into its negative, the columns fixed by `M` are the line of `u`,
and the columns that `M` turns into their negatives are the line of `v`. -/
theorem lines {u v : Fin 2 → ℝ} (h : LinearIndependent ℝ ![u, v])
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hu : M *ᵥ u = u) (hv : M *ᵥ v = -v) (w : Fin 2 → ℝ) :
    (w ∈ Submodule.span ℝ {u} ↔ M *ᵥ w = w) ∧ (w ∈ Submodule.span ℝ {v} ↔ M *ᵥ w = -w) := by
  have hd := (indep_iff u v).mp h
  -- every column is a combination of the two
  obtain ⟨s, t, rfl⟩ : ∃ s t : ℝ, w = s • u + t • v := by
    refine ⟨(w 0 * v 1 - v 0 * w 1) / (u 0 * v 1 - v 0 * u 1),
      (u 0 * w 1 - w 0 * u 1) / (u 0 * v 1 - v 0 * u 1), ?_⟩
    ext i
    have hinv := mul_inv_cancel₀ hd
    fin_cases i <;> simp [div_eq_mul_inv]
    · linear_combination -w 0 * hinv
    · linear_combination -w 1 * hinv
  have hM : M *ᵥ (s • u + t • v) = s • u - t • v := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, hu, hv, smul_neg, sub_eq_add_neg]
  have hp := LinearIndependent.pair_iff.mp h
  simp only [Submodule.mem_span_singleton, hM]
  refine ⟨⟨?_, fun he => ?_⟩, ⟨?_, fun he => ?_⟩⟩
  · rintro ⟨c, hc⟩
    have := (hp (s - c) t (by rw [sub_smul, hc]; abel)).2
    rw [this, zero_smul, add_zero, sub_zero]
  · have := (hp 0 (2 * t) (by
      rw [zero_smul, zero_add, two_mul, add_smul]
      have := sub_eq_zero.mpr he
      rw [← neg_eq_zero, ← this]; abel)).2
    exact ⟨s, by rw [show t = 0 by linarith, zero_smul, add_zero]⟩
  · rintro ⟨c, hc⟩
    have := (hp s (t - c) (by rw [sub_smul, hc]; abel)).1
    rw [this, zero_smul, zero_add, zero_sub]
  · have := (hp (2 * s) 0 (by
      rw [zero_smul, add_zero, two_mul, add_smul]
      have := sub_eq_zero.mpr he
      rw [← this]; abel)).1
    exact ⟨t, by rw [show s = 0 by linarith, zero_smul, zero_add]⟩

/-- The claim `m3`. -/
theorem certificate :
    -- the matrix of the page and its two directions
    (∀ t : ℝ, mirror t *ᵥ ![1 + t, 1] = ![1 + t, 1] ∧ mirror t *ᵥ ![t - 1, 1] = -![t - 1, 1] ∧
      LinearIndependent ℝ ![![1 + t, 1], ![t - 1, 1]] ∧
      ((1 / 2 : ℝ) • (1 + mirror t)) *ᵥ ![1 + t, 1] = ![1 + t, 1] ∧
      ((1 / 2 : ℝ) • (1 + mirror t)) *ᵥ ![t - 1, 1] = 0) ∧
    -- two linearly independent columns give exactly one such matrix, and its square is `1`
    (∀ u v : Fin 2 → ℝ, LinearIndependent ℝ ![u, v] →
      (∃! M : Matrix (Fin 2) (Fin 2) ℝ, M *ᵥ u = u ∧ M *ᵥ v = -v) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M *ᵥ u = u → M *ᵥ v = -v → M ^ 2 = 1) ∧
    -- different lines give different matrices
    (∀ (u v u' v' : Fin 2 → ℝ) (M M' : Matrix (Fin 2) (Fin 2) ℝ),
      LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u', v'] →
      M *ᵥ u = u → M *ᵥ v = -v → M' *ᵥ u' = u' → M' *ᵥ v' = -v' →
      Submodule.span ℝ {u} ≠ Submodule.span ℝ {u'} ∨
        Submodule.span ℝ {v} ≠ Submodule.span ℝ {v'} → M ≠ M') := by
  refine ⟨fun t => ?_, fun u v h => ⟨?_, fun M => mirror_sq h⟩, ?_⟩
  · have h1 : mirror t *ᵥ ![1 + t, 1] = ![1 + t, 1] := by
      ext i; fin_cases i <;> simp [mirror, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have h2 : mirror t *ᵥ ![t - 1, 1] = -![t - 1, 1] := by
      ext i; fin_cases i <;> simp [mirror, mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · ring
    refine ⟨h1, h2, (indep_iff _ _).mpr ?_, ?_, ?_⟩
    · simp only [cons_val_zero, cons_val_one]
      ring_nf
      norm_num
    · rw [smul_mulVec, add_mulVec, one_mulVec, h1, ← two_smul ℝ, smul_smul]
      norm_num
    · rw [smul_mulVec, add_mulVec, one_mulVec, h2, add_neg_cancel, smul_zero]
  · obtain ⟨M, hu, hv⟩ := exists_mirror h
    exact ⟨M, ⟨hu, hv⟩, fun N hN => agree h (hN.1.trans hu.symm) (hN.2.trans hv.symm)⟩
  · rintro u v u' v' M _ h h' hu hv hu' hv' hne rfl
    rcases hne with hne | hne
    · exact hne (Submodule.ext fun w =>
        (lines h hu hv w).1.trans (lines h' hu' hv' w).1.symm)
    · exact hne (Submodule.ext fun w =>
        (lines h hu hv w).2.trans (lines h' hu' hv' w).2.symm)

end Arche.Developments.MoreThanTwo.Claim3
