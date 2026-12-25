import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.ParabolaAndLines.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.nearest.steps.parabola-and-lines`, stated in the problem
"Determinants of plus and minus one".
-/

open Matrix

/-- Every entry is `1` or `-1`. -/
def IsSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- Any two different columns are perpendicular. -/
def PerpColumns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j k, j ≠ k → ∑ i, A i j * A i k = 0

/-- If the eigenvalues of a positive semidefinite matrix have the sum `n`, its determinant is at
most `1`, and it is `1` only for the unit matrix. -/
theorem det_le_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (ht : P.trace = n) :
    P.det ≤ 1 ∧ (P.det = 1 → P = 1) := by
  let l := hP.isHermitian.eigenvalues
  have hd : P.det = ∏ i, l i := by simpa using hP.isHermitian.det_eq_prod_eigenvalues
  have hs : ∑ i, (l i - 1) = 0 := by
    have h := hP.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at h
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [Finset.sum_sub_distrib]
    simp [l, ← h]
  have h0 : 0 ≤ P.det := hP.det_nonneg
  rcases h0.eq_or_lt with h0 | h0
  · exact ⟨by rw [← h0]; exact zero_le_one, fun h => absurd (h0.trans h) zero_ne_one⟩
  have hl : ∀ i, 0 < l i := fun i => (hP.eigenvalues_nonneg i).lt_of_ne' fun h =>
    h0.ne' (hd.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  have hlog : Real.log P.det = ∑ i, Real.log (l i) := by
    rw [hd, Real.log_prod fun i _ => (hl i).ne']
  have hle : ∀ i ∈ Finset.univ, Real.log (l i) ≤ l i - 1 :=
    fun i _ => Real.log_le_sub_one_of_pos (hl i)
  constructor
  · refine (Real.log_nonpos_iff h0.le).1 ?_
    rw [hlog, ← hs]
    exact Finset.sum_le_sum hle
  · intro h1
    rw [h1, Real.log_one, ← hs] at hlog
    have h2 := (Finset.sum_eq_sum_iff_of_le hle).1 hlog.symm
    have h3 : ∀ i, l i = 1 := fun i => by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (hl i) hne).ne (h2 i (Finset.mem_univ i))
    have h4 := hP.isHermitian.spectral_theorem
    have h5 : (RCLike.ofReal ∘ hP.isHermitian.eigenvalues : Fin n → ℝ) = fun _ => 1 :=
      funext fun i => by simpa using h3 i
    rw [h5, diagonal_one, map_one] at h4
    exact h4

/-- The bound, and when it is reached. -/
theorem bound {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSign A) :
    |A.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) ∧ (|A.det| = (n : ℝ) ^ ((n : ℝ) / 2) ↔ PerpColumns A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg hn0.le _
  have hent : ∀ j k, (Aᵀ * A) j k = ∑ i, A i j * A i k := fun j k => by
    simp [Matrix.mul_apply]
  have hdiag : ∀ j, (Aᵀ * A) j j = n := fun j => by
    rw [hent, Finset.sum_congr rfl fun i _ => (by rcases hA i j with h | h <;> simp [h] :
      A i j * A i j = 1)]
    simp
  let P : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • (Aᵀ * A)
  have hP : P.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self A
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.smul (inv_nonneg.2 hn0.le)
  have htr : P.trace = n := by
    have h : (Aᵀ * A).trace = n * n := by simp [trace, hdiag]
    rw [show P.trace = (n : ℝ)⁻¹ * (Aᵀ * A).trace from trace_smul _ _, h,
      inv_mul_cancel_left₀ hn0.ne']
  have hdet : P.det = A.det ^ 2 / (n : ℝ) ^ n := by
    simp only [P, det_smul, det_mul, det_transpose, Fintype.card_fin, inv_pow]
    field_simp
  obtain ⟨h1, h2⟩ := det_le_one hP htr
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn0 n
  refine ⟨?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq ?_ hpos
    rw [hsq]
    rwa [hdet, div_le_one hnn] at h1
  · intro h j k hjk
    have h3 : A.det ^ 2 = (n : ℝ) ^ n := by rw [← sq_abs, h, hsq]
    have h4 := h2 (by rw [hdet, h3, div_self hnn.ne'])
    have h5 := congrFun (congrFun h4 j) k
    simpa [P, hent, one_apply_ne hjk, hn0.ne'] using h5
  · intro h
    have h3 : Aᵀ * A = (n : ℝ) • 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [hdiag]
      · rw [hent, h j k hjk]
        simp [hjk]
    have h4 := congrArg det h3
    rw [det_mul, det_transpose, det_smul, det_one, Fintype.card_fin, mul_one, ← sq] at h4
    rw [← sq_eq_sq₀ (abs_nonneg _) hpos, sq_abs, h4, hsq]

/-- Three perpendicular columns of signs exist only if the length is divisible by `4`. -/
theorem four_dvd {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSign A)
    (h : PerpColumns A) : 4 ∣ n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hk : ∀ i, ∃ m : ℕ, 1 + A i a * A i b + A i a * A i c + A i b * A i c = 4 * m := by
    intro i
    rcases hA i a with h1 | h1 <;> rcases hA i b with h2 | h2 <;> rcases hA i c with h3 | h3 <;>
      first
      | (refine ⟨0, ?_⟩; rw [h1, h2, h3]; norm_num; done)
      | (refine ⟨1, ?_⟩; rw [h1, h2, h3]; norm_num)
  choose m hm using hk
  have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hm i
  simp only [Finset.sum_add_distrib] at hs
  rw [h a b (by simp [a, b]), h a c (by simp [a, c]), h b c (by simp [b, c]), ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    add_zero] at hs
  exact ⟨∑ i, m i, by exact_mod_cast hs⟩

/-- The sign that belongs to a truth value. -/
def sgn (x : Bool) : ℤ := bif x then 1 else -1

/-- The determinant of a table of whole numbers with three rows, written out. -/
def det3 (a b c d e f g h i : ℤ) : ℤ :=
  a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g

/-- The `512` matrices of signs with three rows. -/
theorem det_three : ∀ a b c d e f g h i : Bool,
    det3 (sgn a) (sgn b) (sgn c) (sgn d) (sgn e) (sgn f) (sgn g) (sgn h) (sgn i) = 0 ∨
    det3 (sgn a) (sgn b) (sgn c) (sgn d) (sgn e) (sgn f) (sgn g) (sgn h) (sgn i) = 4 ∨
    det3 (sgn a) (sgn b) (sgn c) (sgn d) (sgn e) (sgn f) (sgn g) (sgn h) (sgn i) = -4 := by
  decide +kernel

/-- The claim `m3`. -/
theorem certificate :
    -- the bound, and equality exactly for perpendicular columns
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsSign A →
      |A.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) ∧
      (|A.det| = (n : ℝ) ^ ((n : ℝ) / 2) ↔ PerpColumns A)) ∧
    -- equality occurs for `n = 2` and `n = 4`
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsSign A ∧ |A.det| = (2 : ℝ) ^ ((2 : ℝ) / 2)) ∧
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSign A ∧ |A.det| = (4 : ℝ) ^ ((4 : ℝ) / 2)) ∧
    -- for `n = 3` the determinant is `0`, `4` or `-4`, and `4` occurs
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsSign A → A.det = 0 ∨ A.det = 4 ∨ A.det = -4) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsSign A ∧ A.det = 4) ∧
    -- if `n` is at least `3` and equality holds, `n` is divisible by `4`
    (∀ n : ℕ, 3 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsSign A →
      |A.det| = (n : ℝ) ^ ((n : ℝ) / 2) → 4 ∣ n) := by
  refine ⟨fun n hn A hA => bound hn hA, ⟨!![1, 1; 1, -1], ?_, ?_⟩,
    ⟨!![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1], ?_, ?_⟩, fun A hA => ?_,
    ⟨!![-1, 1, 1; 1, -1, 1; 1, 1, -1], ?_, ?_⟩, fun n hn A hA h => ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · norm_num [det_fin_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · have h := (bound (n := 4) (by norm_num)
      (A := !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]) ?_).2.2 ?_
    · exact_mod_cast h
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | norm_num [Fin.sum_univ_four]
  · have hs : ∀ i j, ∃ x, A i j = (sgn x : ℝ) := fun i j => by
      rcases hA i j with h | h
      · exact ⟨true, by simp [h, sgn]⟩
      · exact ⟨false, by simp [h, sgn]⟩
    choose x hx using hs
    have h := det_three (x 0 0) (x 0 1) (x 0 2) (x 1 0) (x 1 1) (x 1 2) (x 2 0) (x 2 1) (x 2 2)
    simp only [det3] at h
    rw [det_fin_three]
    simp only [hx]
    exact_mod_cast h
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · norm_num [det_fin_three]
  · exact four_dvd hn hA ((bound (by omega) hA).2.1 h)

end Arche.Developments.ParabolaAndLines.Claim3
