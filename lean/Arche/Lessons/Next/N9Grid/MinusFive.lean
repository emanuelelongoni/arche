import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# Integer matrices of size two with the square `-n`

`mod.grid.minus-five.proof`. The form `q_M(v) = det(v, Mv)` and the reduction of Step 4 are proved for
`M ^ 2 = -n I` with an arbitrary `n ≥ 1`, so that `x.mod.grid.small-squares.solution` can use them.
-/

namespace Arche.Lessons.Next.N9Grid.MinusFive

open Matrix

/-- Integer matrices of size two. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- `P M P⁻¹ = M'` for an integer matrix `P` with determinant `1` or `-1`. -/
def Similar (M M' : Mat) : Prop :=
  ∃ P : Mat, (P.det = 1 ∨ P.det = -1) ∧ P * M * P⁻¹ = M'

theorem isUnit_det {P : Mat} (h : P.det = 1 ∨ P.det = -1) : IsUnit P.det :=
  Int.isUnit_iff.2 h

/-- The equation without the inverse. -/
theorem similar_iff {M M' : Mat} :
    Similar M M' ↔ ∃ P : Mat, (P.det = 1 ∨ P.det = -1) ∧ P * M = M' * P := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, by rw [nonsing_inv_mul_cancel_right _ _ (isUnit_det hP)]⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, by rw [h, mul_nonsing_inv_cancel_right _ _ (isUnit_det hP)]⟩

theorem Similar.symm {M M' : Mat} (h : Similar M M') : Similar M' M := by
  obtain ⟨P, hP, rfl⟩ := h
  have hu := isUnit_det hP
  refine similar_iff.2 ⟨P⁻¹, ?_, ?_⟩
  · have h1 : P⁻¹.det * P.det = 1 := by rw [← det_mul, nonsing_inv_mul _ hu, det_one]
    rcases hP with h | h <;> rw [h] at h1 <;> omega
  · rw [Matrix.mul_assoc P, nonsing_inv_mul_cancel_left _ _ hu]

theorem Similar.trans {M M' M'' : Mat} (h : Similar M M') (h' : Similar M' M'') :
    Similar M M'' := by
  obtain ⟨P, hP, h⟩ := similar_iff.1 h
  obtain ⟨Q, hQ, h'⟩ := similar_iff.1 h'
  refine similar_iff.2 ⟨Q * P, ?_, ?_⟩
  · rw [det_mul]
    rcases hP with a | a <;> rcases hQ with b | b <;> simp [a, b]
  · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc]

/-! ### Step 1, the part on the characteristic polynomial -/

/-- A square is not `-n`. -/
theorem no_root {n : ℤ} (hn : 1 ≤ n) (a : ℤ) : a * a ≠ -n := by nlinarith [mul_self_nonneg a]

/-- No `M` with the square `-n` is a multiple of `I`. -/
theorem not_scalar {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) (a : ℤ) :
    M ≠ a • (1 : Mat) := by
  rintro rfl
  have h := congrFun (congrFun hM 0) 0
  rw [smul_mul_smul_comm, Matrix.mul_one] at h
  simp [Matrix.smul_apply] at h
  exact no_root hn a h

/-- The characteristic polynomial of `M` is `t² + n`: the trace is `0` and the determinant is `n`.
Otherwise the difference of the two polynomials would make `M` a multiple of `I`. -/
theorem trace_det {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    M 1 1 = -M 0 0 ∧ M 0 0 * M 0 0 + M 0 1 * M 1 0 = -n := by
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  have h10 := congrFun (congrFun hM 1) 0
  have h11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  refine ⟨?_, h00⟩
  by_contra ht
  have ht : M 0 0 + M 1 1 ≠ 0 := fun h => ht (by linarith)
  have b0 : M 0 1 = 0 := (mul_eq_zero.1 (by linear_combination h01 :
    (M 0 0 + M 1 1) * M 0 1 = 0)).resolve_left ht
  have c0 : M 1 0 = 0 := (mul_eq_zero.1 (by linear_combination h10 :
    (M 0 0 + M 1 1) * M 1 0 = 0)).resolve_left ht
  have d0 : M 0 0 = M 1 1 := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination h00 - h11 :
    (M 0 0 + M 1 1) * (M 0 0 - M 1 1) = 0)).resolve_left ht)
  refine not_scalar hn hM (M 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b0, c0, d0]

/-- The `2 × 2` submatrices of a `2 × 2` matrix have the determinants `± det` and `0`, so they
generate the ideal of the determinant. -/
theorem minors_two {R : Type*} [CommRing R] (N : Matrix (Fin 2) (Fin 2) R) :
    Ideal.span {x | ∃ r c : Fin 2 → Fin 2, (N.submatrix r c).det = x} = Ideal.span {N.det} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨r, c, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have : (N.submatrix r c).det = N.det ∨ (N.submatrix r c).det = -N.det ∨
        (N.submatrix r c).det = 0 := by
      simp only [det_fin_two, submatrix_apply]
      generalize r 0 = i
      generalize r 1 = j
      generalize c 0 = k
      generalize c 1 = l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one] <;>
        first
        | exact Or.inl trivial
        | exact Or.inl (by ring1)
        | exact Or.inr (Or.inl (by ring1))
        | exact Or.inr (Or.inr (by ring1))
    rcases this with h | h | h <;> simp [h]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨id, id, by rw [submatrix_id_id]⟩

/-- An entry is a `1 × 1` minor. -/
theorem entry_mem {R : Type*} [CommRing R] (N : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    N i j ∈ Ideal.span {x | ∃ r c : Fin 1 → Fin 2, (N.submatrix r c).det = x} :=
  Ideal.subset_span ⟨fun _ => i, fun _ => j, by simp⟩

/-! ### Step 2: the form of a matrix -/

/-- The matrix with the columns `v` and `w`. -/
def cols (v w : Fin 2 → ℤ) : Mat := !![v 0, w 0; v 1, w 1]

/-- `q_M(v)` is the determinant of the matrix with the columns `v` and `Mv`. -/
def q (M : Mat) (v : Fin 2 → ℤ) : ℤ := (cols v (M *ᵥ v)).det

theorem mul_cols (P : Mat) (v w : Fin 2 → ℤ) : P * cols v w = cols (P *ᵥ v) (P *ᵥ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `q_{PMP⁻¹}(Pv) = det P · q_M(v)`. -/
theorem q_conj {P M M' : Mat} (h : P * M = M' * P) (v : Fin 2 → ℤ) :
    q M' (P *ᵥ v) = P.det * q M v := by
  unfold q
  rw [← det_mul, mul_cols, mulVec_mulVec, mulVec_mulVec, h]

theorem q_eq (M : Mat) (v : Fin 2 → ℤ) :
    q M v = M 1 0 * v 0 ^ 2 + (M 1 1 - M 0 0) * v 0 * v 1 - M 0 1 * v 1 ^ 2 := by
  simp [q, cols, det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `c q_M(v) = (c x - a y)² + n y²`. -/
theorem c_mul_q {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) (v : Fin 2 → ℤ) :
    M 1 0 * q M v = (M 1 0 * v 0 - M 0 0 * v 1) ^ 2 + n * v 1 ^ 2 := by
  obtain ⟨h1, h2⟩ := trace_det hn hM
  rw [q_eq, h1]
  linear_combination (-v 1 ^ 2) * h2

theorem c_ne_zero {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    M 1 0 ≠ 0 := by
  intro h
  have h2 := (trace_det hn hM).2
  rw [h] at h2
  exact no_root hn (M 0 0) (by linarith)

theorem c_mul_q_pos {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat))
    {v : Fin 2 → ℤ} (hv : v ≠ 0) : 0 < M 1 0 * q M v := by
  rw [c_mul_q hn hM]
  have hc := c_ne_zero hn hM
  by_cases hy : v 1 = 0
  · have hx : v 0 ≠ 0 := fun hx => hv (by ext i; fin_cases i <;> simp [hx, hy])
    have := pow_pos (abs_pos.2 (mul_ne_zero hc hx)) 2
    rw [sq_abs] at this
    simpa [hy] using this
  · have : 0 < v 1 ^ 2 := by positivity
    have := mul_pos (by linarith : 0 < n) this
    positivity

/-- All values of `q_M` on nonzero vectors have the sign of `c`. -/
theorem q_pos {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) (hc : 0 < M 1 0)
    {v : Fin 2 → ℤ} (hv : v ≠ 0) : 0 < q M v :=
  pos_of_mul_pos_right (c_mul_q_pos hn hM hv) hc.le

/-! ### Step 4: the reduction, for every `n ≥ 1` -/

theorem square_of_similar {n : ℤ} {M M' : Mat} (h : Similar M M')
    (hM : M * M = (-n) • (1 : Mat)) : M' * M' = (-n) • (1 : Mat) := by
  obtain ⟨P, hP, rfl⟩ := h
  have hu := isUnit_det hP
  calc P * M * P⁻¹ * (P * M * P⁻¹) = P * (M * (P⁻¹ * P) * M) * P⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [nonsing_inv_mul _ hu, Matrix.mul_one, hM, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, mul_nonsing_inv _ hu]

/-- If the values are negative, conjugate by the diagonal matrix with `1, -1`. -/
theorem make_positive {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    ∃ M' : Mat, Similar M M' ∧ 0 < M' 1 0 := by
  rcases lt_or_gt_of_ne (c_ne_zero hn hM) with h | h
  · refine ⟨!![M 0 0, -M 0 1; -M 1 0, M 1 1],
      similar_iff.2 ⟨!![1, 0; 0, -1], Or.inr (by simp [det_fin_two]), ?_⟩, by simpa using h⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact ⟨M, similar_iff.2 ⟨1, by simp, by simp⟩, h⟩

theorem q_smul (M : Mat) (k : ℤ) (v : Fin 2 → ℤ) : q M (k • v) = k ^ 2 * q M v := by
  rw [q_eq, q_eq]; simp; ring

/-- A nonzero vector with the smallest value. -/
theorem exists_min {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat))
    (hc : 0 < M 1 0) : ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ ∀ w : Fin 2 → ℤ, w ≠ 0 → q M v ≤ q M w := by
  have hne : ({v : Fin 2 → ℤ | v ≠ 0}).Nonempty :=
    ⟨![1, 0], fun h => by simpa using congrFun h 0⟩
  obtain ⟨v, hv, hmin⟩ := WellFounded.has_min (measure fun v : Fin 2 → ℤ => (q M v).toNat).wf _ hne
  refine ⟨v, hv, fun w hw => ?_⟩
  have h : ¬ (q M w).toNat < (q M v).toNat := hmin w hw
  have := q_pos hn hM hc hw
  omega

/-- A vector with the smallest value is not a proper multiple, so it is the first vector of a basis
with determinant `1`. -/
theorem exists_basis {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat))
    (hc : 0 < M 1 0) {v : Fin 2 → ℤ} (hv : v ≠ 0)
    (hmin : ∀ w : Fin 2 → ℤ, w ≠ 0 → q M v ≤ q M w) :
    ∃ w : Fin 2 → ℤ, (cols v w).det = 1 := by
  obtain ⟨x', hx⟩ := Int.gcd_dvd_left (v 0) (v 1)
  obtain ⟨y', hy⟩ := Int.gcd_dvd_right (v 0) (v 1)
  set g : ℤ := (Int.gcd (v 0) (v 1) : ℤ) with hg
  have hvg : v = g • ![x', y'] := by
    ext i; fin_cases i
    · simpa using hx
    · simpa using hy
  have hv' : (![x', y'] : Fin 2 → ℤ) ≠ 0 := fun h => hv (by rw [hvg, h, smul_zero])
  have hpos := q_pos hn hM hc hv'
  have hle := hmin _ hv'
  have hg0 : 0 ≤ g := by positivity
  have hgne : g ≠ 0 := fun h => hv (by rw [hvg, h, zero_smul])
  have hg1 : g = 1 := by
    by_contra h
    have h2 : 2 ≤ g := by omega
    have he : q M v = g ^ 2 * q M ![x', y'] := by
      conv_lhs => rw [hvg]
      exact q_smul M g _
    nlinarith [mul_pos hpos (by nlinarith : 0 < g ^ 2 - 1)]
  have hb := Int.gcd_eq_gcd_ab (v 0) (v 1)
  rw [← hg, hg1] at hb
  refine ⟨![-Int.gcdB (v 0) (v 1), Int.gcdA (v 0) (v 1)], ?_⟩
  simp [cols, det_fin_two]
  linarith

/-- Step 4 for `M² = -n I` with any `n ≥ 1`: `M` is similar to a matrix `(r b; m -r)` with
`-m/2 ≤ r < m/2`, `1 ≤ m ≤ -b` and `r² + b m = -n`. -/
theorem reduction {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    ∃ r b m : ℤ, Similar M !![r, b; m, -r] ∧ 1 ≤ m ∧ -m ≤ 2 * r ∧ 2 * r < m ∧ m ≤ -b ∧
      r ^ 2 + b * m = -n := by
  obtain ⟨M₁, hs, hc⟩ := make_positive hn hM
  have hM₁ := square_of_similar hs hM
  obtain ⟨v, hv, hmin⟩ := exists_min hn hM₁ hc
  obtain ⟨w₀, hw₀⟩ := exists_basis hn hM₁ hc hv hmin
  have hmpos := q_pos hn hM₁ hc hv
  -- `M v = r₀ v + m w₀`, and `w₀` is replaced by `w = w₀ + k v`
  set m := q M₁ v with hm
  set r₀ := (cols (M₁ *ᵥ v) w₀).det with hr₀
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -m ≤ 2 * (r₀ - k * m) ∧ 2 * (r₀ - k * m) < m := by
    refine ⟨(2 * r₀ + m) / (2 * m), ?_, ?_⟩
    · have := Int.ediv_mul_le (2 * r₀ + m) (by omega : 2 * m ≠ 0)
      linarith
    · have := Int.lt_ediv_add_one_mul_self (2 * r₀ + m) (by omega : 0 < 2 * m)
      linarith
  set w := w₀ + k • v with hw
  have hdet : (cols v w).det = 1 := by
    rw [← hw₀]; simp [hw, cols, det_fin_two]; ring
  have hcol : M₁ *ᵥ v = (r₀ - k * m) • v + m • w := by
    have e : v 0 * w₀ 1 - w₀ 0 * v 1 = 1 := by simpa [cols, det_fin_two] using hw₀
    have key : M₁ *ᵥ v = r₀ • v + m • w₀ := by
      ext i
      fin_cases i <;> simp [hm, hr₀, q, cols, det_fin_two]
      · linear_combination (-(M₁ *ᵥ v) 0) * e
      · linear_combination (-(M₁ *ᵥ v) 1) * e
    rw [key, hw]; ext i; simp; ring
  -- the matrix in the basis `v, w`
  set S := cols v w with hS
  have hu : IsUnit S.det := by rw [hdet]; exact isUnit_one
  set N := S⁻¹ * M₁ * S with hN
  have hSN : S * N = M₁ * S := by rw [hN, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
  have hsim : Similar M₁ N := (similar_iff.2 ⟨S, Or.inl hdet, hSN⟩ : Similar N M₁).symm
  have hNsq := square_of_similar hsim hM₁
  obtain ⟨ht, hd⟩ := trace_det hn hNsq
  have hN0 : N *ᵥ ![1, 0] = ![r₀ - k * m, m] := by
    have h1 : S *ᵥ ![1, 0] = v := by
      ext i; fin_cases i <;> simp [hS, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : S *ᵥ ![r₀ - k * m, m] = M₁ *ᵥ v := by
      rw [hcol]
      ext i; fin_cases i <;> simp [hS, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hN, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h1, ← h2, mulVec_mulVec,
      nonsing_inv_mul _ hu, one_mulVec]
  have h00 : N 0 0 = r₀ - k * m := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hN0 0
  have h10 : N 1 0 = m := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hN0 1
  -- `-b = q_M(w) ≥ m`
  have hb : m ≤ -N 0 1 := by
    have h1 : S *ᵥ ![0, 1] = w := by
      ext i; fin_cases i <;> simp [hS, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw0 : w ≠ 0 := by
      intro h
      rw [hS, h] at hdet
      simp [cols, det_fin_two] at hdet
    have h2 := q_conj hSN ![0, 1]
    rw [h1, hdet, one_mul, q_eq N] at h2
    have h3 := hmin w hw0
    simp at h2
    linarith
  have hform : N = !![r₀ - k * m, N 0 1; m, -(r₀ - k * m)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, ht]
  refine ⟨r₀ - k * m, N 0 1, m, ?_, by omega, hk1, hk2, hb, ?_⟩
  · rw [← hform]; exact hs.trans hsim
  · rw [h00, h10] at hd; linarith

/-- The bound `3 m² ≤ 4 n`. -/
theorem bound {n r b m : ℤ} (hm : 1 ≤ m) (h1 : -m ≤ 2 * r) (h2 : 2 * r < m) (hb : m ≤ -b)
    (h : r ^ 2 + b * m = -n) : 3 * m ^ 2 ≤ 4 * n := by
  have h3 : m ^ 2 ≤ r ^ 2 + n := by nlinarith
  have h4 : 4 * r ^ 2 ≤ m ^ 2 := by nlinarith
  linarith

/-! ### Steps 3 and 4 for `n = 5` -/

/-- The first matrix with the square `-5 I`. -/
def A : Mat := !![0, -5; 1, 0]

/-- The second matrix with the square `-5 I`. -/
def B : Mat := !![-1, -3; 2, 1]

theorem A_sq : A * A = (-5 : ℤ) • (1 : Mat) := by decide

theorem B_sq : B * B = (-5 : ℤ) • (1 : Mat) := by decide

theorem q_A (v : Fin 2 → ℤ) : q A v = v 0 ^ 2 + 5 * v 1 ^ 2 := by
  rw [q_eq]; simp [A]

theorem q_B (v : Fin 2 → ℤ) : q B v = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 3 * v 1 ^ 2 := by
  rw [q_eq]; simp [B]

/-- `2 q_B = (2x + y)² + 5y²` is never `2`. -/
theorem q_B_ne_one (v : Fin 2 → ℤ) : q B v ≠ 1 := by
  intro h
  have h2 : (2 * v 0 + v 1) ^ 2 + 5 * v 1 ^ 2 = 2 := by rw [q_B] at h; linear_combination 2 * h
  have hy : v 1 = 0 := by
    by_contra hy
    have := Int.one_le_abs hy
    have h3 : 1 ≤ v 1 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (2 * v 0 + v 1)]
  rw [hy] at h2
  have h4 : 2 * v 0 ^ 2 = 1 := by linarith
  omega

/-- Step 3. `A` and `B` are not similar over `ℤ`. -/
theorem not_similar_A_B : ¬ Similar A B := by
  intro h
  obtain ⟨P, hP, h⟩ := similar_iff.1 h
  have hv := q_conj h ![1, 0]
  have h1 : q A ![1, 0] = 1 := by rw [q_A]; simp
  rw [h1, mul_one] at hv
  rcases hP with hP | hP
  · exact q_B_ne_one _ (hv.trans hP)
  · have hne : P *ᵥ ![1, 0] ≠ 0 := by
      intro h0
      rw [h0, hP, q_B] at hv
      simp at hv
    have := q_pos (n := 5) (by norm_num) B_sq (by decide) hne
    omega

/-- Step 4. Every `M` with `M² = -5 I` is similar to `A` or to `B`. -/
theorem similar_A_or_B {M : Mat} (hM : M * M = (-5 : ℤ) • (1 : Mat)) :
    Similar M A ∨ Similar M B := by
  obtain ⟨r, b, m, hs, hm, h1, h2, hb, h⟩ := reduction (n := 5) (by norm_num) hM
  have hbd := bound hm h1 h2 hb h
  have hm2 : m ≤ 2 := by nlinarith
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · obtain rfl : r = 0 := by omega
    obtain rfl : b = -5 := by linarith
    exact Or.inl hs
  · obtain rfl | rfl : r = -1 ∨ r = 0 := by omega
    · obtain rfl : b = -3 := by linarith
      exact Or.inr hs
    · omega

end Arche.Lessons.Next.N9Grid.MinusFive
