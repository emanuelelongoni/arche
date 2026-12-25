import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-! The algebraic elements of an extension form a field, proved with matrices.
The sum, the difference and the product of two algebraic elements are eigenvalues of
explicit matrices over the small field, indexed by the pairs `(i, j)`. -/

namespace Arche.Lessons.First.W7Extensions.AlgebraicMatrices

open Polynomial Matrix

section Ring
variable {R L : Type*} [CommRing R] [Field L] [Algebra R L] {m n : ℕ}

/-- The rows that describe multiplication by a root of the monic polynomial `f` of degree `m` on its
powers: `x * x ^ i` is the next power for `i < m - 1`, and `- ∑ f_k x ^ k` for `i = m - 1`. -/
def row (m : ℕ) (f : R[X]) (i k : Fin m) : R :=
  if i.val + 1 < m then (if k.val = i.val + 1 then 1 else 0) else -f.coeff k

theorem row_sum {f : R[X]} (hf : f.Monic) (hm : f.natDegree = m) {x : L} (hx : aeval x f = 0)
    (i : Fin m) : ∑ k, algebraMap R L (row m f i k) * x ^ k.val = x * x ^ i.val := by
  rw [← pow_succ']
  by_cases h : i.val + 1 < m
  · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin m)]
    · simp [row, h]
    · intro k _ hk
      have : k.val ≠ i.val + 1 := fun e => hk (Fin.ext e)
      simp [row, h, this]
    · simp
  · have him : i.val + 1 = m := by omega
    have lead : f.coeff m = 1 := by rw [← hm]; exact hf
    rw [aeval_eq_sum_range, hm, Finset.sum_range_succ, lead, one_smul,
      ← Fin.sum_univ_eq_sum_range (fun k => f.coeff k • x ^ k)] at hx
    rw [him, eq_neg_of_add_eq_zero_right hx, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [row, h, Algebra.smul_def]

/-- The column with the entries `a ^ i * b ^ j`. -/
def column (m n : ℕ) (a b : L) : Fin m × Fin n → L := fun p => a ^ p.1.val * b ^ p.2.val

/-- The matrix of multiplication by `a`: it changes `i` and leaves `j`. -/
def P (m n : ℕ) (f : R[X]) : Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  of fun p q => if q.2 = p.2 then row m f p.1 q.1 else 0

/-- The matrix of multiplication by `b`: it changes `j` and leaves `i`. -/
def Q (m n : ℕ) (g : R[X]) : Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  of fun p q => if q.1 = p.1 then row n g p.2 q.2 else 0

/-- Step 1. `a v = P v` and `b v = Q v`. -/
theorem step1 {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (hm : f.natDegree = m)
    (hn : g.natDegree = n) {a b : L} (ha : aeval a f = 0) (hb : aeval b g = 0) :
    (P m n f).map (algebraMap R L) *ᵥ column m n a b = a • column m n a b ∧
    (Q m n g).map (algebraMap R L) *ᵥ column m n a b = b • column m n a b := by
  constructor
  · funext ⟨i, j⟩
    have h := row_sum hf hm ha i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, P, column, map_apply, of_apply,
      apply_ite (algebraMap R L), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · funext ⟨i, j⟩
    have h := row_sum hg hn hb j
    simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, Q, column, map_apply, of_apply,
      apply_ite (algebraMap R L), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The eigenvalue argument: if `R v = c v` and an entry of `v` is `1`, then
`det (c I - R) v = adj (c I - R) (c I - R) v = 0`, so `c` is a root of `χ_R`. -/
theorem eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) {c : L} {v : ι → L}
    {i : ι} (hi : v i = 1) (h : A.map (algebraMap R L) *ᵥ v = c • v) :
    aeval c A.charpoly = 0 := by
  let M : Matrix ι ι L := scalar ι c - A.map (algebraMap R L)
  have kill : M *ᵥ v = 0 := by
    simp only [M, sub_mulVec, h]
    funext k
    simp [scalar_apply]
  have det_kill : M.det • v = 0 := by
    calc M.det • v = (M.adjugate * M) *ᵥ v := by
          rw [adjugate_mul, smul_mulVec, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, kill, mulVec_zero]
  have det_zero : M.det = 0 := by simpa [hi] using congrFun det_kill i
  rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
  exact det_zero

/-- Step 2. Each of `a + b`, `a - b`, `a b` is a root of a monic polynomial of degree `mn`
over the ring of the coefficients. -/
theorem step2 [Nontrivial R] {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (h1 : 1 ≤ f.natDegree)
    (h2 : 1 ≤ g.natDegree) {a b : L} (ha : aeval a f = 0) (hb : aeval b g = 0) {c : L}
    (hc : c = a + b ∨ c = a - b ∨ c = a * b) :
    ∃ p : R[X], p.Monic ∧ p.natDegree = f.natDegree * g.natDegree ∧ aeval c p = 0 := by
  obtain ⟨hP, hQ⟩ := step1 hf hg rfl rfl ha hb
  let φ := algebraMap R L
  let v := column f.natDegree g.natDegree a b
  let P' := P f.natDegree g.natDegree f
  let Q' := Q f.natDegree g.natDegree g
  change P'.map φ *ᵥ v = a • v at hP
  change Q'.map φ *ᵥ v = b • v at hQ
  have one : v (⟨0, h1⟩, ⟨0, h2⟩) = 1 := by simp [v, column]
  have key : ∃ A : Matrix (Fin f.natDegree × Fin g.natDegree) (Fin f.natDegree × Fin g.natDegree) R,
      A.map φ *ᵥ v = c • v := by
    rcases hc with rfl | rfl | rfl
    · refine ⟨P' + Q', ?_⟩
      rw [Matrix.map_add _ (map_add φ), add_mulVec, hP, hQ, add_smul]
    · refine ⟨P' - Q', ?_⟩
      rw [Matrix.map_sub _ (map_sub φ), sub_mulVec, hP, hQ, sub_smul]
    · refine ⟨Q' * P', ?_⟩
      rw [Matrix.map_mul, ← mulVec_mulVec, hP, mulVec_smul, hQ, smul_smul]
  obtain ⟨A, hA⟩ := key
  exact ⟨A.charpoly, A.charpoly_monic, by simp [charpoly_natDegree_eq_dim], eigenvalue A one hA⟩

end Ring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Dividing by the leading coefficients, step 2 applies to all nonconstant polynomials. -/
theorem step2_field {f g : K[X]} (h1 : 1 ≤ f.natDegree) (h2 : 1 ≤ g.natDegree) {a b : L}
    (ha : aeval a f = 0) (hb : aeval b g = 0) {c : L} (hc : c = a + b ∨ c = a - b ∨ c = a * b) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = f.natDegree * g.natDegree ∧ aeval c p = 0 := by
  have f0 : f ≠ 0 := ne_zero_of_natDegree_gt h1
  have g0 : g ≠ 0 := ne_zero_of_natDegree_gt h2
  have df := natDegree_mul_leadingCoeff_inv f f0
  have dg := natDegree_mul_leadingCoeff_inv g g0
  have := step2 (monic_mul_leadingCoeff_inv f0) (monic_mul_leadingCoeff_inv g0)
    (df.symm ▸ h1) (dg.symm ▸ h2) (a := a) (b := b) (by simp [ha]) (by simp [hb]) hc
  rwa [df, dg] at this

/-- Step 3, first half. The reversed polynomial vanishes at `b⁻¹`, is not `0` and not constant. -/
theorem reversed {g : K[X]} (h2 : 1 ≤ g.natDegree) {b : L} (b0 : b ≠ 0) (hb : aeval b g = 0) :
    1 ≤ g.reverse.natDegree ∧ g.reverse.natDegree ≤ g.natDegree ∧ aeval b⁻¹ g.reverse = 0 := by
  have g0 : g ≠ 0 := ne_zero_of_natDegree_gt h2
  -- divide the equation by `b ^ n`
  have root : aeval b⁻¹ g.reverse = 0 := by
    let u := Units.mk0 b b0
    let : Invertible b := u.invertible
    have h := eval₂_reverse_mul_pow (algebraMap K L) b g
    rw [← aeval_def, ← aeval_def, hb, invOf_eq_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ b0)
  refine ⟨?_, reverse_natDegree_le g, root⟩
  by_contra hlt
  have const : g.reverse = C (g.reverse.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  rw [const, aeval_C, map_eq_zero, coeff_zero_reverse, leadingCoeff_eq_zero] at root
  exact g0 root

/-- Step 3, second half, and step 2: part (a). -/
theorem partA {f g : K[X]} (h1 : 1 ≤ f.natDegree) (h2 : 1 ≤ g.natDegree) {a b : L}
    (ha : aeval a f = 0) (hb : aeval b g = 0) {c : L}
    (hc : c = a + b ∨ c = a - b ∨ c = a * b ∨ b ≠ 0 ∧ c = a / b) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ f.natDegree * g.natDegree ∧ aeval c p = 0 := by
  have direct (hc : c = a + b ∨ c = a - b ∨ c = a * b) :
      ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ f.natDegree * g.natDegree ∧ aeval c p = 0 := by
    obtain ⟨p, mp, dp, hp⟩ := step2_field h1 h2 ha hb hc
    exact ⟨p, mp.ne_zero, dp.le, hp⟩
  rcases hc with h | h | h | ⟨b0, rfl⟩
  · exact direct (.inl h)
  · exact direct (.inr (.inl h))
  · exact direct (.inr (.inr h))
  · obtain ⟨r1, r2, r3⟩ := reversed h2 b0 hb
    obtain ⟨p, mp, dp, hp⟩ :=
      step2_field h1 r1 ha r3 (c := a / b) (.inr (.inr (div_eq_mul_inv a b)))
    exact ⟨p, mp.ne_zero, dp.trans_le (Nat.mul_le_mul_left _ r2), hp⟩

/-- A nonzero polynomial with a root is not constant. -/
theorem nonconstant {a : L} {f : K[X]} (hf : f ≠ 0) (ha : aeval a f = 0) : 1 ≤ f.natDegree :=
  natDegree_pos_of_aeval_root hf ha fun _ hx => (map_eq_zero (algebraMap K L)).mp hx

/-- Step 4, part (b): closure under the operations by steps 2 and 3, and `X - c` for `c` in `K`. -/
def field (K L : Type*) [Field K] [Field L] [Algebra K L] : IntermediateField K L where
  carrier := {c | ∃ p : K[X], p ≠ 0 ∧ aeval c p = 0}
  algebraMap_mem' c := ⟨X - C c, X_sub_C_ne_zero c, by simp⟩
  add_mem' := by
    rintro a b ⟨f, f0, ha⟩ ⟨g, g0, hb⟩
    obtain ⟨p, mp, -, hp⟩ :=
      step2_field (nonconstant f0 ha) (nonconstant g0 hb) ha hb (.inl rfl)
    exact ⟨p, mp.ne_zero, hp⟩
  mul_mem' := by
    rintro a b ⟨f, f0, ha⟩ ⟨g, g0, hb⟩
    obtain ⟨p, mp, -, hp⟩ :=
      step2_field (nonconstant f0 ha) (nonconstant g0 hb) ha hb (.inr (.inr rfl))
    exact ⟨p, mp.ne_zero, hp⟩
  inv_mem' := by
    rintro b ⟨g, g0, hb⟩
    rcases eq_or_ne b 0 with rfl | b0
    · exact ⟨X, X_ne_zero, by simp⟩
    obtain ⟨r1, -, r3⟩ := reversed (nonconstant g0 hb) b0 hb
    exact ⟨g.reverse, ne_zero_of_natDegree_gt r1, r3⟩

/-- fld.extensions.algebraic-elements.proof-by-matrices -/
theorem byMatrices (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (∀ (a b : L) (f g : K[X]), 1 ≤ f.natDegree → 1 ≤ g.natDegree →
      aeval a f = 0 → aeval b g = 0 →
      ∀ c : L, (c = a + b ∨ c = a - b ∨ c = a * b ∨ b ≠ 0 ∧ c = a / b) →
        ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ f.natDegree * g.natDegree ∧ aeval c p = 0) ∧
    (∃ F : IntermediateField K L, ∀ c : L, c ∈ F ↔ ∃ p : K[X], p ≠ 0 ∧ aeval c p = 0) ∧
    -- the remark on integer coefficients
    (∀ (a b : L) (f g : ℤ[X]), f.Monic → g.Monic → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
      aeval a f = 0 → aeval b g = 0 → ∀ c : L, (c = a + b ∨ c = a - b ∨ c = a * b) →
        ∃ p : ℤ[X], p.Monic ∧ p.natDegree = f.natDegree * g.natDegree ∧ aeval c p = 0) :=
  ⟨fun _ _ _ _ hf hg ha hb _ hc => partA hf hg ha hb hc, ⟨field K L, fun _ => Iff.rfl⟩,
    fun _ _ _ _ mf mg hf hg ha hb _ hc => step2 mf mg hf hg ha hb hc⟩

end Arche.Lessons.First.W7Extensions.AlgebraicMatrices
