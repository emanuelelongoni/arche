import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootsThatAdd.Claim2

open Matrix Polynomial
open scoped Kronecker

/-!
Certificate for the claim `m2` of `dev.lin.tensors.side.roots-that-add`: sums and products of
algebraic numbers, with the matrices of the page.
-/

/-- The matrix of the note. It sends `(x₀, …, xₙ₋₁)` to
`(x₁, …, xₙ₋₁, -p₀ x₀ - … - pₙ₋₁ xₙ₋₁)`. -/
def noteMatrix (n : ℕ) (p : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if (i : ℕ) + 1 = n then -p j else if (j : ℕ) = i + 1 then 1 else 0

/-- The list `(1, a, …, aⁿ⁻¹)`. -/
def powers (n : ℕ) (a : ℂ) : Fin n → ℂ := fun i => a ^ (i : ℕ)

/-- A rational matrix, read as a complex one. -/
noncomputable def cx {ι : Type*} (N : Matrix ι ι ℚ) : Matrix ι ι ℂ := N.map (algebraMap ℚ ℂ)

/-- What the matrix of the note does to a list: all entries but the last. -/
theorem noteMatrix_mulVec_of_lt {n : ℕ} (p : Fin n → ℚ) (x : Fin n → ℂ) (i : Fin n)
    (h : (i : ℕ) + 1 < n) : (cx (noteMatrix n p) *ᵥ x) i = x ⟨i + 1, h⟩ := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨i + 1, h⟩]
  · simp [cx, noteMatrix, h.ne]
  · intro j _ hj
    have : (j : ℕ) ≠ i + 1 := fun e => hj (Fin.ext e)
    simp [cx, noteMatrix, h.ne, this]
  · simp

/-- What the matrix of the note does to a list: the last entry. -/
theorem noteMatrix_mulVec_of_eq {n : ℕ} (p : Fin n → ℚ) (x : Fin n → ℂ) (i : Fin n)
    (h : (i : ℕ) + 1 = n) : (cx (noteMatrix n p) *ᵥ x) i = -∑ j, (p j : ℂ) * x j := by
  simp [mulVec, dotProduct, cx, noteMatrix, h]

/-- If `a` satisfies the equation, the matrix of the note multiplies `(1, a, …, aⁿ⁻¹)` by `a`. -/
theorem noteMatrix_powers {n : ℕ} (p : Fin n → ℚ) (a : ℂ)
    (ha : a ^ n + ∑ j : Fin n, (p j : ℂ) * a ^ (j : ℕ) = 0) :
    cx (noteMatrix n p) *ᵥ powers n a = a • powers n a := by
  ext i
  rcases (Nat.succ_le_of_lt i.2).lt_or_eq with h | h
  · rw [noteMatrix_mulVec_of_lt p _ i h]
    simp [powers, pow_succ']
  · have h : (i : ℕ) + 1 = n := h
    rw [noteMatrix_mulVec_of_eq p _ i h]
    have : a * a ^ (i : ℕ) = a ^ n := by rw [← pow_succ', h]
    simp only [powers, Pi.smul_apply, smul_eq_mul, this]
    linear_combination -ha

/-- The list `(1, a, …, aⁿ⁻¹)` is not 0. -/
theorem powers_ne_zero {n : ℕ} (hn : 1 ≤ n) (a : ℂ) : powers n a ≠ 0 := fun h => by
  simpa [powers] using congrFun h ⟨0, hn⟩

/-- The products `xᵢ yⱼ`: the coordinates of `x ⊗ y`. -/
def pairs {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) : Fin m × Fin n → ℂ := fun k => x k.1 * y k.2

/-- If `x` and `y` are not 0, then `x ⊗ y` is not 0. -/
theorem pairs_ne_zero {m n : ℕ} {x : Fin m → ℂ} {y : Fin n → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pairs x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact fun h => mul_ne_zero hi hj (congrFun h (i, j))

/-- `(S ⊗ T)(x ⊗ y) = Sx ⊗ Ty`, in coordinates. -/
theorem kronecker_mulVec_pairs {m n : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ) (x : Fin m → ℂ) (y : Fin n → ℂ) :
    (S ⊗ₖ T) *ᵥ pairs x y = pairs (S *ᵥ x) (T *ᵥ y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, pairs, Fintype.sum_prod_type, kroneckerMap_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- An eigenvalue of a rational matrix, complex or not, is a root of the characteristic polynomial,
which has rational coefficients. -/
theorem aeval_charpoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℚ) {l : ℂ}
    {v : ι → ℂ} (hv : v ≠ 0) (h : cx N *ᵥ v = l • v) : aeval l N.charpoly = 0 := by
  rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
  refine exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  change (scalar ι l - cx N) *ᵥ v = 0
  rw [sub_mulVec, h, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_self]

/-- The rational matrix `A ⊗ 1 + 1 ⊗ B`. -/
def sumMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℚ :=
  A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℚ) + (1 : Matrix (Fin m) (Fin m) ℚ) ⊗ₖ B

/-- `x ⊗ y` is an eigenvector of `A ⊗ 1 + 1 ⊗ B` for the sum of the eigenvalues. -/
theorem sumMatrix_mulVec {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {B : Matrix (Fin n) (Fin n) ℚ}
    {a b : ℂ} {x : Fin m → ℂ} {y : Fin n → ℂ} (hx : cx A *ᵥ x = a • x) (hy : cx B *ᵥ y = b • y) :
    cx (sumMatrix A B) *ᵥ pairs x y = (a + b) • pairs x y := by
  have h : cx (sumMatrix A B) = cx A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ cx B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [cx, sumMatrix, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  rw [h, add_mulVec, kronecker_mulVec_pairs, kronecker_mulVec_pairs, hx, hy, one_mulVec, one_mulVec]
  ext k
  simp only [pairs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `x ⊗ y` is an eigenvector of `A ⊗ B` for the product of the eigenvalues. -/
theorem kronecker_mulVec {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {B : Matrix (Fin n) (Fin n) ℚ}
    {a b : ℂ} {x : Fin m → ℂ} {y : Fin n → ℂ} (hx : cx A *ᵥ x = a • x) (hy : cx B *ᵥ y = b • y) :
    cx (A ⊗ₖ B) *ᵥ pairs x y = (a * b) • pairs x y := by
  have h : cx (A ⊗ₖ B) = cx A ⊗ₖ cx B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [cx]
  rw [h, kronecker_mulVec_pairs, hx, hy]
  ext k
  simp only [pairs, Pi.smul_apply, smul_eq_mul]
  ring

/-- A root of a monic polynomial satisfies the equation that the matrix of the note needs. -/
theorem equation_of_root {p : ℚ[X]} (hp : p.Monic) {a : ℂ} (ha : aeval a p = 0) :
    a ^ p.natDegree + ∑ j : Fin p.natDegree, (p.coeff j : ℂ) * a ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (p.coeff j : ℂ) * a ^ j), ← ha, aeval_eq_sum_range,
    Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm]
  simp [Algebra.smul_def]

/-- The claim `m2`. -/
theorem certificate :
    -- the matrix of the note: what it does to a list, and that it multiplies `(1, a, …)` by `a`
    (∀ (n : ℕ) (p : Fin n → ℚ) (x : Fin n → ℂ) (i : Fin n),
      (∀ h : (i : ℕ) + 1 < n, (cx (noteMatrix n p) *ᵥ x) i = x ⟨i + 1, h⟩) ∧
      ((i : ℕ) + 1 = n → (cx (noteMatrix n p) *ᵥ x) i = -∑ j, (p j : ℂ) * x j)) ∧
    (∀ (n : ℕ) (p : Fin n → ℚ) (a : ℂ), 1 ≤ n →
      a ^ n + ∑ j : Fin n, (p j : ℂ) * a ^ (j : ℕ) = 0 →
      cx (noteMatrix n p) *ᵥ powers n a = a • powers n a ∧ powers n a ≠ 0) ∧
    -- eigenvalues of rational matrices of sizes `m`, `n` give roots of characteristic polynomials
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (a b : ℂ)
      (x : Fin m → ℂ) (y : Fin n → ℂ), x ≠ 0 → y ≠ 0 → cx A *ᵥ x = a • x → cx B *ᵥ y = b • y →
      aeval (a + b) (sumMatrix A B).charpoly = 0 ∧ aeval (a * b) (A ⊗ₖ B).charpoly = 0) ∧
    -- sums and products of roots of monic rational polynomials of degrees `m, n ≥ 1`
    (∀ (m n : ℕ) (p q : ℚ[X]) (a b : ℂ), 1 ≤ m → 1 ≤ n → p.Monic → q.Monic →
      p.natDegree = m → q.natDegree = n → aeval a p = 0 → aeval b q = 0 →
      (∃ r : ℚ[X], r.Monic ∧ r.natDegree = m * n ∧ aeval (a + b) r = 0) ∧
      (∃ r : ℚ[X], r.Monic ∧ r.natDegree = m * n ∧ aeval (a * b) r = 0)) := by
  have key (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (a b : ℂ)
      (x : Fin m → ℂ) (y : Fin n → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hA : cx A *ᵥ x = a • x)
      (hB : cx B *ᵥ y = b • y) :
      aeval (a + b) (sumMatrix A B).charpoly = 0 ∧ aeval (a * b) (A ⊗ₖ B).charpoly = 0 :=
    ⟨aeval_charpoly_eq_zero _ (pairs_ne_zero hx hy) (sumMatrix_mulVec hA hB),
      aeval_charpoly_eq_zero _ (pairs_ne_zero hx hy) (kronecker_mulVec hA hB)⟩
  refine ⟨fun n p x i => ⟨noteMatrix_mulVec_of_lt p x i, noteMatrix_mulVec_of_eq p x i⟩,
    fun n p a hn ha => ⟨noteMatrix_powers p a ha, powers_ne_zero hn a⟩, key, ?_⟩
  rintro m n p q a b hm hn hp hq rfl rfl ha hb
  obtain ⟨h1, h2⟩ := key _ _ _ _ a b _ _ (powers_ne_zero hm a) (powers_ne_zero hn b)
    (noteMatrix_powers _ a (equation_of_root hp ha)) (noteMatrix_powers _ b (equation_of_root hq hb))
  exact ⟨⟨_, charpoly_monic _, by simp [charpoly_natDegree_eq_dim], h1⟩,
    ⟨_, charpoly_monic _, by simp [charpoly_natDegree_eq_dim], h2⟩⟩

end Arche.Developments.RootsThatAdd.Claim2
