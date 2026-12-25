import Arche.Lessons.Linear.LDU
import Arche.Lessons.Linear.Pivots

/-! The leading principal minors decide whether an invertible matrix has an LU factorisation.
Indices in the lesson start at one, here they start at zero. So the pivot `U k k` below is the
lesson's `u` with both indices `k + 1`. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.LUMinors

open Matrix Arche.Pivots Arche.Lessons.Linear.LDU

variable {K : Type*} [Field K] {n : ℕ}

/-- The block in the first `k` rows and the first `k` columns. -/
def block (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) K :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- The leading principal minor `Δ k`. -/
def minor (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) : K := (block A k hk).det

/-- The convention `Δ 0 = 1` holds by itself. -/
theorem minor_zero (A : Matrix (Fin n) (Fin n) K) : minor A 0 (Nat.zero_le n) = 1 :=
  det_fin_zero

lemma unitLower {A L U : Matrix (Fin n) (Fin n) K} (h : LU A L U) : UnitLower L :=
  ⟨fun _ _ a => h.1 a, h.2.1⟩

/-- Step 1, entries: only the terms with `l ≤ i ≤ k` survive, so `B_k = M_k C_k`. -/
lemma block_mul {M : Matrix (Fin n) (Fin n) K} (m : UnitLower M) (C : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (hk : k ≤ n) : block (M * C) k hk = block M k hk * block C k hk := by
  ext i j
  simp only [block, submatrix_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk) _ _ ?_ fun _ => rfl
  intro l out
  have big : k ≤ l.val := by
    by_contra! small
    exact out ⟨⟨l, small⟩, rfl⟩
  rw [m.1 _ l (by change i.val < l.val; omega), zero_mul]

/-- Step 1: a unit lower triangular factor on the left keeps every leading principal minor. -/
lemma minor_mul {M : Matrix (Fin n) (Fin n) K} (m : UnitLower M) (C : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (hk : k ≤ n) : minor (M * C) k hk = minor C k hk := by
  have one : (block M k hk).det = 1 := by
    have low : (block M k hk).IsLowerTriangular := fun i j (h : i < j) => m.1 _ _ h
    rw [det_of_isLowerTriangular _ low]
    exact Finset.prod_eq_one fun i _ => m.2 _
  rw [minor, block_mul m, det_mul, one, one_mul, minor]

/-- Step 2: the minors of `A = LU` are the products of the first diagonal entries of `U`. -/
lemma minor_prod {A L U : Matrix (Fin n) (Fin n) K} (h : LU A L U) (k : ℕ) (hk : k ≤ n) :
    minor A k hk = ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  have upper : (block U k hk).IsUpperTriangular := fun i j (a : j < i) => h.2.2.1 a
  rw [← h.2.2.2, minor_mul (unitLower h), minor, det_of_isUpperTriangular upper]
  rfl

/-- Step 2: a factorisation of an invertible matrix has no zero on the diagonal of `U`, no minor is
zero, and each pivot is a quotient of two minors. -/
lemma forced {A L U : Matrix (Fin n) (Fin n) K} (a : IsUnit A) (h : LU A L U) :
    (∀ i, U i i ≠ 0) ∧ (∀ k hk, minor A k hk ≠ 0) ∧
    ∀ k : Fin n, U k k = minor A (k + 1) k.isLt / minor A k k.isLt.le := by
  have full : minor A n le_rfl ≠ 0 := ((isUnit_iff_isUnit_det A).mp a).ne_zero
  have pivots : ∀ i, U i i ≠ 0 := by
    rw [minor_prod h] at full
    exact fun i => Finset.prod_ne_zero_iff.mp full i (Finset.mem_univ i)
  have minors : ∀ k hk, minor A k hk ≠ 0 := by
    intro k hk
    rw [minor_prod h]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pivots _
  refine ⟨pivots, minors, fun k => ?_⟩
  rw [eq_div_iff (minors _ _), minor_prod h, minor_prod h, Fin.prod_univ_castSucc, mul_comm]
  rfl

/-- Only zeros below the diagonal in the first `j` columns. -/
def Cleared (B : Matrix (Fin n) (Fin n) K) (j : ℕ) : Prop :=
  ∀ i c : Fin n, c.val < j → c < i → B i c = 0

/-- Step 3, one column: subtract `B i p / B p p` times row `p` from each lower row `i`. -/
lemma clearColumn (B : Matrix (Fin n) (Fin n) K) (p : Fin n) (c : Cleared B p) (nz : B p p ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin n) K, UnitLower M ∧ Cleared (M * B) (p + 1) := by
  let q : Fin n → K := fun i => if p < i then B i p / B p p else 0
  let M : Matrix (Fin n) (Fin n) K := 1 - vecMulVec q (Pi.single p 1)
  have entry (i j : Fin n) : (M * B) i j = B i j - q i * B p j := by
    simp [M, sub_mul, vecMulVec_mul, vecMulVec_apply]
  refine ⟨M, ⟨fun i j h => ?_, fun i => ?_⟩, fun i j hj h => ?_⟩
  · by_cases e : j = p
    · subst e
      simp [M, q, vecMulVec_apply, h.ne, h.not_gt]
    · simp [M, vecMulVec_apply, h.ne, e]
  · by_cases e : i = p
    · subst e
      simp [M, q, vecMulVec_apply]
    · simp [M, vecMulVec_apply, e]
  · rw [entry]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e | old
    · obtain rfl : j = p := Fin.ext e
      simp only [q, ite_eq_left h]
      rw [div_mul_cancel₀ _ nz, sub_self]
    · rw [c i j old h, c p j old old, mul_zero, sub_zero]

/-- Step 3: clear one column after another. -/
lemma clear {A : Matrix (Fin n) (Fin n) K} (m : ∀ k hk, 1 ≤ k → minor A k hk ≠ 0) (j : ℕ)
    (hj : j + 1 ≤ n) : ∃ M : Matrix (Fin n) (Fin n) K, UnitLower M ∧ Cleared (M * A) j := by
  induction j with
  | zero => exact ⟨1, ⟨fun i j h => by simp [h.ne], by simp⟩, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨M, low, c⟩ := ih (by omega)
    have hj' : j + 1 ≤ n := by omega
    let p : Fin n := ⟨j, hj'⟩
    -- The next block is upper triangular and its determinant is the next minor.
    have upper : (block (M * A) (j + 1) hj').IsUpperTriangular := fun i l (h : l < i) =>
      c _ _ (by change l.val < j; have := i.isLt; have : l.val < i.val := h; omega) h
    have value := minor_mul low A (j + 1) hj'
    rw [minor, det_of_isUpperTriangular upper] at value
    have pivot : (M * A) p p ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (value ▸ m (j + 1) hj' (by omega)) (Fin.last j) (Finset.mem_univ _)
    obtain ⟨M', low', c'⟩ := clearColumn (M * A) p c pivot
    exact ⟨M' * M, (unitTriangular K n).1 _ _ low' low, by rw [mul_assoc]; exact c'⟩

/-- Step 4: collect the operations in `M`, and put `U = MA` and `L = M⁻¹`. -/
lemma factors {A : Matrix (Fin n) (Fin n) K} (hn : 1 ≤ n)
    (m : ∀ k hk, 1 ≤ k → minor A k hk ≠ 0) : ∃ L U, LU A L U := by
  obtain ⟨M, low, c⟩ := clear m (n - 1) (by omega)
  obtain ⟨L, l, _, lm⟩ := (unitTriangular K n).2.1 M low
  refine ⟨L, M * A, fun i j h => l.1 i j h, l.2, fun i j (h : j < i) => c i j ?_ h, ?_⟩
  · have : j.val < i.val := h
    omega
  · rw [← mul_assoc, lm, one_mul]

/-- Step 5: take the diagonal out of `U`. -/
lemma toLDU {A L U : Matrix (Fin n) (Fin n) K} (a : IsUnit A) (h : LU A L U) :
    let U' := diagonal (fun i => (U i i)⁻¹) * U
    LDU A L (fun i => U i i) U' ∧ diagonal (fun i => U i i) * U' = U := by
  intro U'
  have nz := (forced a h).1
  have back : diagonal (fun i => U i i) * U' = U := by
    ext i j
    simp only [U', diagonal_mul]
    exact mul_inv_cancel_left₀ (nz i) _
  refine ⟨⟨unitLower h, ⟨fun i j b => ?_, fun i => ?_⟩, ?_⟩, back⟩
  · simp only [U', diagonal_mul]
    rw [h.2.2.1 b, mul_zero]
  · simp only [U', diagonal_mul]
    exact inv_mul_cancel₀ (nz i)
  · rw [mul_assoc, back, h.2.2.2]

/-- Step 5: `L`, `D` and `U'` are determined, and with them `U`. -/
lemma unique {A L U L' U' : Matrix (Fin n) (Fin n) K} (a : IsUnit A) (h : LU A L U)
    (g : LU A L' U') : L = L' ∧ U = U' := by
  obtain ⟨f, u⟩ := toLDU a h
  obtain ⟨f', u'⟩ := toLDU a g
  obtain ⟨l, d, v⟩ := ldu_unique a f f'
  exact ⟨l, by rw [← u, ← u', v, d]⟩

/-- lin.pivot.lu-minors.proof — for an invertible matrix of size `n ≥ 1` over a field:
(a) an LU factorisation exists if and only if `Δ 1, …, Δ n` are nonzero;
(b) its factors are determined, and the pivots are the quotients of successive minors. -/
theorem lu_minors (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K} (a : IsUnit A) :
    ((∃ L U, LU A L U) ↔ ∀ k hk, 1 ≤ k → minor A k hk ≠ 0) ∧
    (∀ L U, LU A L U →
      (∀ L' U', LU A L' U' → L = L' ∧ U = U') ∧
      ∀ k : Fin n, U k k = minor A (k + 1) k.isLt / minor A k k.isLt.le) :=
  ⟨⟨fun ⟨_, _, h⟩ k hk _ => (forced a h).2.1 k hk, factors hn⟩,
    fun _ _ h => ⟨fun _ _ => unique a h, (forced a h).2.2⟩⟩

end Arche.Lessons.Linear.LUMinors
