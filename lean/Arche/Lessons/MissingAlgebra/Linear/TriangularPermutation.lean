import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace Arche.Lessons.MissingAlgebra.Linear.TriangularPermutation
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Upper triangular. -/
def Upper (U : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, j < i → U i j = 0
/-- Lower triangular. -/
def Lower (L : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, i < j → L i j = 0
/-- Ones on the diagonal. -/
def Ones (L : Matrix (Fin n) (Fin n) K) : Prop := ∀ i, L i i = 1

lemma upper_mul {A B : Matrix (Fin n) (Fin n) K} (a : Upper A) (b : Upper B) : Upper (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with l | l
  · rw [a i k l, zero_mul]
  · rw [b k j (h.trans_le l), mul_zero]

lemma upper_mul_diag {A B : Matrix (Fin n) (Fin n) K} (a : Upper A) (b : Upper B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ ne => ?_) (by simp)
  rcases ne.lt_or_gt with l | l
  · rw [a i k l, zero_mul]
  · rw [b k i l, mul_zero]

lemma upper_inv {A : Matrix (Fin n) (Fin n) K} (a : Upper A) (u : IsUnit A) : Upper A⁻¹ := by
  have : Invertible A := u.invertible
  have h : BlockTriangular A id := fun i j h => a i j h
  exact fun i j l => (blockTriangular_inv_of_blockTriangular h) l

lemma upper_unit {A : Matrix (Fin n) (Fin n) K} (a : Upper A) (o : ∀ i, A i i ≠ 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular (fun i j h => a i j h), isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => o i

lemma lower_mul {A B : Matrix (Fin n) (Fin n) K} (a : Lower A) (b : Lower B) : Lower (A * B) := by
  intro i j h
  have := upper_mul (A := Bᵀ) (B := Aᵀ) (fun i j h => b j i h) (fun i j h => a j i h) j i h
  rwa [← Matrix.transpose_mul] at this

lemma ones_mul_lower {A B : Matrix (Fin n) (Fin n) K} (a : Lower A) (b : Lower B)
    (oa : Ones A) (ob : Ones B) : Ones (A * B) := by
  intro i
  have := upper_mul_diag (A := Bᵀ) (B := Aᵀ) (fun i j h => b j i h) (fun i j h => a j i h) i
  rw [← Matrix.transpose_mul] at this
  simpa [oa i, ob i] using this

lemma ones_mul_upper {A B : Matrix (Fin n) (Fin n) K} (a : Upper A) (b : Upper B)
    (oa : Ones A) (ob : Ones B) : Ones (A * B) := by
  intro i; rw [upper_mul_diag a b, oa, ob, one_mul]

lemma lower_unit {A : Matrix (Fin n) (Fin n) K} (a : Lower A) (o : Ones A) : IsUnit A := by
  rw [← Matrix.isUnit_transpose]
  exact upper_unit (A := Aᵀ) (fun i j h => a j i h) fun i => by simp [o i]

lemma lower_inv {A : Matrix (Fin n) (Fin n) K} (a : Lower A) (o : Ones A) :
    Lower A⁻¹ ∧ Ones A⁻¹ := by
  have u := lower_unit a o
  have h : Lower A⁻¹ := by
    have := upper_inv (A := Aᵀ) (fun i j h => a j i h) ((Matrix.isUnit_transpose _).mpr u)
    intro i j l
    have e := this j i l
    rwa [← Matrix.transpose_nonsing_inv] at e
  refine ⟨h, fun i => ?_⟩
  have e := upper_mul_diag (A := (A⁻¹)ᵀ) (B := Aᵀ) (fun i j l => h j i l) (fun i j l => a j i l) i
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp u)] at e
  simpa [o i] using e.symm

/-- The large matrix with the entry `x` at the crossing of row `r` and column `c`, zeros in the rest
of that row and column, and `A` in the other places. -/
def bord (r c : Fin (n + 1)) (x : K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.insertNth (α := fun _ => Fin (n + 1) → K) r (Fin.insertNth (α := fun _ => K) c x 0)
    fun i => Fin.insertNth (α := fun _ => K) c 0 (A i))

section Bord
variable (r c : Fin (n + 1)) (x : K) (A : Matrix (Fin n) (Fin n) K)
@[simp] lemma bord_cross : bord r c x A r c = x := by simp [bord]
@[simp] lemma bord_row (j) : bord r c x A r (c.succAbove j) = 0 := by simp [bord]
@[simp] lemma bord_col (i) : bord r c x A (r.succAbove i) c = 0 := by simp [bord]
@[simp] lemma bord_rest (i j) : bord r c x A (r.succAbove i) (c.succAbove j) = A i j := by
  simp [bord]

lemma bord_ext {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : M r c = x)
    (hr : ∀ j, M r (c.succAbove j) = 0) (hc : ∀ i, M (r.succAbove i) c = 0)
    (rest : ∀ i j, M (r.succAbove i) (c.succAbove j) = A i j) : M = bord r c x A := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove c j with rfl | ⟨j, rfl⟩ <;> simp [h, hr, hc, rest]

lemma bord_mul (s : Fin (n + 1)) (y : K) (B : Matrix (Fin n) (Fin n) K) :
    bord r c x A * bord c s y B = bord r s (x * y) (A * B) := by
  apply bord_ext <;> intros <;> simp [Matrix.mul_apply, Fin.sum_univ_succAbove _ c]

/-- Moves of the small matrix are moves of the same kind of the large one, since the order of the
remaining rows and columns is kept. -/
lemma bord_lower (a : Lower A) (o : Ones A) : Lower (bord r r 1 A) ∧ Ones (bord r r 1 A) := by
  constructor
  · intro i j h
    rcases Fin.eq_self_or_eq_succAbove r i with e | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove r j with e' | ⟨j, rfl⟩
    · exact absurd (e.trans e'.symm) h.ne
    · rw [e]; simp
    · rw [e']; simp
    · rw [bord_rest]; exact a _ _ (Fin.succAbove_lt_succAbove_iff.mp h)
  · intro i
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨i, rfl⟩ <;> simp [o _]

lemma bord_upper (a : Upper A) (o : Ones A) : Upper (bord r r 1 A) ∧ Ones (bord r r 1 A) := by
  have h := bord_lower r Aᵀ (fun i j h => a j i h) o
  have e : bord r r 1 Aᵀ = (bord r r 1 A)ᵀ := by
    symm; apply bord_ext <;> intros <;> simp
  rw [e] at h
  exact ⟨fun i j l => h.1 j i l, h.2⟩

lemma bord_unit (u : IsUnit (bord r c x A)) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit] at u ⊢
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero] at u ⊢
  intro v hv
  have h := u (Fin.insertNth (α := fun _ => K) c 0 v) (by
    ext i
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨i, rfl⟩
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ c]
    · have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ c] using this)
  ext j
  simpa using congrFun h (c.succAbove j)
end Bord

/-- Step 1. Moves of the two kinds clear the first column and some row `r` except for their
crossing. -/
lemma clear (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (u : IsUnit M) :
    ∃ (L U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (r : Fin (n + 1)) (x : K)
      (A : Matrix (Fin n) (Fin n) K), Lower L ∧ Ones L ∧ Upper U ∧ Ones U ∧ x ≠ 0 ∧
      L * M * U = bord r 0 x A := by
  -- The first column is not zero.
  have ne : ∃ i, M i 0 ≠ 0 := by
    by_contra! h
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr u
    have := @inj (Pi.single 0 1) 0 (by ext i; simp [h i])
    simpa using congrFun this 0
  -- Take the smallest index `r` of a nonzero entry.
  obtain ⟨r, hr, small⟩ := wellFounded_lt.has_min {i | M i 0 ≠ 0} ne
  have small' (i) (h : i < r) : M i 0 = 0 := by
    by_contra ne; exact small i ne h
  change M r 0 ≠ 0 at hr
  -- Subtract multiples of row `r` from the lower rows, then multiples of the first column.
  let c : Fin (n + 1) → K := fun i => if i = r then 0 else M i 0 / M r 0
  let e : Fin (n + 1) → K := fun j => if j = 0 then 0 else M r j / M r 0
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 1 - vecMulVec c (Pi.single r 1)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 1 - vecMulVec (Pi.single 0 1) e
  have left (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j) : (L * B) i j = B i j - c i * B r j := by
    simp [L, sub_mul, vecMulVec_mul, vecMulVec_apply]
  have right (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j) : (B * U) i j = B i j - B i 0 * e j := by
    simp [U, mul_sub, mul_vecMulVec, vecMulVec_apply]
  have value (i j) : (L * M * U) i j =
      (M i j - c i * M r j) - (M i 0 - c i * M r 0) * e j := by rw [right, left, left]
  have cr : c r = 0 := by simp [c]
  have e0 : e 0 = 0 := by simp [e]
  refine ⟨L, U, r, M r 0, (L * M * U).submatrix r.succAbove (Fin.succAbove 0), ?_, ?_, ?_, ?_, hr, ?_⟩
  · intro i j h
    have : c i * (Pi.single r 1 : Fin (n + 1) → K) j = 0 := by
      by_cases hj : j = r
      · subst hj; simp [c, h.ne, small' i h]
      · simp [hj]
    simp [L, vecMulVec_apply, h.ne, this]
  · intro i
    by_cases h : i = r
    · subst h; simp [L, vecMulVec_apply, cr]
    · simp [L, vecMulVec_apply, h]
  · intro i j h
    have : i ≠ 0 := (Fin.zero_le j).trans_lt h |>.ne'
    simp [U, vecMulVec_apply, h.ne', this]
  · intro i
    by_cases h : i = 0
    · subst h; simp [U, vecMulVec_apply, e0]
    · simp [U, vecMulVec_apply, h]
  · apply bord_ext
    · rw [value, cr, e0]; ring
    · intro j
      have : e ((0 : Fin (n + 1)).succAbove j) = M r ((0 : Fin (n + 1)).succAbove j) / M r 0 := by
        simp [e]
      rw [value, cr, this]; field_simp; ring
    · intro i
      have : c (r.succAbove i) = M (r.succAbove i) 0 / M r 0 := by simp [c, Fin.succAbove_ne]
      rw [value, e0, this]; field_simp; ring
    · intro i j; rfl

/-- Step 2, the rounds: moves lead to a permutation matrix times an invertible diagonal matrix. -/
lemma reduce (n : ℕ) : ∀ M : Matrix (Fin n) (Fin n) K, IsUnit M →
    ∃ (L U : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (d : Fin n → K),
      Lower L ∧ Ones L ∧ Upper U ∧ Ones U ∧ (∀ i, d i ≠ 0) ∧
      L * M * U = σ.permMatrix K * diagonal d := by
  induction n with
  | zero =>
    intro M _
    exact ⟨1, 1, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro M u
    obtain ⟨L₁, U₁, r, x, A, l₁, o₁, u₁, p₁, x0, e₁⟩ := clear M u
    have unit : IsUnit (bord r 0 x A) := e₁ ▸
      ((lower_unit l₁ o₁).mul u).mul (upper_unit u₁ fun i => by rw [p₁ i]; exact one_ne_zero)
    obtain ⟨L₂, U₂, σ, d, l₂, o₂, u₂, p₂, hd, e₂⟩ := ih A (bord_unit r 0 x A unit)
    have bl := bord_lower r L₂ l₂ o₂
    have bu := bord_upper 0 U₂ u₂ p₂
    let τ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquiv' r).trans (σ.optionCongr.trans (finSuccEquiv' 0).symm)
    have τr : τ r = 0 := by simp [τ]
    have τi (i) : τ (r.succAbove i) = (0 : Fin (n + 1)).succAbove (σ i) := by simp [τ]
    refine ⟨bord r r 1 L₂ * L₁, U₁ * bord 0 0 1 U₂, τ, Fin.cons x d, lower_mul bl.1 l₁,
      ones_mul_lower bl.1 l₁ bl.2 o₁, upper_mul u₁ bu.1, ones_mul_upper u₁ bu.1 p₁ bu.2, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact x0
      | succ i => exact hd i
    · calc bord r r 1 L₂ * L₁ * M * (U₁ * bord 0 0 1 U₂)
          = bord r r 1 L₂ * (L₁ * M * U₁) * bord 0 0 1 U₂ := by simp only [Matrix.mul_assoc]
        _ = bord r 0 x (σ.permMatrix K * diagonal d) := by
          rw [e₁, bord_mul, bord_mul, e₂, one_mul, mul_one]
        _ = _ := by
          symm
          apply bord_ext
          · simp [mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τr]
          · intro j
            simp [mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τr, eq_comm]
          · intro i
            simp [mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τi]
          · intro i j
            simp [mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τi]

/-- The upper left square block of size `k`. -/
def lead (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (h : k ≤ n) : Matrix (Fin k) (Fin k) K :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)

lemma lead_mul (A B : Matrix (Fin n) (Fin n) K) (k : ℕ) (h : k ≤ n)
    (z : ∀ (i j : Fin k) (l : Fin n), k ≤ l.val → A (Fin.castLE h i) l * B l (Fin.castLE h j) = 0) :
    lead (A * B) k h = lead A k h * lead B k h := by
  ext i j
  change (A * B) _ _ = ∑ l : Fin k, A _ (Fin.castLE h l) * B (Fin.castLE h l) _
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun l hl => ?_)
    fun _ => rfl).symm
  refine z i j l (not_lt.mp fun lt => hl ⟨⟨l, lt⟩, rfl⟩)

/-- Step 3. If all leading blocks of `M` are invertible, the permutation of the construction is the
identity. -/
lemma identity {M L U : Matrix (Fin n) (Fin n) K} {σ : Equiv.Perm (Fin n)} {d : Fin n → K}
    (l : Lower L) (o : Ones L) (u : Upper U) (p : Ones U)
    (e : L * M * U = σ.permMatrix K * diagonal d) (blocks : ∀ k h, IsUnit (lead M k h)) :
    σ = 1 := by
  -- The moves act inside each leading block, so the blocks of `PE` are invertible too.
  have inner (k h) : IsUnit (lead (σ.permMatrix K * diagonal d) k h) := by
    rw [← e, lead_mul _ U k h fun i j m hm => by
        rw [u m _ (show j.val < m.val from j.2.trans_le hm), mul_zero],
      lead_mul L M k h fun i j m hm => by
        rw [l _ m (show i.val < m.val from i.2.trans_le hm), zero_mul]]
    refine ((lower_unit ?_ ?_).mul (blocks k h)).mul (upper_unit ?_ ?_)
    · exact fun i j t => l _ _ t
    · exact fun i => o _
    · exact fun i j t => u _ _ t
    · exact fun i => by rw [show lead U k h i i = 1 from p _]; exact one_ne_zero
  -- The block of size `j + 1` has a nonzero entry in its last column.
  have low (j : Fin n) : σ⁻¹ j ≤ j := by
    by_contra! lt
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr (inner (j.val + 1) j.2)
    have zero := @inj (Pi.single (Fin.last _) 1) 0 (by
      ext i
      have ne : σ (Fin.castLE j.2 i) ≠ j := by
        intro t
        rw [show σ⁻¹ j = Fin.castLE j.2 i from σ.symm_apply_eq.mpr t.symm] at lt
        exact absurd (Fin.lt_def.mp lt) (not_lt.mpr (Nat.lt_succ_iff.mp i.2))
      have ne' : σ (Fin.castLE j.2 i) ≠ Fin.castLE j.2 (Fin.last _) := ne
      simp [lead, mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ne'])
    simpa using congrFun zero (Fin.last _)
  -- Column after column, the entry is on the diagonal.
  have fix (j : Fin n) : σ⁻¹ j = j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_contra ne
      exact ne (σ⁻¹.injective (ih _ (lt_of_le_of_ne (low j) ne)))
  exact inv_eq_one.mp (Equiv.ext fix)

/-- lin.further.triangular-permutation.proof. The factors `L`, `P` and `U`, and the case `P = 1`
when all upper left square blocks are invertible. -/
theorem triangularPermutation (M : Matrix (Fin n) (Fin n) K) (h : IsUnit M) :
    (∃ (L : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (U : Matrix (Fin n) (Fin n) K),
      Lower L ∧ Ones L ∧ Upper U ∧ IsUnit U ∧ M = L * σ.permMatrix K * U) ∧
    ((∀ (k : ℕ) (hk : k ≤ n), IsUnit (M.submatrix (Fin.castLE hk) (Fin.castLE hk))) →
      ∃ (L U : Matrix (Fin n) (Fin n) K),
        Lower L ∧ Ones L ∧ Upper U ∧ IsUnit U ∧ M = L * (1 : Matrix (Fin n) (Fin n) K) * U) := by
  obtain ⟨L, U, σ, d, l, o, u, p, hd, e⟩ := reduce n M h
  have uL := lower_unit l o
  have uU := upper_unit u fun i => by rw [p i]; exact one_ne_zero
  have dU : Upper (diagonal d) := fun i j t => diagonal_apply_ne d t.ne'
  have dI : IsUnit (diagonal d) := upper_unit dU fun i => by rw [diagonal_apply_eq]; exact hd i
  have iU : IsUnit U⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr uU
  have eq : M = L⁻¹ * σ.permMatrix K * (diagonal d * U⁻¹) := by
    have : M = L⁻¹ * (L * M * U) * U⁻¹ := by
      rw [Matrix.mul_assoc L M U, Matrix.nonsing_inv_mul_cancel_left _ _
        ((Matrix.isUnit_iff_isUnit_det L).mp uL), Matrix.mul_nonsing_inv_cancel_right _ _
        ((Matrix.isUnit_iff_isUnit_det U).mp uU)]
    rw [e] at this
    simpa only [Matrix.mul_assoc] using this
  obtain ⟨li, lo⟩ := lower_inv l o
  have up := upper_mul dU (upper_inv u uU)
  refine ⟨⟨L⁻¹, σ, _, li, lo, up, dI.mul iU, eq⟩, fun blocks => ?_⟩
  refine ⟨L⁻¹, _, li, lo, up, dI.mul iU, ?_⟩
  rw [identity l o u p e blocks] at eq
  simpa using eq

end Arche.Lessons.MissingAlgebra.Linear.TriangularPermutation
