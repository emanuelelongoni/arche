import Arche.Lessons.Braids.Action
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Determinant

namespace Arche.Lessons.Braids.Burau
open LaurentPolynomial Matrix Action

/-- The ring `ℤ[t, t⁻¹]`. The power `t^k` is `T k`. -/
abbrev Λ : Type := ℤ[T;T⁻¹]

/-- The variable. -/
noncomputable abbrev t : Λ := T 1

lemma t_mul : (T 1 : Λ) * T (-1) = 1 := by rw [← T_add]; simp

/-- Square matrices over `ℤ[t, t⁻¹]`. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) Λ

variable {n : ℕ}

/-- The matrix `B(σ_i)`: the unit matrix except for the block `(0 1; t 1-t)`. -/
noncomputable def mat (i : Fin (n - 1)) : Mat n := fun a =>
  if a = lo i then Pi.single (hi i) 1
  else if a = hi i then Pi.single (lo i) t + Pi.single (hi i) (1 - t)
  else Pi.single a 1

/-- The unit matrix except for the block `(1-t⁻¹ t⁻¹; 1 0)`. -/
noncomputable def matInv (i : Fin (n - 1)) : Mat n := fun a =>
  if a = lo i then Pi.single (lo i) (1 - T (-1)) + Pi.single (hi i) (T (-1))
  else if a = hi i then Pi.single (lo i) 1
  else Pi.single a 1

lemma dot2 {R : Type*} [CommRing R] (x y : Fin n) (a b : R) (w : Fin n → R) :
    (fun j => (Pi.single x a + Pi.single y b : Fin n → R) j) ⬝ᵥ w = a * w x + b * w y := by
  change (Pi.single x a + Pi.single y b) ⬝ᵥ w = _
  rw [add_dotProduct, single_dotProduct, single_dotProduct]

lemma mat_vec (i : Fin (n - 1)) (w : Fin n → Λ) (a : Fin n) :
    (mat i *ᵥ w) a = if a = lo i then w (hi i)
      else if a = hi i then t * w (lo i) + (1 - t) * w (hi i) else w a := by
  rw [mulVec]; simp only [mat]
  split_ifs
  · simp
  · exact dot2 ..
  · simp

lemma matInv_vec (i : Fin (n - 1)) (w : Fin n → Λ) (a : Fin n) :
    (matInv i *ᵥ w) a = if a = lo i then (1 - T (-1)) * w (lo i) + T (-1) * w (hi i)
      else if a = hi i then w (lo i) else w a := by
  rw [mulVec]; simp only [matInv]
  split_ifs
  · exact dot2 ..
  · simp
  · simp

lemma mat_ext {A B : Mat n} (h : ∀ w a, (A *ᵥ w) a = (B *ᵥ w) a) : A = B := by
  refine Matrix.ext fun a b => ?_
  simpa using h (Pi.single b 1) a

lemma lo_ne_hi (i : Fin (n - 1)) : lo i ≠ hi i := by simp [Fin.ext_iff]

lemma mat_mul_inv (i : Fin (n - 1)) : mat i * matInv i = 1 := by
  apply mat_ext; intro w a
  have h := lo_ne_hi i
  have e := t_mul
  rw [← mulVec_mulVec, mat_vec, one_mulVec]
  simp only [matInv_vec, h.symm, ↓reduceIte]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]; linear_combination (w (hi i) - w (lo i)) * e
  · rfl

lemma mat_inv_mul (i : Fin (n - 1)) : matInv i * mat i = 1 := by
  apply mat_ext; intro w a
  have h := lo_ne_hi i
  have e := t_mul
  rw [← mulVec_mulVec, matInv_vec, one_mulVec]
  simp only [mat_vec, h.symm, ↓reduceIte]
  split_ifs with h1 h2
  · rw [h1]; linear_combination (w (lo i) - w (hi i)) * e
  · rw [h2]
  · rfl

/-- `B(σ_i)` as an invertible matrix. -/
noncomputable def gl (i : Fin (n - 1)) : (Mat n)ˣ :=
  ⟨mat i, matInv i, mat_mul_inv i, mat_inv_mul i⟩

lemma mat_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) : mat i * mat j = mat j * mat i := by
  apply mat_ext; intro w a
  have h1 : lo i ≠ lo j := by simp [Fin.ext_iff]; omega
  have h2 : lo i ≠ hi j := by simp [Fin.ext_iff]; omega
  have h3 : hi i ≠ lo j := by simp [Fin.ext_iff]; omega
  have h4 : hi i ≠ hi j := by simp [Fin.ext_iff]; omega
  rw [← mulVec_mulVec, ← mulVec_mulVec, mat_vec, mat_vec]
  simp only [mat_vec, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, ↓reduceIte]
  split_ifs <;> simp_all

lemma mat_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    mat i * mat j * mat i = mat j * mat i * mat j := by
  apply mat_ext; intro w a
  have e : lo j = hi i := Fin.ext h.symm
  have h1 := lo_ne_hi i
  have h2 : lo i ≠ hi j := by simp [Fin.ext_iff]; omega
  have h3 : hi i ≠ hi j := by simp [Fin.ext_iff]; omega
  simp only [← mulVec_mulVec]
  rw [mat_vec, mat_vec j]
  simp only [mat_vec, e, h1, h2, h1.symm, h2.symm, h3.symm, ↓reduceIte]
  split_ifs <;> first | (exfalso; simp_all; done) | ring

/-- The Burau representation. -/
noncomputable def B (n : ℕ) : Braid n →* (Mat n)ˣ :=
  lift gl (fun i j h => Units.ext (mat_far i j h)) (fun i j h => Units.ext (mat_near i j h))

@[simp] lemma B_σ (i : Fin (n - 1)) : (B n (σ i) : Mat n) = mat i := by
  rw [B, lift_σ]; rfl

@[simp] lemma B_σ_inv (i : Fin (n - 1)) :
    (B n (σ i)⁻¹ : Mat n) = matInv i := by
  rw [map_inv, B, lift_σ]; rfl

lemma B_mul (b c : Braid n) :
    (B n (b * c) : Mat n) = B n b * B n c := by rw [map_mul]; rfl

/-- Step 1. The column with all entries `1` is fixed. -/
lemma B_one (b : Braid n) : (B n b : Mat n) *ᵥ 1 = 1 := by
  have gen : ∀ i : Fin (n - 1), mat i *ᵥ 1 = 1 := fun i => by
    ext a : 1; rw [mat_vec]; simp
  induction b using braid_induction with
  | one => simp
  | gen i => rw [B_σ, gen]
  | inv i =>
    conv_lhs => rw [← gen i, B_σ_inv, mulVec_mulVec, mat_inv_mul, one_mulVec]
  | mul a b ha hb => rw [B_mul, ← mulVec_mulVec, hb, ha]

/-- The row `v = (t^{n-1}, …, t, 1)`. -/
noncomputable def v (n : ℕ) (a : Fin n) : Λ := T ((n : ℤ) - 1 - a)

/-- Step 1. The row `v` is fixed. -/
lemma v_B (b : Braid n) : v n ᵥ* (B n b : Mat n) = v n := by
  have gen : ∀ i : Fin (n - 1), v n ᵥ* mat i = v n := fun i => by
    apply dotProduct_eq; intro w
    rw [← dotProduct_mulVec]
    have h1 := lo_ne_hi i
    have e : v n (lo i) = t * v n (hi i) := by
      rw [v, v, ← T_add]; congr 1; simp; ring
    have : (fun a => v n a * (mat i *ᵥ w) a) = fun a => v n a * w a +
        (Pi.single (lo i) (t * v n (hi i) * (w (hi i) - w (lo i))) -
          Pi.single (hi i) (t * v n (hi i) * (w (hi i) - w (lo i))) : Fin n → Λ) a := by
      ext a : 1
      rw [mat_vec]
      split_ifs with h h'
      · subst h; simp [e, h1]; ring
      · subst h'; simp [h1.symm]; ring
      · simp [h, h']
    rw [dotProduct, this, Finset.sum_add_distrib]
    simp [dotProduct]
  induction b using braid_induction with
  | one => simp
  | gen i => rw [B_σ, gen]
  | inv i =>
    conv_lhs => rw [← gen i, B_σ_inv, vecMul_vecMul, mat_mul_inv, vecMul_one]
  | mul a b ha hb => rw [B_mul, ← vecMul_vecMul, ha, hb]

/-! ### The reduced representation -/

/-- The module `Λ^n / Λ𝟏`. -/
abbrev Q (n : ℕ) : Type := (Fin n → Λ) ⧸ Submodule.span Λ {(1 : Fin n → Λ)}

lemma span_le (b : Braid n) : Submodule.span Λ {(1 : Fin n → Λ)} ≤
    (Submodule.span Λ {(1 : Fin n → Λ)}).comap
      (Matrix.mulVecLin (B n b : Mat n)) := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, mulVecLin_apply, B_one]
  exact Submodule.mem_span_singleton_self _

/-- The reduced Burau representation on `Λ^n / Λ𝟏`. -/
noncomputable def Bbar (n : ℕ) : Braid n →* Module.End Λ (Q n) where
  toFun b := Submodule.mapQ _ _ (Matrix.mulVecLin (B n b : Mat n)) (span_le b)
  map_one' := by
    apply Submodule.linearMap_qext; ext; simp
  map_mul' a b := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, mulVecLin_apply,
      mul_apply_eq_comp, B_mul, mulVec_mulVec]

lemma Bbar_mk (b : Braid n) (w : Fin n → Λ) :
    Bbar n b (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ((B n b : Mat n) *ᵥ w) := rfl

variable {m : ℕ}

/-- Coordinates on the quotient: the differences with the first entry. -/
noncomputable def diffs (m : ℕ) : (Fin (m + 1) → Λ) →ₗ[Λ] (Fin m → Λ) where
  toFun w j := w j.succ - w 0
  map_add' _ _ := by ext j : 1; simp; ring
  map_smul' _ _ := by ext j : 1; simp; ring

lemma ker_diffs (m : ℕ) : (diffs m).ker = Submodule.span Λ {(1 : Fin (m + 1) → Λ)} := by
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨w 0, ?_⟩
    funext a
    cases a using Fin.cases with
    | zero => simp
    | succ j => have := congrFun h j; simp [diffs] at this ⊢; linear_combination -this
  · rintro ⟨c, rfl⟩; ext j : 1; simp [diffs]

/-- `Λ^n / Λ𝟏` is isomorphic to `Λ^{n-1}`. -/
noncomputable def coord (m : ℕ) : Q (m + 1) ≃ₗ[Λ] (Fin m → Λ) :=
  (Submodule.quotEquivOfEq _ _ (ker_diffs m).symm).trans
    ((diffs m).quotKerEquivOfSurjective fun w => ⟨Fin.cons 0 w, by ext j : 1; simp [diffs]⟩)

lemma coord_mk (w : Fin (m + 1) → Λ) : coord m (Submodule.Quotient.mk w) = diffs m w := rfl

/-- The matrix `N = 1 - B(β)`. -/
noncomputable def N (b : Braid n) : Mat n := 1 - B n b

/-- The matrix of `1 - B̄(β)`. -/
noncomputable def Nbar (b : Braid (m + 1)) : Matrix (Fin m) (Fin m) Λ :=
  fun j k => N b j.succ k.succ - N b 0 k.succ

lemma N_one (b : Braid n) : N b *ᵥ 1 = 0 := by rw [N, sub_mulVec, B_one, one_mulVec, sub_self]
lemma v_N (b : Braid n) : v n ᵥ* N b = 0 := by rw [N, vecMul_sub, v_B, vecMul_one, sub_self]

lemma det_bar (b : Braid (m + 1)) : LinearMap.det (1 - Bbar (m + 1) b) = (Nbar b).det := by
  rw [← Matrix.det_mulVecLin, ← LinearMap.det_conj (1 - Bbar (m + 1) b) (coord m)]
  congr 1
  apply LinearMap.ext; intro x
  obtain ⟨x, rfl⟩ := (coord m).surjective x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.sub_apply, one_apply_eq_self, map_sub, mulVecLin_apply]
  have s1 : (coord m).symm (coord m (Submodule.Quotient.mk w)) = Submodule.Quotient.mk w :=
    LinearEquiv.symm_apply_apply _ _
  rw [s1, Bbar_mk, coord_mk, coord_mk]
  -- the difference is `N w`, whose coordinates are computed with `N 𝟏 = 0`
  have e : diffs m w - diffs m ((B (m + 1) b : Mat (m + 1)) *ᵥ w) = diffs m (N b *ᵥ w) := by
    rw [N, sub_mulVec, one_mulVec, map_sub]
  rw [e]
  have row : ∀ a, N b a 0 = - ∑ k : Fin m, N b a k.succ := fun a => by
    have := congrFun (N_one b) a
    rw [mulVec, dotProduct, Fin.sum_univ_succ] at this
    simp at this; linear_combination this
  ext j : 1
  simp only [diffs, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Fin.sum_univ_succ, row,
    Nbar]
  simp only [neg_mul, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### Step 2 -/

/-- The entries of the adjugate are signed minors. -/
lemma adj_eq (M : Mat (m + 1)) (i j : Fin (m + 1)) :
    M.adjugate i j = (-1) ^ (j + i : ℕ) * (M.submatrix j.succAbove i.succAbove).det :=
  adjugate_fin_succ_eq_det_submatrix M i j

/-- If a minor is not zero, a column in the kernel with an entry `0` at the removed place is `0`. -/
lemma kernel_zero {M : Mat (m + 1)} {i j : Fin (m + 1)}
    (h : (M.submatrix i.succAbove j.succAbove).det ≠ 0) {y : Fin (m + 1) → Λ} (hy : M *ᵥ y = 0)
    (h0 : y j = 0) : y = 0 := by
  have : M.submatrix i.succAbove j.succAbove *ᵥ (y ∘ j.succAbove) = 0 := by
    ext a : 1
    have := congrFun hy (i.succAbove a)
    rw [mulVec, dotProduct, Fin.sum_univ_succAbove _ j, h0, mul_zero, zero_add] at this
    exact this
  have := eq_zero_of_mulVec_eq_zero h this
  ext a : 1
  by_cases ha : a = j
  · rw [ha, h0]; rfl
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
    exact congrFun this k

/-- Step 2. All cofactors are multiples of one element: `adj N = c 𝟏 v`. -/
lemma adj_N (b : Braid (m + 1)) (i j : Fin (m + 1)) :
    (N b).adjugate i j = (N b).adjugate 0 (Fin.last m) * v (m + 1) j := by
  have det0 : (N b).det = 0 := by
    by_contra h
    have := eq_zero_of_mulVec_eq_zero h (N_one b)
    exact one_ne_zero (congrFun this 0)
  have h1 : N b * (N b).adjugate = 0 := by rw [mul_adjugate, det0, zero_smul]
  have h2 : (N b).adjugate * N b = 0 := by rw [adjugate_mul, det0, zero_smul]
  by_cases hz : (N b).adjugate = 0
  · simp [hz]
  obtain ⟨q, p, hpq⟩ : ∃ q p, (N b).adjugate q p ≠ 0 := by
    by_contra hc; push Not at hc; exact hz (Matrix.ext hc)
  have minor : ((N b).submatrix p.succAbove q.succAbove).det ≠ 0 := fun h => hpq (by
    rw [adj_eq, h, mul_zero])
  have vlast : v (m + 1) (Fin.last m) = 1 := by simp [v]
  -- the columns are multiples of `𝟏`
  have col : ∀ a c, (N b).adjugate a c = (N b).adjugate q c := by
    intro a c
    have := kernel_zero minor (y := (fun a => (N b).adjugate a c) - (N b).adjugate q c • 1) (by
      rw [mulVec_sub, mulVec_smul, N_one, smul_zero, sub_zero]
      ext a : 1; exact congrFun (congrFun h1 a) c) (by simp)
    have := congrFun this a
    simpa [sub_eq_zero] using this
  -- the rows are multiples of `v`
  have row : ∀ a, v (m + 1) p * (N b).adjugate q a = (N b).adjugate q p * v (m + 1) a := by
    intro a
    have hm : ((N b)ᵀ.submatrix q.succAbove p.succAbove).det ≠ 0 := by
      rw [← transpose_submatrix, det_transpose]; exact minor
    have := kernel_zero hm (y := v (m + 1) p • (fun a => (N b).adjugate q a) -
        (N b).adjugate q p • v (m + 1)) (by
      rw [mulVec_transpose, sub_vecMul, smul_vecMul, smul_vecMul, v_N, smul_zero, sub_zero]
      have : (fun a => (N b).adjugate q a) ᵥ* N b = 0 := by
        ext a : 1; exact congrFun (congrFun h2 q) a
      rw [this, smul_zero]) (by simp [mul_comm])
    have := congrFun this a
    simpa [sub_eq_zero] using this
  have vp : v (m + 1) p ≠ 0 := (isUnit_T _).ne_zero
  rw [col i j, col 0 (Fin.last m)]
  apply mul_left_cancel₀ vp
  have r := row (Fin.last m)
  rw [vlast, mul_one] at r
  rw [row j, ← r, mul_assoc]

/-- The element `P_β`, for a braid with `m+1` strands. It is characterized in `P_spec`. -/
noncomputable def P (b : Braid (m + 1)) : Λ := (N b).adjugate 0 (Fin.last m)

/-- Every minor of `1 - B(β)` is `P_β` up to a sign and a power of `t`. -/
lemma minors (b : Braid (m + 1)) (i j : Fin (m + 1)) :
    ((N b).submatrix i.succAbove j.succAbove).det = (-1) ^ (i + j : ℕ) * T ((m : ℤ) - i) * P b := by
  have := adj_N b j i
  rw [adj_eq] at this
  have sq : ((-1 : Λ) ^ (i + j : ℕ)) * (-1) ^ (i + j : ℕ) = 1 := by
    rw [← mul_pow]; simp
  have hv : v (m + 1) i = T ((m : ℤ) - i) := by rw [v]; congr 1; push_cast; ring
  rw [hv] at this
  calc _ = (-1) ^ (i + j : ℕ) * ((-1) ^ (i + j : ℕ) *
      ((N b).submatrix i.succAbove j.succAbove).det) := by rw [← mul_assoc, sq, one_mul]
    _ = _ := by rw [this, P]; ring

/-! ### Step 3 -/

/-- The basis change: the first column is `𝟏`, the others are the standard ones. -/
noncomputable def S (m : ℕ) : Mat (m + 1) :=
  fun a c => if c = 0 then 1 else if a = c then 1 else 0

noncomputable def S' (m : ℕ) : Mat (m + 1) :=
  fun a c => (if a = c then 1 else 0) - if c = 0 ∧ a ≠ 0 then 1 else 0

lemma S'_vec (w : Fin (m + 1) → Λ) (a) : (S' m *ᵥ w) a = w a - if a = 0 then 0 else w 0 := by
  simp only [mulVec, dotProduct, S', sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  by_cases h : a = 0 <;> simp [h]

lemma S_vec (w : Fin (m + 1) → Λ) (a) : (S m *ᵥ w) a = w 0 + if a = 0 then 0 else w a := by
  simp only [mulVec, dotProduct, S, ite_mul, one_mul, zero_mul, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => simp [Fin.ext_iff]
  | succ a => simp [Fin.succ_ne_zero]

lemma S_mul : S m * S' m = 1 := by
  apply mat_ext; intro w a
  rw [← mulVec_mulVec, S_vec, S'_vec, S'_vec, one_mulVec]
  split_ifs with h <;> simp_all

/-- The sum of the principal minors of `N` is the determinant of the reduced matrix. In the
notation of the prose, this compares the coefficients of `X` in `det(X+N) = X det(X+N̄)`. -/
lemma trace_adj (b : Braid (m + 1)) : (N b).adjugate.trace = (Nbar b).det := by
  have S1 : S' m * S m = 1 := mul_eq_one_comm.1 S_mul
  have d1 : (S m).det * (S' m).det = 1 := by rw [← det_mul, S_mul, det_one]
  -- the matrix of `N` in the new basis
  set M := S' m * N b * S m with hM
  have tr : M.adjugate.trace = (N b).adjugate.trace := by
    rw [hM, adjugate_mul_distrib, adjugate_mul_distrib, trace_mul_comm, Matrix.mul_assoc]
    have : (S' m).adjugate * (S m).adjugate = 1 := by
      rw [← adjugate_mul_distrib, S_mul, adjugate_one]
    rw [this, Matrix.mul_one]
  have col0 : ∀ a, M a 0 = 0 := fun a => by
    have e : M *ᵥ Pi.single 0 1 = 0 := by
      have : S m *ᵥ Pi.single 0 1 = 1 := by ext a : 1; simp [S]
      rw [hM, ← mulVec_mulVec, this, ← mulVec_mulVec, N_one, mulVec_zero]
    simpa using congrFun e a
  have entry : ∀ j k : Fin m, M j.succ k.succ = Nbar b j k := fun j k => by
    have e : M *ᵥ Pi.single k.succ 1 = S' m *ᵥ (N b *ᵥ Pi.single k.succ 1) := by
      have : S m *ᵥ Pi.single k.succ 1 = Pi.single k.succ 1 := by
        ext a : 1; rw [S_vec]; cases a using Fin.cases <;> simp [Fin.succ_ne_zero]
      rw [hM, ← mulVec_mulVec, this, ← mulVec_mulVec]
    have := congrFun e j.succ
    rw [S'_vec] at this
    simpa [Nbar, Fin.succ_ne_zero] using this
  rw [← tr, trace, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [diag_apply, adj_eq]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1; exact Matrix.ext entry
  · intro k _
    rw [diag_apply, adj_eq]
    cases m with
    | zero => exact k.elim0
    | succ m =>
      rw [det_eq_zero_of_column_eq_zero 0, mul_zero]
      intro a
      rw [submatrix_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero k)]; exact col0 _

/-- The factor `1 + t + ⋯ + t^{n-1}`. -/
noncomputable def geom (n : ℕ) : Λ := ∑ i ∈ Finset.range n, T i

lemma sum_v : ∑ a, v (m + 1) a = geom (m + 1) := by
  rw [geom, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [v]; congr 1; have := a.2; push_cast; omega

lemma geom_ne_zero : geom (m + 1) ≠ 0 := by
  intro h
  let ev : Λ →+* ℤ := eval₂ (RingHom.id ℤ) 1
  have := congrArg ev h
  simp [geom, ev] at this
  omega

/-- Step 3. The equation that characterizes `P_β`. -/
lemma P_spec (b : Braid (m + 1)) :
    LinearMap.det (1 - Bbar (m + 1) b) = geom (m + 1) * P b := by
  rw [det_bar, ← trace_adj, trace, ← sum_v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, adj_N, P, mul_comm]

/-! ### Step 4 -/

/-- Step 4. Invariance under conjugation. -/
lemma P_conj (b g : Braid (m + 1)) : P (g * b * g⁻¹) = P b := by
  apply mul_left_cancel₀ (geom_ne_zero (m := m))
  rw [← P_spec, ← P_spec]
  have inv : Bbar (m + 1) g * Bbar (m + 1) g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have e : 1 - Bbar (m + 1) (g * b * g⁻¹) =
      Bbar (m + 1) g * (1 - Bbar (m + 1) b) * Bbar (m + 1) g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, inv, map_mul, map_mul]
  rw [e, map_mul, map_mul, mul_right_comm, ← map_mul, inv, map_one, one_mul]

/-- With one more strand the matrix acts on the first entries as before and fixes the last one. -/
lemma B_incl (b : Braid (m + 1)) (w : Fin (m + 2) → Λ) (a : Fin (m + 2)) :
    ((B (m + 2) (incl (Nat.le_succ _) b) : Mat (m + 2)) *ᵥ w) a =
      Fin.lastCases (motive := fun _ => Λ) (w (Fin.last _))
        (fun a => ((B (m + 1) b : Mat (m + 1)) *ᵥ
          fun c : Fin (m + 1) => w c.castSucc) a) a := by
  have key : ∀ (i : Fin (m + 1 - 1)) (w : Fin (m + 2) → Λ) (a : Fin (m + 2)),
      ((mat (n := m + 2) ⟨i.val, by omega⟩ *ᵥ w) a =
        Fin.lastCases (motive := fun _ => Λ) (w (Fin.last _))
          (fun a => (mat (n := m + 1) i *ᵥ fun c => w c.castSucc) a) a) ∧
      ((matInv (n := m + 2) ⟨i.val, by omega⟩ *ᵥ w) a =
        Fin.lastCases (motive := fun _ => Λ) (w (Fin.last _))
          (fun a => (matInv (n := m + 1) i *ᵥ fun c => w c.castSucc) a) a) := by
    intro i w a
    have hi := i.2
    have e1 : lo (n := m + 2) ⟨i.val, by omega⟩ = (lo (n := m + 1) i).castSucc := rfl
    have e2 : Braids.hi (n := m + 2) ⟨i.val, by omega⟩ = (Braids.hi (n := m + 1) i).castSucc := rfl
    rw [mat_vec, matInv_vec, e1, e2]
    cases a using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last _).ne']
    | cast a => simp [mat_vec, matInv_vec]
  induction b using braid_induction generalizing w a with
  | one => cases a using Fin.lastCases <;> simp
  | gen i => rw [incl_σ, B_σ, B_σ]; exact (key i w a).1
  | inv i => rw [map_inv, incl_σ, B_σ_inv, B_σ_inv]; exact (key i w a).2
  | mul x y hx hy =>
    rw [map_mul, B_mul, ← mulVec_mulVec, hx, B_mul]
    cases a using Fin.lastCases with
    | last => simp [hy]
    | cast a => simp [hy, ← mulVec_mulVec]

/-- The minor without row `n` and column `n+1` of the stabilized matrix, for `σ_n` and its inverse
at the same time: `Z` is the matrix of `σ_n^{±1}`, and `z` is its entry in the last row and column
`n`. -/
lemma stab_minor (b : Braid (m + 1)) (Z : Mat (m + 2)) (z : Λ)
    (hZ : ∀ k : Fin m, Z *ᵥ Pi.single k.castSucc.castSucc 1 = Pi.single k.castSucc.castSucc 1)
    (hz : Z (Fin.last _) (Fin.last m).castSucc = z) :
    ((1 - (B (m + 2) (incl (Nat.le_succ _) b) : Mat (m + 2)) * Z).submatrix
      (Fin.last m).castSucc.succAbove (Fin.last (m + 1)).succAbove).det = -z * P b := by
  set W := (B (m + 2) (incl (Nat.le_succ _) b) : Mat (m + 2)) * Z with hW
  have col : ∀ (k : Fin m) a, W a k.castSucc.castSucc =
      Fin.lastCases (motive := fun _ => Λ) 0
        (fun a => (B (m + 1) b : Mat (m + 1)) a k.castSucc) a := by
    intro k a
    have : W a k.castSucc.castSucc = (W *ᵥ Pi.single k.castSucc.castSucc 1) a := by simp
    rw [this, hW, ← mulVec_mulVec, hZ, B_incl]
    have e : (fun c : Fin (m + 1) => (Pi.single k.castSucc.castSucc 1 : Fin (m + 2) → Λ) c.castSucc)
        = Pi.single k.castSucc 1 := by
      ext c : 1; simp [Pi.single_apply]
    rw [e]
    cases a using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last _).ne]
    | cast a => simp
  have corner : W (Fin.last _) (Fin.last m).castSucc = z := by
    have : W (Fin.last _) (Fin.last m).castSucc =
        (W *ᵥ Pi.single (Fin.last m).castSucc 1) (Fin.last _) := by simp
    rw [this, hW, ← mulVec_mulVec, B_incl]; simp [hz]
  have r1 : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
  have r2 : ∀ a : Fin m, (Fin.last m).castSucc.succAbove a.castSucc = a.castSucc.castSucc :=
    fun a => Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
  rw [det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · -- the only entry of the last row that is not zero
    have m0 := minors b (Fin.last m) (Fin.last m)
    rw [submatrix_apply, r1, Fin.succAbove_last, Matrix.sub_apply, corner, submatrix_submatrix]
    have e : (1 - W).submatrix ((Fin.last m).castSucc.succAbove ∘ (Fin.last m).succAbove)
        (Fin.castSucc ∘ (Fin.last m).succAbove) =
        (N b).submatrix (Fin.last m).succAbove (Fin.last m).succAbove := by
      refine Matrix.ext fun a c => ?_
      simp only [submatrix_apply, Function.comp_apply, Fin.succAbove_last, r2, Matrix.sub_apply, N, col,
        Fin.lastCases_castSucc]
      congr 1
      simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc]
    rw [e, m0]
    have sq : ((-1 : Λ) ^ (m + m)) = 1 := by rw [← two_mul, pow_mul]; simp
    have ne : (Fin.last (m + 1)) ≠ (Fin.last m).castSucc := (Fin.castSucc_lt_last _).ne'
    simp [sq, ne]
  · intro k _
    rw [submatrix_apply, r1, Fin.succAbove_last, Matrix.sub_apply, col, Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne']
    simp

/-- Step 4. The two stabilizations. -/
lemma P_stab (b : Braid (m + 1)) :
    P (incl (Nat.le_succ _) b * σ (n := m + 2) (Fin.last m)) = P b ∧
      P (incl (Nat.le_succ _) b * (σ (n := m + 2) (Fin.last m))⁻¹) = T (-1) * P b := by
  have l1 : lo (n := m + 2) (Fin.last m) = (Fin.last m).castSucc := rfl
  have l2 : hi (n := m + 2) (Fin.last m) = Fin.last (m + 1) := rfl
  have ne : (Fin.last (m + 1)) ≠ (Fin.last m).castSucc := (Fin.castSucc_lt_last _).ne'
  have sign : ((-1 : Λ) ^ (m + (m + 1))) = -1 := by
    rw [← add_assoc, pow_succ, ← two_mul, pow_mul]; simp
  have ex : (((m + 1 : ℕ) : ℤ) - m) = 1 := by push_cast; ring
  have fix : ∀ k : Fin m, k.castSucc.castSucc ≠ (Fin.last m).castSucc ∧
      k.castSucc.castSucc ≠ Fin.last (m + 1) := fun k =>
    ⟨fun e => (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ e),
      (Fin.castSucc_lt_last _).ne⟩
  constructor
  · have h := stab_minor b (mat (n := m + 2) (Fin.last m)) t (fun k => by
      ext a : 1; rw [mat_vec, l1, l2]
      split_ifs with h1 h2 <;> simp [*, (fix k).1.symm, (fix k).2.symm])
      (by simp [mat, l1, l2, ne, ne.symm])
    have h' := minors (incl (Nat.le_succ _) b * σ (n := m + 2) (Fin.last m)) (Fin.last m).castSucc
      (Fin.last (m + 1))
    rw [N, B_mul, B_σ] at h'
    rw [h] at h'
    simp only [Fin.val_castSucc, Fin.val_last, sign, ex] at h'
    apply mul_left_cancel₀ (isUnit_T (R := ℤ) 1).ne_zero
    linear_combination h'
  · have h := stab_minor b (matInv (n := m + 2) (Fin.last m)) 1 (fun k => by
      ext a : 1; rw [matInv_vec, l1, l2]
      split_ifs with h1 h2 <;> simp [*, (fix k).1.symm, (fix k).2.symm])
      (by simp [matInv, l1, l2, ne])
    have h' := minors (incl (Nat.le_succ _) b * (σ (n := m + 2) (Fin.last m))⁻¹)
      (Fin.last m).castSucc (Fin.last (m + 1))
    rw [N, B_mul, B_σ_inv] at h'
    rw [h] at h'
    simp only [Fin.val_castSucc, Fin.val_last, sign, ex] at h'
    apply mul_left_cancel₀ (isUnit_T (R := ℤ) 1).ne_zero
    linear_combination h' - P b * t_mul

/-- The substitution `t = s²`, a ring homomorphism to `ℤ[s, s⁻¹]`. -/
noncomputable def square : Λ →+* Λ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

lemma square_T (k : ℤ) : square (T k) = T (2 * k) := by
  rw [T, T, square, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The element `t^{-(e(β)-n+1)/2} P_β` for a braid with `n = m+1` strands, written with `s`, where
`t = s²`. -/
noncomputable def normalized (b : Braid (m + 1)) : Λ :=
  T (-(e b - (m + 1 : ℕ) + 1)) * square (P b)

/-- `grp.braids.burau.proof`. A braid group with at least one strand is written as `B_{m+1}`. -/
theorem burau (m : ℕ) :
    -- (a) the homomorphism, the fixed column, and the representation on the quotient
    ((∀ i : Fin (m + 1 - 1), (B (m + 1) (σ i) : Mat (m + 1)) = mat i) ∧
      (∀ b : Braid (m + 1), (B (m + 1) b : Mat (m + 1)) *ᵥ 1 = 1) ∧
      (∀ (b : Braid (m + 1)) (w : Fin (m + 1) → Λ), Bbar (m + 1) b (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk ((B (m + 1) b : Mat (m + 1)) *ᵥ w)) ∧
      Nonempty (Q (m + 1) ≃ₗ[Λ] (Fin m → Λ))) ∧
    -- (b) existence and uniqueness, and the minors
    ((∀ b : Braid (m + 1), LinearMap.det (1 - Bbar (m + 1) b) =
        (∑ i ∈ Finset.range (m + 1), T i) * P b) ∧
      (∀ b : Braid (m + 1), ∃! x : Λ, LinearMap.det (1 - Bbar (m + 1) b) =
        (∑ i ∈ Finset.range (m + 1), T i) * x) ∧
      ∀ (b : Braid (m + 1)) (i j : Fin (m + 1)),
        ((1 - (B (m + 1) b : Mat (m + 1))).submatrix i.succAbove j.succAbove).det =
          (-1) ^ (i + j : ℕ) * T ((m : ℤ) - i) * P b) ∧
    -- (c) the three rules
    ((∀ b g : Braid (m + 1), P (g * b * g⁻¹) = P b) ∧
      ∀ b : Braid (m + 1), P (incl (Nat.le_succ _) b * σ (n := m + 2) (Fin.last m)) = P b ∧
        P (incl (Nat.le_succ _) b * (σ (n := m + 2) (Fin.last m))⁻¹) = T (-1) * P b) ∧
    -- the normalized element does not change
    (∀ b g : Braid (m + 1), normalized (g * b * g⁻¹) = normalized b) ∧
    ∀ b : Braid (m + 1),
      normalized (incl (Nat.le_succ _) b * σ (n := m + 2) (Fin.last m)) = normalized b ∧
      normalized (incl (Nat.le_succ _) b * (σ (n := m + 2) (Fin.last m))⁻¹) = normalized b := by
  refine ⟨⟨fun i => B_σ i, B_one, Bbar_mk, ⟨coord m⟩⟩, ⟨P_spec, fun b => ⟨P b, P_spec b,
    fun x hx => mul_left_cancel₀ (geom_ne_zero (m := m)) (hx.symm.trans (P_spec b))⟩, minors⟩,
    ⟨P_conj, P_stab⟩, fun b g => ?_, fun b => ⟨?_, ?_⟩⟩
  · simp only [normalized, P_conj, e_mul, e_inv]; congr 2; ring
  · simp only [normalized, (P_stab b).1, e_mul, e_σ, e_incl]; congr 2; push_cast; ring
  · simp only [normalized, (P_stab b).2, e_mul, e_inv, e_σ, e_incl, map_mul, square_T]
    rw [← mul_assoc, ← T_add]; congr 2; push_cast; ring

end Arche.Lessons.Braids.Burau
