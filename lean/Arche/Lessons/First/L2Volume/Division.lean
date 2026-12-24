import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Cramer's rule over a commutative ring, and McCoy's theorem for square matrices by the largest
minor that is not killed. -/

open Matrix
namespace Arche.Lessons.First.L2Volume.Division
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The adjugate as the atom `lin.exterior.adjugate` defines it: the entry in row `i` and column `j`
is the signed determinant of `A` without row `j` and column `i`. -/
def adj (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => (-1) ^ (i.val + j.val) * (A.submatrix j.succAbove i.succAbove).det

/-- The cited identities `A adj(A) = adj(A) A = (det A) I`. -/
lemma adj_spec (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A * adj A = A.det • (1 : Matrix _ _ R) ∧ adj A * A = A.det • (1 : Matrix _ _ R) := by
  have h : adj A = A.adjugate := by
    ext i j
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp [adj, add_comm]
  rw [h]
  exact ⟨mul_adjugate A, adjugate_mul A⟩

/-- Step 1 of `lin.volume.invertible.proof`: expand the determinant in the column `i`. -/
theorem replace_column {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m R) (x b : m → R)
    (h : A *ᵥ x = b) (i : m) : A.det * x i = (A.updateCol i b).det := by
  -- `b = x₁a₁ + ⋯ + xₙaₙ`
  have hb : b = ∑ j, x j • A.col j := by
    rw [← h]
    ext k
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  -- the determinant is linear in the column `i`
  have expand : (A.updateCol i b).det = ∑ j, x j * (A.updateCol i (A.col j)).det := by
    have hl := congrFun (map_sum (cramer A) (fun j => x j • A.col j) Finset.univ) i
    rw [← hb, cramer_apply, Finset.sum_apply] at hl
    rw [hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, cramer_apply, smul_eq_mul]
  rw [expand, Finset.sum_eq_single i]
  · -- the term with `aᵢ`
    have : A.updateCol i (A.col i) = A := by
      ext k l
      by_cases hl : l = i
      · subst hl; simp
      · simp [updateCol_ne hl]
    rw [this, mul_comm]
  · -- the term with `aⱼ`, `j ≠ i`, has the column `aⱼ` twice
    intro j _ hj
    rw [det_zero_of_column_eq hj (fun k => ?_), mul_zero]
    simp [updateCol_ne hj]
  · simp

/-- Step 2: from `AB = I` follows `det A det B = 1`. -/
lemma det_unit {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m R) (h : A * B = 1) :
    IsUnit A.det := by
  have hd := congrArg det h
  rw [det_mul, det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

/-- Step 3: `(det A)⁻¹ adj(A)` is an inverse of `A`. -/
lemma adj_inverse (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (u : Rˣ) (hu : (u : R) = A.det) :
    A * ((↑u⁻¹ : R) • adj A) = 1 ∧ ((↑u⁻¹ : R) • adj A) * A = 1 := by
  constructor
  · rw [mul_smul_comm, (adj_spec A).1, smul_smul, ← hu, Units.inv_mul, one_smul]
  · rw [smul_mul_assoc, (adj_spec A).2, smul_smul, ← hu, Units.inv_mul, one_smul]

/-- lin.volume.invertible.proof. The size is `n + 1 ≥ 1`; `A.updateCol i b` is `A` with `b` at the
place `i`, and `u` is `det A` as an invertible element. -/
theorem invertible (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    -- (a)
    (∀ x b : Fin (n+1) → R, A *ᵥ x = b → ∀ i, A.det * x i = (A.updateCol i b).det) ∧
    -- (b)
    ((∃ B, A * B = 1 ∧ B * A = 1) ↔ IsUnit A.det) ∧
    (∀ u : Rˣ, (u : R) = A.det → ∀ B, (A * B = 1 ∧ B * A = 1) ↔ B = (↑u⁻¹ : R) • adj A) ∧
    -- (c)
    (∀ u : Rˣ, (u : R) = A.det → ∀ b : Fin (n+1) → R, ∃ x : Fin (n+1) → R,
      A *ᵥ x = b ∧ (∀ y, A *ᵥ y = b → y = x) ∧ ∀ i, x i = ↑u⁻¹ * (A.updateCol i b).det) := by
  refine ⟨replace_column A, ⟨fun ⟨B, h, _⟩ => det_unit A B h, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, adj_inverse A u hu⟩
  · intro u hu B
    obtain ⟨h1, h2⟩ := adj_inverse A u hu
    refine ⟨fun h => ?_, fun h => h ▸ ⟨h1, h2⟩⟩
    -- an inverse is unique
    calc B = B * (A * ((↑u⁻¹ : R) • adj A)) := by rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h.2, Matrix.one_mul]
  · intro u hu b
    obtain ⟨h1, h2⟩ := adj_inverse A u hu
    have sol : A *ᵥ (((↑u⁻¹ : R) • adj A) *ᵥ b) = b := by rw [mulVec_mulVec, h1, one_mulVec]
    refine ⟨((↑u⁻¹ : R) • adj A) *ᵥ b, sol, fun y hy => ?_, fun i => ?_⟩
    · rw [← hy, mulVec_mulVec, h2, one_mulVec]
    · rw [← replace_column A _ b sol i, ← hu, Units.inv_mul_cancel_left]

/-! ### The kernel -/

/-- Step 1: a column that is sent to zero kills the determinant. -/
lemma kills {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m R) (x : m → R) (hx : x ≠ 0)
    (h : A *ᵥ x = 0) : ∃ r : R, r ≠ 0 ∧ r * A.det = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨x i, hi, ?_⟩
  rw [mul_comm, replace_column A x 0 h i]
  exact det_eq_zero_of_column_eq_zero i fun k => by simp

/-- Step 2: the case in which all entries are killed. -/
lemma all_killed (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : R) (hr : r ≠ 0)
    (h : ∀ i j, r * A i j = 0) : ∃ x : Fin (n+1) → R, x ≠ 0 ∧ A *ᵥ x = 0 := by
  refine ⟨Pi.single 0 r, by simpa using hr, ?_⟩
  ext i
  simp [mul_comm, h i 0]

/-- Step 3: the largest minor. A part of `A` of size `k` is given by injective choices `f` of rows
and `g` of columns. -/
lemma largest (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : R) (hA : r * A.det = 0)
    (h : ¬ ∀ i j, r * A i j = 0) :
    ∃ k, 1 ≤ k ∧ k < n + 1 ∧
      (∃ f g : Fin k → Fin (n+1), f.Injective ∧ g.Injective ∧ r * (A.submatrix f g).det ≠ 0) ∧
      ∀ f g : Fin (k+1) → Fin (n+1), f.Injective → g.Injective →
        r * (A.submatrix f g).det = 0 := by
  classical
  let P : ℕ → Prop := fun k => ∃ f g : Fin k → Fin (n+1),
    f.Injective ∧ g.Injective ∧ r * (A.submatrix f g).det ≠ 0
  have one : P 1 := by
    push Not at h
    obtain ⟨i, j, hij⟩ := h
    exact ⟨fun _ => i, fun _ => j, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, by simpa using hij⟩
  have top : ¬ P (n+1) := by
    rintro ⟨f, g, hf, hg, hne⟩
    apply hne
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have e : A.submatrix f g = (A.submatrix σ id).submatrix id τ := rfl
    rw [e, det_permute', det_permute]
    linear_combination ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) * hA
  let k := Nat.findGreatest P (n+1)
  have hk : P k := Nat.findGreatest_spec (P := P) (Nat.le_add_left 1 n) one
  have hle : k ≤ n + 1 := Nat.findGreatest_le _
  have hlt : k < n + 1 := lt_of_le_of_ne hle fun e => top (e ▸ hk)
  refine ⟨k, Nat.le_findGreatest (Nat.le_add_left 1 n) one, hlt, hk, fun f g hf hg => ?_⟩
  by_contra hne
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) hlt ⟨f, g, hf, hg, hne⟩

/-- Step 4: the signed neighbours of the largest minor give the column. The rows `f` and the columns
`g` play the part of the first `k` rows and columns; `g'` adds one more column. -/
lemma neighbours_column (A : Matrix (Fin n) (Fin n) R) (r : R) {k : ℕ} (hk : k < n)
    (f g : Fin k → Fin n) (hf : f.Injective) (hg : g.Injective)
    (hB : r * (A.submatrix f g).det ≠ 0)
    (hC : ∀ f g : Fin (k+1) → Fin n, f.Injective → g.Injective → r * (A.submatrix f g).det = 0) :
    ∃ x : Fin n → R, x ≠ 0 ∧ A *ᵥ x = 0 := by
  -- one more column
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Set.range g := by
    by_contra! hs
    have := Fintype.card_le_of_surjective g hs
    simp at this
    omega
  let g' : Fin (k+1) → Fin n := Fin.snoc g c
  have hg' : g'.Injective := Fin.snoc_injective_iff.mpr ⟨hg, hc⟩
  -- `y j = (-1)^j r det B_j`, and `x` has the entry `y j` at the column `g' j` and `0` elsewhere
  let y : Fin (k+1) → R := fun j => (-1) ^ (j : ℕ) * (r * (A.submatrix f (g' ∘ j.succAbove)).det)
  let x : Fin n → R := ∑ j, Pi.single (g' j) (y j)
  have hx (j : Fin (k+1)) : x (g' j) = y j := by
    simp only [x, Finset.sum_apply, Pi.single_apply, hg'.eq_iff]
    simp
  refine ⟨x, fun h0 => hB ?_, ?_⟩
  · -- `B_{k+1} = B`
    have h1 := hx (Fin.last k)
    have h2 : g' ∘ (Fin.last k).succAbove = g := by
      funext j
      simp [g', Fin.succAbove_last]
    simp only [h0, Pi.zero_apply, y, h2, Fin.val_last] at h1
    calc r * (A.submatrix f g).det
        = (-1) ^ k * ((-1) ^ k * (r * (A.submatrix f g).det)) := by
          rw [← mul_assoc, ← mul_pow]; simp
      _ = 0 := by rw [← h1, mul_zero]
  · funext i
    -- expand `det C_i` along its last row
    let C : Matrix (Fin (k+1)) (Fin (k+1)) R := A.submatrix (Fin.snoc f i : Fin (k+1) → Fin n) g'
    have hCi : r * C.det = 0 := by
      by_cases hi : i ∈ Set.range f
      · -- two equal rows
        obtain ⟨l, rfl⟩ := hi
        have : C.det = 0 := det_zero_of_row_eq (Fin.castSucc_lt_last l).ne (by
          funext j
          simp [C])
        rw [this, mul_zero]
      · exact hC _ g' (Fin.snoc_injective_iff.mpr ⟨hf, hi⟩) hg'
    have entry : (A *ᵥ x) i = ∑ j, A i (g' j) * y j := by
      simp only [x, mulVec_sum, Finset.sum_apply, mulVec_single, Pi.smul_apply, col_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have last : (A *ᵥ x) i = (-1) ^ k * (r * C.det) := by
      rw [entry, det_succ_row C (Fin.last k), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : C.submatrix (Fin.last k).succAbove j.succAbove =
          A.submatrix f (g' ∘ j.succAbove) := by
        ext a b
        simp [C, Fin.succAbove_last]
      have hl : C (Fin.last k) j = A i (g' j) := by simp [C]
      have sq : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      rw [hs, hl, Fin.val_last, pow_add]
      simp only [y]
      linear_combination (-(A i (g' j) * (-1) ^ (j : ℕ) * r *
        (A.submatrix f (g' ∘ j.succAbove)).det)) * sq
    rw [last, hCi, mul_zero, Pi.zero_apply]

/-- (a) if and only if (b). -/
lemma kernel_iff (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (∃ x : Fin (n+1) → R, x ≠ 0 ∧ A *ᵥ x = 0) ↔ ∃ r : R, r ≠ 0 ∧ r * A.det = 0 := by
  refine ⟨fun ⟨x, hx, h⟩ => kills A x hx h, fun ⟨r, hr, hA⟩ => ?_⟩
  by_cases h : ∀ i j, r * A i j = 0
  · exact all_killed A r hr h
  · obtain ⟨k, _, hk, ⟨f, g, hf, hg, hB⟩, hC⟩ := largest A r hA h
    exact neighbours_column A r hk f g hf hg hB hC

/-- lin.volume.kernel.proof, with the two consequences that the statement draws for rings without
zero divisors and for fields. The size is `n + 1 ≥ 1`. -/
theorem kernel (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    ((∃ x : Fin (n+1) → R, x ≠ 0 ∧ A *ᵥ x = 0) ↔ ∃ r : R, r ≠ 0 ∧ r * A.det = 0) ∧
    ((1 : R) ≠ 0 → (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) →
      (Function.Injective (fun x : Fin (n+1) → R => A *ᵥ x) ↔ A.det ≠ 0)) ∧
    (IsField R → Function.Injective (fun x : Fin (n+1) → R => A *ᵥ x) →
      Function.Surjective (fun x : Fin (n+1) → R => A *ᵥ x)) := by
  have inj (h1 : (1 : R) ≠ 0) (hd : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) :
      Function.Injective (fun x : Fin (n+1) → R => A *ᵥ x) ↔ A.det ≠ 0 := by
    constructor
    · intro hi h0
      obtain ⟨x, hx, h⟩ := (kernel_iff A).mpr ⟨1, h1, by rw [h0, mul_zero]⟩
      exact hx (hi (by simpa using h))
    · intro h0 x y hxy
      by_contra hne
      obtain ⟨r, hr, h⟩ := (kernel_iff A).mp ⟨x - y, sub_ne_zero.mpr hne, by
        rw [mulVec_sub]; exact sub_eq_zero.mpr hxy⟩
      exact (hd _ _ h).elim hr h0
  refine ⟨kernel_iff A, inj, fun hF hi b => ?_⟩
  obtain ⟨p, q, hpq⟩ := hF.exists_pair_ne
  have h1 : (1 : R) ≠ 0 := fun h => hpq (by rw [← mul_one p, ← mul_one q, h, mul_zero, mul_zero])
  have hd (a b : R) (h : a * b = 0) : a = 0 ∨ b = 0 := by
    by_cases ha : a = 0
    · exact .inl ha
    · obtain ⟨c, hc⟩ := hF.mul_inv_cancel ha
      right
      linear_combination c * h - b * hc
  obtain ⟨c, hc⟩ := hF.mul_inv_cancel ((inj h1 hd).mp hi)
  obtain ⟨x, hx, _⟩ := (invertible A).2.2.2 (Units.mkOfMulEqOne _ _ hc) rfl b
  exact ⟨x, hx⟩

end Arche.Lessons.First.L2Volume.Division
