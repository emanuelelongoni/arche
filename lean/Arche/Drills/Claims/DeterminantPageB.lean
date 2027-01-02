import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.exterior.determinant`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.DeterminantPageB

open Matrix Equiv

/-- `lin.exterior.determinant#table`: what happens to the determinant if a multiple of a column is
added to another, two columns are exchanged, one column or the whole matrix is multiplied by `c`,
the matrix is mirrored, or two matrices are multiplied; when `Ax = b` has exactly one solution for
every `b`; when a whole matrix has a whole inverse; and a determinant with a `0` in every term. -/
theorem table :
    (∀ {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R),
      (∀ (i j : n) (c : R), i ≠ j → (A.updateCol i fun r => A r i + c * A r j).det = A.det) ∧
      (∀ i j : n, i ≠ j → (A.submatrix id (swap i j)).det = -A.det) ∧
      (∀ (j : n) (c : R), (A.updateCol j fun r => c * A r j).det = c * A.det) ∧
      (∀ c : R, (c • A).det = c ^ Fintype.card n * A.det) ∧
      Aᵀ.det = A.det ∧
      (∀ B : Matrix n n R, (A * B).det = A.det * B.det) ∧
      ((∀ σ : Perm n, ∃ j, A (σ j) j = 0) → A.det = 0)) ∧
    (∀ {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K),
      (∀ b : n → K, ∃! x : n → K, A *ᵥ x = b) ↔ A.det ≠ 0) ∧
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ),
      (∃ B : Matrix n n ℤ, A * B = 1 ∧ B * A = 1) ↔ A.det = 1 ∨ A.det = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R n _ _ _ A
    refine ⟨fun i j c h => ?_, fun i j h => ?_, fun j c => ?_, fun c => det_smul A c,
      det_transpose A, det_mul A, fun h => ?_⟩
    · exact det_updateCol_add_smul_self A h c
    · rw [det_permute', Perm.sign_swap h]
      simp
    · have := det_updateCol_smul A j c (fun r => A r j)
      rw [show A.updateCol j (fun r => A r j) = A from updateCol_eq_self A j] at this
      exact this
    · rw [det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      obtain ⟨j, hj⟩ := h σ
      have : ∏ k, A (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [this, smul_zero]
  · intro K n _ _ _ A
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
    refine (Function.bijective_iff_existsUnique _).symm.trans
      ⟨fun h => mulVec_injective_iff_isUnit.1 h.1, fun h => ⟨mulVec_injective_iff_isUnit.2 h,
        mulVec_surjective_iff_isUnit.2 h⟩⟩
  · intro n _ _ A
    rw [← Int.isUnit_iff, ← isUnit_iff_isUnit_det]
    constructor
    · rintro ⟨B, h, h'⟩
      exact ⟨⟨A, B, h, h'⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, u.mul_inv, u.inv_mul⟩

/-- `1` or `-1`, according to a yes or a no. -/
def pm (b : Bool) : ℤ := if b then 1 else -1

/-- The nine signs of a `3` by `3` matrix, tried one after the other in the formula with six terms. -/
theorem signs_check : ∀ a b c d e f g h i : Bool,
    let D := pm a * pm e * pm i - pm a * pm f * pm h - pm b * pm d * pm i + pm b * pm f * pm g +
      pm c * pm d * pm h - pm c * pm e * pm g
    D = -4 ∨ D = 0 ∨ D = 4 := by
  decide +kernel

/-- `lin.exterior.determinant#signs-pause`: the determinants of the `3` by `3` matrices with all
entries `1` or `-1` are exactly `-4`, `0` and `4`, and the matrix on the page has the
determinant `4`. -/
theorem signs_pause :
    {d : ℤ | ∃ A : Matrix (Fin 3) (Fin 3) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det = d} =
      {-4, 0, 4} ∧
    (!![1, 1, 1; -1, 1, 1; -1, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 4 := by
  refine ⟨Set.ext fun d => ⟨?_, ?_⟩, by decide⟩
  · rintro ⟨A, hA, rfl⟩
    have h : ∀ i j, ∃ b, A i j = pm b := fun i j =>
      (hA i j).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
    choose s hs using h
    simp only [det_fin_three, hs]
    exact signs_check _ _ _ _ _ _ _ _ _
  · rintro (rfl | rfl | rfl)
    · exact ⟨!![1, 1, 1; 1, -1, 1; -1, -1, 1], by simp [Fin.forall_fin_succ], by decide⟩
    · exact ⟨fun _ _ => 1, by decide, by decide⟩
    · exact ⟨!![1, 1, 1; -1, 1, 1; -1, -1, 1], by simp [Fin.forall_fin_succ], by decide⟩

/-- The matrix with `1` on the diagonal and in the two places where the rows and columns `i` and `j`
cross, and `0` elsewhere. Its columns `i` and `j` are equal. -/
def twin (R : Type*) [CommRing R] {n : Type*} [DecidableEq n] (i j : n) : Matrix n n R :=
  fun r c => if r = c ∨ r = swap i j c then 1 else 0

/-- The permanent of `twin` is `1 + 1`: only two permutations give a term that is not `0`. -/
theorem permanent_twin {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {i j : n}
    (h : i ≠ j) : (twin R i j).permanent = 1 + 1 := by
  have hne : (1 : Perm n) ≠ swap i j := fun e => h (by simpa using (congrArg (· j) e).symm)
  rw [permanent, ← Finset.sum_subset (Finset.subset_univ {1, swap i j}), Finset.sum_pair hne]
  · simp [twin]
  · intro σ _ hσ
    by_contra hp
    have key : ∀ c, σ c = c ∨ σ c = swap i j c := fun c => by
      by_contra hc
      exact hp (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc))
    refine hσ ?_
    have hfix : ∀ c, c ≠ i → c ≠ j → σ c = c := fun c hi hj => by
      simpa [swap_apply_of_ne_of_ne hi hj] using key c
    rcases key i with hi | hi
    · have hj : σ j = j := (key j).resolve_right fun e => h <| σ.injective <| by
        rw [hi, e, swap_apply_right]
      have : σ = 1 := Equiv.ext fun c => by
        by_cases h1 : c = i
        · rw [h1, hi]; rfl
        by_cases h2 : c = j
        · rw [h2, hj]; rfl
        exact hfix c h1 h2
      simp [this]
    · have hj : σ j = swap i j j := (key j).resolve_left fun e => h <| σ.injective <| by
        rw [hi, e, swap_apply_left]
      have : σ = swap i j := Equiv.ext fun c => by
        by_cases h1 : c = i
        · rw [h1, hi]
        by_cases h2 : c = j
        · rw [h2, hj]
        rw [hfix c h1 h2, swap_apply_of_ne_of_ne h1 h2]
      simp [this]

/-- The permanent of the matrix that takes one column away from another is `1`. -/
theorem permanent_transvection {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {i j : n}
    (h : i ≠ j) (a : R) : (transvection i j a).permanent = 1 := by
  rw [permanent, Finset.sum_eq_single 1]
  · refine Finset.prod_eq_one fun c _ => ?_
    have : ¬ (i = c ∧ j = c) := fun e => h (e.1.trans e.2.symm)
    simp [transvection, this]
  · intro σ _ hσ
    by_contra hp
    have key : ∀ c, σ c = c ∨ (i = σ c ∧ j = c) := fun c => by
      by_contra hc
      rw [not_or] at hc
      exact hp (Finset.prod_eq_zero (Finset.mem_univ c)
        (by simp [transvection, hc.1, hc.2]))
    have hi : σ i = i := (key i).resolve_right fun e => h e.2.symm
    refine hσ (Equiv.ext fun c => (key c).resolve_right fun e => h ?_)
    exact (σ.injective (hi.trans e.1)).trans e.2.symm
  · simp

/-- The product of the entries on the falling line that begins in row `k` of the first column, and
goes on at the top when it reaches the bottom. -/
def falling {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (k : Fin n) : R := ∏ c, A (k + c) c

/-- The product of the entries on the rising line that begins in row `k` of the first column, and
goes on at the bottom when it reaches the top. -/
def rising {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (k : Fin n) : R := ∏ c, A (k - c) c

/-- The matrix that exchanges the first two of four things. -/
def exchange : Matrix (Fin 4) (Fin 4) ℚ := fun r c => if swap 0 1 r = c then 1 else 0

/-- `lin.exterior.determinant#changed-words`: for `n ≥ 2` the permanent does not respect products
unless `1 + 1 = 0`, and then it is the determinant; four things have `24` permutations; the rule
with the eight lines does not give the determinant for `n = 4`, whatever signs one takes; the rule
with the six lines does for `n = 3`. -/
theorem changed_words :
    (∀ {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
      (1 + 1 : R) ≠ 0 →
      ¬ ∀ A B : Matrix n n R, (A * B).permanent = A.permanent * B.permanent) ∧
    (∀ {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n], (1 + 1 : R) = 0 →
      ∀ A : Matrix n n R, A.permanent = A.det) ∧
    Fintype.card (Perm (Fin 4)) = 24 ∧
    (¬ ∀ A : Matrix (Fin 4) (Fin 4) ℚ, ∑ k, falling A k - ∑ k, rising A k = A.det) ∧
    (∀ s t : Fin 4 → ℚ, (∀ k, s k = 1 ∨ s k = -1) → (∀ k, t k = 1 ∨ t k = -1) →
      ¬ ∀ A : Matrix (Fin 4) (Fin 4) ℚ,
        ∑ k, s k * falling A k + ∑ k, t k * rising A k = A.det) ∧
    (∀ {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R),
      ∑ k, falling A k - ∑ k, rising A k = A.det) := by
  have hf : ∀ k : Fin 4, falling exchange k = 0 := fun k => by
    obtain ⟨c, hc⟩ : ∃ c, swap (0 : Fin 4) 1 (k + c) ≠ c := by revert k; decide
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [exchange, hc])
  have hr : ∀ k : Fin 4, rising exchange k = 0 := fun k => by
    obtain ⟨c, hc⟩ : ∃ c, swap (0 : Fin 4) 1 (k - c) ≠ c := by revert k; decide
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [exchange, hc])
  have hd : exchange.det = -1 := by
    have : exchange = (1 : Matrix (Fin 4) (Fin 4) ℚ).submatrix id (swap 0 1) := by
      ext r c
      have h : swap 0 1 r = c ↔ r = swap 0 1 c := by revert r c; decide
      exact if_congr h rfl rfl
    rw [this, det_permute', Perm.sign_swap (by decide)]
    simp
  refine ⟨?_, ?_, by simp [Fintype.card_perm, Nat.factorial], fun h => ?_, fun s t _ _ h => ?_, ?_⟩
  · intro R n _ _ _ hn h2 h
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 hn
    have e := h (twin R i j) (transvection i j (-1))
    rw [permanent_twin hij, permanent_transvection hij, mul_one] at e
    refine h2 (e.symm.trans (Finset.sum_eq_zero fun σ _ =>
      Finset.prod_eq_zero (Finset.mem_univ j) ?_))
    rw [mul_transvection_apply_same]
    by_cases h1 : σ j = i <;> by_cases h2 : σ j = j <;> simp [twin, h1, h2]
  · intro R n _ _ _ h2 A
    have hneg : (-1 : R) = 1 := neg_eq_of_add_eq_zero_left h2
    rw [det_apply', permanent]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [e, hneg]
  · have := h exchange
    simp [hf, hr, hd] at this
  · have := h exchange
    simp [hf, hr, hd] at this
  · intro R _ A
    rw [det_fin_three]
    simp only [falling, rising, Fin.sum_univ_three, Fin.prod_univ_three]
    simp only [show (0 : Fin 3) + 0 = 0 by decide, show (0 : Fin 3) + 1 = 1 by decide,
      show (0 : Fin 3) + 2 = 2 by decide, show (1 : Fin 3) + 0 = 1 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
      show (2 : Fin 3) + 0 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) + 2 = 1 by decide, show (0 : Fin 3) - 0 = 0 by decide,
      show (0 : Fin 3) - 1 = 2 by decide, show (0 : Fin 3) - 2 = 1 by decide,
      show (1 : Fin 3) - 0 = 1 by decide, show (1 : Fin 3) - 1 = 0 by decide,
      show (1 : Fin 3) - 2 = 2 by decide, show (2 : Fin 3) - 0 = 2 by decide,
      show (2 : Fin 3) - 1 = 1 by decide, show (2 : Fin 3) - 2 = 0 by decide]
    ring

end Arche.Drills.Claims.DeterminantPageB
