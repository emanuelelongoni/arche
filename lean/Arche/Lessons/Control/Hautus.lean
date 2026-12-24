import Arche.Lessons.Control.Kalman
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
/-! # The test with eigenvectors (`ana.control.hautus.proof`) -/
open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.Control.Hautus
open Shared Kalman
variable {n m : ℕ}

/-- A real matrix as a complex one. -/
abbrev cx {k l : Type*} (M : Matrix k l ℝ) : Matrix k l ℂ := M.map Complex.ofReal

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

lemma cx_mul {k l p : Type*} [Fintype l] (M : Matrix k l ℝ) (N : Matrix l p ℝ) :
    cx (M * N) = cx M * cx N := Matrix.map_mul (f := Complex.ofRealHom)

lemma cx_pow (k : ℕ) : cx (A ^ k) = cx A ^ k := map_pow Complex.ofRealHom.mapMatrix A k

lemma K_cx : K (cx A) (cx B) = cx (K A B) := by
  ext i p
  change (cx A ^ (p.1 : ℕ) * cx B) i p.2 = _
  rw [← cx_pow, ← cx_mul]; rfl

/-- The real and the imaginary part of a product with a real matrix. -/
lemma parts {κ : Type*} [Fintype κ] (M : Matrix (Fin n) κ ℝ) (y : Fin n → ℂ) (j : κ) :
    ((y ᵥ* cx M) j).re = ((fun i => (y i).re) ᵥ* M) j ∧
    ((y ᵥ* cx M) j).im = ((fun i => (y i).im) ᵥ* M) j := by
  simp [vecMul, dotProduct, Complex.re_sum, Complex.im_sum]

/-- A real matrix has the rank `n` over `ℝ` exactly if it has it over `ℂ`. -/
lemma rank_cx {κ : Type*} [Fintype κ] (M : Matrix (Fin n) κ ℝ) :
    M.rank = n ↔ (cx M).rank = n := by
  rw [rank_iff, rank_iff]
  constructor
  · intro h y hy
    have r := h (fun i => (y i).re) (by funext j; rw [← (parts M y j).1, hy]; rfl)
    have s := h (fun i => (y i).im) (by funext j; rw [← (parts M y j).2, hy]; rfl)
    funext i
    exact Complex.ext (congrFun r i) (congrFun s i)
  · intro h y hy
    have := h (fun i => (y i : ℂ)) (by
      funext j
      have p := parts M (fun i => (y i : ℂ)) j
      simp only [Complex.ofReal_re, Complex.ofReal_im] at p
      refine Complex.ext (p.1.trans (congrFun hy j)) (p.2.trans ?_)
      exact congrFun (zero_vecMul M) j)
    funext i
    exact Complex.ofReal_injective (congrFun this i)

/-- The space `N` of the `y ∈ ℂⁿ` with `yᵀAᵏB = 0` for `k < n`. -/
def N : Submodule ℂ (Fin n → ℂ) where
  carrier := {y | ∀ k < n, y ᵥ* (cx A ^ k * cx B) = 0}
  add_mem' := fun ha hb k hk => by rw [add_vecMul, ha k hk, hb k hk, add_zero]
  zero_mem' := fun k _ => zero_vecMul _
  smul_mem' := fun c y hy k hk => by rw [smul_vecMul, hy k hk, smul_zero]

lemma controllable_iff_N : Controllable A B ↔ N A B = ⊥ := by
  rw [Controllable, rank_cx, ← K_cx, rank_iff, Submodule.eq_bot_iff]
  simp only [vecMul_K]; rfl

/-- `y ↦ Aᵀy` maps `N` to itself. -/
lemma invariant : ∀ y ∈ N A B, (cx A)ᵀ.mulVecLin y ∈ N A B := by
  intro y hy k _
  rw [mulVecLin_apply, mulVec_transpose, vecMul_vecMul, ← Matrix.mul_assoc, ← pow_succ']
  exact allPowers _ _ hy (k + 1)

/-- Step 1: `(A,B)` is controllable exactly if no eigenvector of `Aᵀ` is orthogonal to `B`. -/
lemma eigenvectors : Controllable A B ↔
    ¬ ∃ (l : ℂ) (y : Fin n → ℂ), y ≠ 0 ∧ y ᵥ* cx A = l • y ∧ y ᵥ* cx B = 0 := by
  rw [controllable_iff_N, ← not_iff_not, not_not]
  constructor
  · intro hN
    have : Nontrivial (N A B) := Submodule.nontrivial_iff_ne_bot.mpr hN
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue
      ((cx A)ᵀ.mulVecLin.restrict (invariant A B))
    obtain ⟨⟨y, hy⟩, e⟩ := hl.exists_hasEigenvector
    refine ⟨l, y, fun h => e.2 (Subtype.ext h), ?_, ?_⟩
    · have := congrArg Subtype.val e.apply_eq_smul
      rw [← mulVec_transpose]
      exact this
    · have := allPowers _ _ hy 0
      rwa [pow_zero, Matrix.one_mul] at this
  · rintro ⟨l, y, ne, hA, hB⟩ h
    have pw : ∀ k : ℕ, y ᵥ* cx A ^ k = l ^ k • y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hA, smul_smul, pow_succ]
    refine ne ((Submodule.eq_bot_iff _).mp h y fun k _ => ?_)
    rw [← vecMul_vecMul, pw, smul_vecMul, hB, smul_zero]

/-- The matrix `(A - λ | B)`. -/
def pencil (l : ℂ) : Matrix (Fin n) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromCols (cx A - l • (1 : Matrix (Fin n) (Fin n) ℂ)) (cx B)

/-- Step 2: the rank is less than `n` exactly if there is an eigenvector as in (2). -/
lemma pencil_rank (l : ℂ) : (pencil A B l).rank = n ↔
    ¬ ∃ y : Fin n → ℂ, y ≠ 0 ∧ y ᵥ* cx A = l • y ∧ y ᵥ* cx B = 0 := by
  rw [rank_iff]
  have e : ∀ y : Fin n → ℂ, y ᵥ* pencil A B l = 0 ↔ y ᵥ* cx A = l • y ∧ y ᵥ* cx B = 0 := by
    intro y
    rw [pencil, vecMul_fromCols, vecMul_sub, vecMul_smul, vecMul_one, ← sub_eq_zero (b := l • y)]
    constructor
    · exact fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; funext i; rcases i with i | i <;> rfl
  simp only [e]
  push Not
  exact ⟨fun h y ne h1 h2 => ne (h y ⟨h1, h2⟩), fun h y hy => by_contra fun ne => h y ne hy.1 hy.2⟩

/-- If `λ` is no eigenvalue, the block `A - λ` alone has the rank `n`. -/
lemma pencil_rank_of_not_root {l : ℂ} (h : ¬ (cx A).charpoly.IsRoot l) : (pencil A B l).rank = n := by
  have block : (cx A - l • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = n := by
    have u : IsUnit (cx A - l • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro d
      apply h
      rw [IsRoot, eval_charpoly, ← neg_sub, det_neg, scalar_apply, ← smul_one_eq_diagonal, d,
        mul_zero]
    rw [rank_of_isUnit _ u, Fintype.card_fin]
  rw [rank_iff] at block ⊢
  intro y hy
  refine block y ?_
  rw [pencil, vecMul_fromCols] at hy
  exact funext fun i => congrFun hy (Sum.inl i)

/-- `ana.control.hautus.proof`: the three conditions are equivalent, and in (3) it is enough to
test the eigenvalues of `A`. -/
theorem hautus :
    List.TFAE [Controllable A B,
      ¬ ∃ (l : ℂ) (y : Fin n → ℂ), y ≠ 0 ∧ y ᵥ* cx A = l • y ∧ y ᵥ* cx B = 0,
      ∀ l : ℂ, (pencil A B l).rank = n] ∧
    ((∀ l : ℂ, (cx A).charpoly.IsRoot l → (pencil A B l).rank = n) → Controllable A B) := by
  have h23 : (¬ ∃ (l : ℂ) (y : Fin n → ℂ), y ≠ 0 ∧ y ᵥ* cx A = l • y ∧ y ᵥ* cx B = 0) ↔
      ∀ l : ℂ, (pencil A B l).rank = n := by
    simp only [pencil_rank, not_exists]
  constructor
  · tfae_have 1 ↔ 2 := eigenvectors A B
    tfae_have 2 ↔ 3 := h23
    tfae_finish
  · intro h
    refine (eigenvectors A B).mpr (h23.mpr fun l => ?_)
    by_cases r : (cx A).charpoly.IsRoot l
    · exact h l r
    · exact pencil_rank_of_not_root A B r
end
end Arche.Lessons.Control.Hautus
