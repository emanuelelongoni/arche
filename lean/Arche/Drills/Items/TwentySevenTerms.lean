import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Drills.Items.TwentySevenTerms

/-!
Certificates for the drills of `library/drills/dev.lin.det.unique.twenty-seven-terms.yaml`.

A map that is linear in each of `k` vectors and alternating is an `AlternatingMap`, written
`V [⋀^Fin k]→ₗ[R] W`: it is `0` whenever two of the `k` vectors are equal. The vectors
`b₁, b₂, …` of the drills have the numbers `0, 1, …` here.
-/

open Module Function

/-! ### What is left -/

/-- Drill `dev.lin.det.unique.twenty-seven-terms/terms-that-remain`. A term is given by a pick `s`: from
the `i`th vector one takes the part at the basis vector `b (s i)`. It contains no repeated basis vector
exactly if `s` is injective. There are `24`, `24` and `0` such picks for `k = 4, 3, 5`. The other parts
are the multiplying out: `f` is the sum of the terms over all picks, a term with a repeated basis vector
is `0`, so `f` is the sum over the injective picks. For `k = 5` each pick has a repetition, and `f = 0`.
-/
theorem terms_that_remain {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin 4) ℝ V) :
    (Nat.card {s : Fin 4 → Fin 4 // Injective s} = 24 ∧
      Nat.card {s : Fin 3 → Fin 4 // Injective s} = 24 ∧
      Nat.card {s : Fin 5 → Fin 4 // Injective s} = 0) ∧
    (∀ (k : ℕ) (f : V [⋀^Fin k]→ₗ[ℝ] W) (v : Fin k → V),
      f v = ∑ s : Fin k → Fin 4, (∏ i, b.repr (v i) (s i)) • f (fun i => b (s i)) ∧
      (∀ s : Fin k → Fin 4, ¬ Injective s → f (fun i => b (s i)) = 0) ∧
      f v = ∑ s : Fin k → Fin 4 with Injective s,
        (∏ i, b.repr (v i) (s i)) • f (fun i => b (s i))) ∧
    (∀ s : Fin 5 → Fin 4, ∃ i j, i ≠ j ∧ s i = s j) ∧
    ∀ f : V [⋀^Fin 5]→ₗ[ℝ] W, f = 0 := by
  have count (k : ℕ) : Nat.card {s : Fin k → Fin 4 // Injective s} = Nat.descFactorial 4 k := by
    rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin 4)),
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have rep (s : Fin 5 → Fin 4) : ∃ i j, i ≠ j ∧ s i = s j :=
    Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  refine ⟨⟨by rw [count]; rfl, by rw [count]; rfl, by rw [count]; rfl⟩, fun k f v => ?_, rep,
    fun f => ?_⟩
  · have zero (s : Fin k → Fin 4) (hs : ¬ Injective s) : f (fun i => b (s i)) = 0 :=
      f.map_eq_zero_of_not_injective _ fun h => hs fun i j hij => h (congrArg b hij)
    have all : f v = ∑ s : Fin k → Fin 4, (∏ i, b.repr (v i) (s i)) • f (fun i => b (s i)) := by
      have hv : v = fun i => ∑ j, b.repr (v i) j • b j := funext fun i => (b.sum_repr (v i)).symm
      calc f v = f.toMultilinearMap (fun i => ∑ j, b.repr (v i) j • b j) := congrArg f hv
        _ = _ := by
          rw [MultilinearMap.map_sum]
          exact Finset.sum_congr rfl fun s _ => MultilinearMap.map_smul_univ _ _ _
    refine ⟨all, zero, all.trans (Finset.sum_filter_of_ne fun s _ h => ?_).symm⟩
    by_contra hs
    exact h (by rw [zero s hs, smul_zero])
  · refine Basis.ext_alternating b fun s hs => ?_
    obtain ⟨i, j, hij, h⟩ := rep s
    exact absurd (hs h) hij

/-- Drill `dev.lin.det.unique.twenty-seven-terms/one-value-is-enough`, for a module over any commutative
ring and any three vectors with `ω(b₁, b₂, b₃) = 5`; they need not be a basis. The three values are `5`,
`-5` and `10`. The other parts are the explanation: an exchange of two places changes the sign; two
exchanges bring `b₂, b₃, b₁` into order and one brings `b₃, b₂, b₁` into order; the third value is a sum
of eight terms, of which the six with a repeated vector are `0`. The last part says that there is such an
`ω`, on `ℝ³` with the unit vectors. -/
theorem one_value_is_enough :
    (∀ {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (ω : V [⋀^Fin 3]→ₗ[R] R)
      (b₁ b₂ b₃ : V), ω ![b₁, b₂, b₃] = 5 →
      (ω ![b₂, b₃, b₁] = 5 ∧ ω ![b₃, b₂, b₁] = -5 ∧ ω ![b₁ + b₂, b₂ + b₃, b₃ + b₁] = 10) ∧
      (∀ (v : Fin 3 → V) (i j : Fin 3), i ≠ j → ω (v ∘ Equiv.swap i j) = -ω v) ∧
      (![b₂, b₃, b₁] ∘ Equiv.swap 0 2) ∘ Equiv.swap 1 2 = ![b₁, b₂, b₃] ∧
      ![b₃, b₂, b₁] ∘ Equiv.swap 0 2 = ![b₁, b₂, b₃] ∧
      ω ![b₁ + b₂, b₂ + b₃, b₃ + b₁] =
        ω ![b₁, b₂, b₃] + ω ![b₁, b₂, b₁] + ω ![b₁, b₃, b₃] + ω ![b₁, b₃, b₁] +
        ω ![b₂, b₂, b₃] + ω ![b₂, b₂, b₁] + ω ![b₂, b₃, b₃] + ω ![b₂, b₃, b₁] ∧
      ω ![b₁, b₂, b₁] = 0 ∧ ω ![b₁, b₃, b₃] = 0 ∧ ω ![b₁, b₃, b₁] = 0 ∧
      ω ![b₂, b₂, b₃] = 0 ∧ ω ![b₂, b₂, b₁] = 0 ∧ ω ![b₂, b₃, b₃] = 0) ∧
    ∃ ω : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ, ω ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 5 := by
  refine ⟨fun {R V} _ _ _ ω b₁ b₂ b₃ h => ?_, (5 : ℝ) • Matrix.detRowAlternating, ?_⟩
  · have sw (v : Fin 3 → V) (i j : Fin 3) (hij : i ≠ j) : ω (v ∘ Equiv.swap i j) = -ω v :=
      ω.map_swap v hij
    have e1 : (![b₂, b₃, b₁] ∘ Equiv.swap 0 2) ∘ Equiv.swap 1 2 = ![b₁, b₂, b₃] := by
      funext i; fin_cases i <;> rfl
    have e2 : ![b₃, b₂, b₁] ∘ Equiv.swap 0 2 = ![b₁, b₂, b₃] := by
      funext i; fin_cases i <;> rfl
    have v1 : ω ![b₂, b₃, b₁] = 5 := by
      rw [← h, ← e1, sw _ _ _ (by decide), sw _ _ _ (by decide), neg_neg]
    have v2 : ω ![b₃, b₂, b₁] = -5 := by
      rw [← h, ← e2, sw _ _ _ (by decide), neg_neg]
    have u0 (x y z w : V) : update ![x, z, w] 0 y = ![y, z, w] := by
      funext i; fin_cases i <;> rfl
    have u1 (x y z w : V) : update ![z, x, w] 1 y = ![z, y, w] := by
      funext i; fin_cases i <;> rfl
    have u2 (x y z w : V) : update ![z, w, x] 2 y = ![z, w, y] := by
      funext i; fin_cases i <;> rfl
    have a0 (x y z w : V) : ω ![x + y, z, w] = ω ![x, z, w] + ω ![y, z, w] := by
      simpa only [u0] using ω.map_update_add ![x, z, w] 0 x y
    have a1 (x y z w : V) : ω ![z, x + y, w] = ω ![z, x, w] + ω ![z, y, w] := by
      simpa only [u1] using ω.map_update_add ![z, x, w] 1 x y
    have a2 (x y z w : V) : ω ![z, w, x + y] = ω ![z, w, x] + ω ![z, w, y] := by
      simpa only [u2] using ω.map_update_add ![z, w, x] 2 x y
    have z01 (x y : V) : ω ![x, x, y] = 0 :=
      ω.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have z02 (x y : V) : ω ![x, y, x] = 0 :=
      ω.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    have z12 (x y : V) : ω ![y, x, x] = 0 :=
      ω.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have eight : ω ![b₁ + b₂, b₂ + b₃, b₃ + b₁] =
        ω ![b₁, b₂, b₃] + ω ![b₁, b₂, b₁] + ω ![b₁, b₃, b₃] + ω ![b₁, b₃, b₁] +
        ω ![b₂, b₂, b₃] + ω ![b₂, b₂, b₁] + ω ![b₂, b₃, b₃] + ω ![b₂, b₃, b₁] := by
      simp only [a0, a1, a2]; ring
    refine ⟨⟨v1, v2, ?_⟩, sw, e1, e2, eight, z02 _ _, z12 _ _, z02 _ _, z01 _ _, z01 _ _, z12 _ _⟩
    rw [eight, z02, z12, z02, z01, z01, z12, h, v1]; ring
  · have : (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]
    change (5 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 5
    rw [Matrix.det_one, mul_one]

/-! ### Volume or not -/

/-- The real matrices with 3 rows and 3 columns. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The function `g` of a matrix is linear in each column, when the other columns are kept fixed. -/
def LinearInColumns (g : Mat3 → ℝ) : Prop :=
  ∀ (A : Mat3) (j : Fin 3),
    (∀ x y : Fin 3 → ℝ, g (A.updateCol j (x + y)) = g (A.updateCol j x) + g (A.updateCol j y)) ∧
    ∀ (c : ℝ) (x : Fin 3 → ℝ), g (A.updateCol j (c • x)) = c * g (A.updateCol j x)

/-- The function `g` of a matrix is `0` whenever two columns are equal. -/
def ZeroForEqualColumns (g : Mat3 → ℝ) : Prop :=
  ∀ (A : Mat3) (j k : Fin 3), j ≠ k → (∀ i, A i j = A i k) → g A = 0

/-- Drill `dev.lin.det.unique.twenty-seven-terms/which-are-volumes`. The functions `det Aᵀ`, `det (BA)`
and `0` are linear in each column and `0` for equal columns; `(det A)²` and the product of the diagonal
are not both. The other parts are the explanation: `det Aᵀ = det A`; the columns of `BA` are `B` times
the columns of `A`; a doubled column makes `(det A)²` four times as large, and it is not linear; the
product of the diagonal is linear in each column, but it is `1` if all entries are `1`. -/
theorem which_are_volumes :
    ¬ (LinearInColumns (fun A => A.det ^ 2) ∧ ZeroForEqualColumns (fun A => A.det ^ 2)) ∧
    (LinearInColumns (fun A => A.transpose.det) ∧ ZeroForEqualColumns (fun A => A.transpose.det)) ∧
    ¬ (LinearInColumns (fun A => A 0 0 * A 1 1 * A 2 2) ∧
      ZeroForEqualColumns (fun A => A 0 0 * A 1 1 * A 2 2)) ∧
    (∀ B : Mat3, LinearInColumns (fun A => (B * A).det) ∧
      ZeroForEqualColumns (fun A => (B * A).det)) ∧
    (LinearInColumns (fun _ => 0) ∧ ZeroForEqualColumns (fun _ => 0)) ∧
    (∀ A : Mat3, A.transpose.det = A.det) ∧
    (∀ (A B : Mat3) (j : Fin 3), (B * A).col j = B.mulVec (A.col j)) ∧
    (∀ (A : Mat3) (j : Fin 3), (A.updateCol j ((2 : ℝ) • A.col j)).det ^ 2 = 4 * A.det ^ 2) ∧
    ¬ LinearInColumns (fun A => A.det ^ 2) ∧
    LinearInColumns (fun A => A 0 0 * A 1 1 * A 2 2) ∧
    (Matrix.of fun _ _ => 1 : Mat3) 0 0 * (Matrix.of fun _ _ => 1 : Mat3) 1 1 *
      (Matrix.of fun _ _ => 1 : Mat3) 2 2 = 1 := by
  have lin : LinearInColumns fun A => A.det := fun A j =>
    ⟨fun x y => Matrix.det_updateCol_add A j x y, fun c x => Matrix.det_updateCol_smul A j c x⟩
  have zero : ZeroForEqualColumns fun A => A.det := fun A j k hjk h =>
    Matrix.det_zero_of_column_eq hjk h
  have four (A : Mat3) (j : Fin 3) :
      (A.updateCol j ((2 : ℝ) • A.col j)).det ^ 2 = 4 * A.det ^ 2 := by
    have e : A.updateCol j (A.col j) = A := Matrix.updateCol_eq_self A j
    rw [Matrix.det_updateCol_smul, e]; ring
  have sq : ¬ LinearInColumns fun A => A.det ^ 2 := fun h => by
    have h1 := (h 1 0).2 2 ((1 : Mat3).col 0)
    have e : (1 : Mat3).updateCol 0 ((1 : Mat3).col 0) = 1 := Matrix.updateCol_eq_self _ _
    simp only [four, e, Matrix.det_one] at h1
    norm_num at h1
  have diag : LinearInColumns fun A => A 0 0 * A 1 1 * A 2 2 := fun A j => by
    constructor
    · intro x y; fin_cases j <;> simp <;> ring
    · intro c x; fin_cases j <;> simp <;> ring
  refine ⟨fun h => sq h.1, ?_, fun h => ?_, fun B => ⟨fun A j => ⟨fun x y => ?_, fun c x => ?_⟩,
    fun A j k hjk h => ?_⟩, ⟨fun A j => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl⟩,
    Matrix.det_transpose, fun A B j => rfl, four, sq, diag, by simp⟩
  · simpa only [Matrix.det_transpose] using And.intro lin zero
  · simpa using h.2 (Matrix.of fun _ _ => 1) 0 1 (by decide) fun _ => rfl
  · simp only [Matrix.det_mul, Matrix.det_updateCol_add]; ring
  · simp only [Matrix.det_mul, Matrix.det_updateCol_smul]; ring
  · simp only [Matrix.det_mul, Matrix.det_zero_of_column_eq hjk h, mul_zero]

/-! ### Blocks of zeros -/

/-- With the lower left block `0` the determinant is the product of two determinants. -/
lemma four_rows {R : Type*} [CommRing R] (a b c d e f g h x y z w : R) :
    (!![a, b, x, y; c, d, z, w; 0, 0, e, f; 0, 0, g, h]).det =
      (a * d - b * c) * (e * h - f * g) := by
  have e4 : !![a, b, x, y; c, d, z, w; 0, 0, e, f; 0, 0, g, h] =
      (Matrix.fromBlocks !![a, b; c, d] !![x, y; z, w] 0 !![e, f; g, h]).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e4, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of,
    Matrix.det_fin_two_of]

/-- With zeros below the diagonal the determinant is the product of the diagonal. -/
lemma three_rows {R : Type*} [CommRing R] (a b c x y z : R) :
    (!![a, x, y; 0, b, z; 0, 0, c]).det = a * b * c := by
  rw [Matrix.det_fin_three]; simp

/-- Drill `dev.lin.det.unique.twenty-seven-terms/two-by-two-blocks`. The two determinants are `-6` and
`24`. The other parts are the explanation, over every commutative ring: with the lower left block `0` the
determinant is `(ad - bc)(eh - fg)`, and with zeros below the diagonal it is the product of the diagonal,
whatever the entries above are; and the numbers `-2 · 3` and `2 · 3 · 4`. -/
theorem two_by_two_blocks :
    ((!![1, 2, 7, 9; 3, 4, 8, 6; 0, 0, 2, 5; 0, 0, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ).det = -6 ∧
      (!![2, 7, 5; 0, 3, 9; 0, 0, 4] : Matrix (Fin 3) (Fin 3) ℤ).det = 24) ∧
    (∀ {R : Type*} [CommRing R] (a b c d e f g h x y z w : R),
      (!![a, b, x, y; c, d, z, w; 0, 0, e, f; 0, 0, g, h]).det =
        (a * d - b * c) * (e * h - f * g)) ∧
    (∀ {R : Type*} [CommRing R] (a b c x y z : R),
      (!![a, x, y; 0, b, z; 0, 0, c]).det = a * b * c) ∧
    ((1 * 4 - 2 * 3 : ℤ) = -2 ∧ (2 * 4 - 5 * 1 : ℤ) = 3 ∧ (-2 * 3 : ℤ) = -6 ∧
      (2 * 3 * 4 : ℤ) = 24) := by
  exact ⟨⟨(four_rows 1 2 3 4 2 5 1 4 7 9 8 6).trans (by norm_num),
    (three_rows 2 3 4 7 5 9).trans (by norm_num)⟩, four_rows, three_rows, by norm_num⟩

/-- Drill `dev.lin.det.unique.twenty-seven-terms/four-blocks`. No: the formula is not right for all real
2 by 2 matrices. The other parts are the explanation: the identity matrix with 4 rows, with the second
and the third row exchanged, has the determinant `-1`; its four blocks, which are written out, have one
entry other than `0` each; a 2 by 2 matrix with at most one such entry has the determinant `0`; and if
`C = 0` or `B = 0`, the formula is right. -/
theorem four_blocks :
    (¬ ∀ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      (Matrix.fromBlocks A B C D).det = A.det * D.det - B.det * C.det) ∧
    ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.swap 1 2) id).det = -1 ∧
    (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.swap 1 2) id =
      (Matrix.fromBlocks !![1, 0; 0, 0] !![0, 0; 1, 0] !![0, 1; 0, 0] !![0, 0; 0, 1]).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      (∀ k l, (k, l) ≠ (i, j) → M k l = 0) → M.det = 0) ∧
    ∀ A B C D : Matrix (Fin 2) (Fin 2) ℝ, C = 0 ∨ B = 0 →
      (Matrix.fromBlocks A B C D).det = A.det * D.det - B.det * C.det := by
  have hdet : ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.swap 1 2) id).det = -1 := by
    rw [Matrix.det_permute, Matrix.det_one, Equiv.Perm.sign_swap (by decide)]; simp
  have heq : (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.swap 1 2) id =
      (Matrix.fromBlocks !![1, 0; 0, 0] !![0, 0; 1, 0] !![0, 1; 0, 0] !![0, 0; 0, 1]).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, Equiv.swap_apply_def, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]
  refine ⟨fun h => ?_, hdet, heq, fun M i j h => ?_, fun A B C D h => ?_⟩
  · have h1 := h !![1, 0; 0, 0] !![0, 0; 1, 0] !![0, 1; 0, 0] !![0, 0; 0, 1]
    rw [heq, Matrix.det_submatrix_equiv_self, h1] at hdet
    simp [Matrix.det_fin_two_of] at hdet
  · rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [h 0 0, h 0 1, h 1 0, h 1 1]
  · rcases h with rfl | rfl
    · rw [Matrix.det_fromBlocks_zero₂₁]; simp
    · rw [Matrix.det_fromBlocks_zero₁₂]; simp

/-! ### Is there room? -/

/-- Drill `dev.lin.det.unique.twenty-seven-terms/which-maps-exist`. The lists of `n` integers are
`Fin n → ℤ`. To forget the last entry is a surjective homomorphism from `ℤ³` to `ℤ²`; to add a `0` at the
end is an injective one from `ℤ²` to `ℤ³`; no homomorphism from `ℤ²` to `ℤ³` is surjective; there is a
bijection between the two sets, which are countable and infinite. The last three parts are the reason for
the third: for every homomorphism `S` from `ℤ²` to `ℤ³` the determinant with the columns
`Su₁, Su₂, Su₃` is linear in each `uᵢ` and alternating; each such function of three elements of `ℤ²` is
`0`; and the determinant with the columns `e₁, e₂, e₃` is `1`. -/
theorem which_maps_exist :
    (∃ p : (Fin 3 → ℤ) →+ (Fin 2 → ℤ), (∀ a b c, p ![a, b, c] = ![a, b]) ∧ Surjective p) ∧
    (∃ q : (Fin 2 → ℤ) →+ (Fin 3 → ℤ), (∀ a b, q ![a, b] = ![a, b, 0]) ∧ Injective q) ∧
    (¬ ∃ S : (Fin 2 → ℤ) →+ (Fin 3 → ℤ), Surjective S) ∧
    (∃ e : (Fin 2 → ℤ) → (Fin 3 → ℤ), Bijective e) ∧
    (Countable (Fin 2 → ℤ) ∧ Infinite (Fin 2 → ℤ) ∧ Countable (Fin 3 → ℤ) ∧ Infinite (Fin 3 → ℤ)) ∧
    (∀ S : (Fin 2 → ℤ) →+ (Fin 3 → ℤ), ∃ g : (Fin 2 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ,
      ∀ u, g u = (Matrix.of fun i j => S (u j) i).det) ∧
    (∀ g : (Fin 2 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ, g = 0) ∧
    (Matrix.of fun i j => (Pi.single j 1 : Fin 3 → ℤ) i).det = 1 := by
  have alt (S : (Fin 2 → ℤ) →+ (Fin 3 → ℤ)) : ∃ g : (Fin 2 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ,
      ∀ u, g u = (Matrix.of fun i j => S (u j) i).det :=
    ⟨Matrix.detRowAlternating.compLinearMap S.toIntLinearMap, fun u =>
      (Matrix.det_transpose (Matrix.of fun i j => S (u j) i)).symm ▸ rfl⟩
  have none (g : (Fin 2 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ) : g = 0 := by
    refine Basis.ext_alternating (Pi.basisFun ℤ (Fin 2)) fun s hs => ?_
    simpa using Fintype.card_le_of_injective s hs
  have one : (Matrix.of fun i j => (Pi.single j 1 : Fin 3 → ℤ) i).det = 1 := by
    have : (Matrix.of fun i j => (Pi.single j 1 : Fin 3 → ℤ) i) = 1 := by
      ext i j; simp [Matrix.one_apply, Pi.single_apply]
    rw [this, Matrix.det_one]
  refine ⟨⟨AddMonoidHom.mk' (fun v => ![v 0, v 1]) fun v w => ?_, fun a b c => rfl,
      fun y => ⟨![y 0, y 1, 0], ?_⟩⟩,
    ⟨AddMonoidHom.mk' (fun v => ![v 0, v 1, 0]) fun v w => ?_, fun a b => rfl, fun v w h => ?_⟩,
    ?_, ?_, ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, alt, none, one⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> simp
  · ext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  · rintro ⟨S, hS⟩
    choose u hu using fun j : Fin 3 => hS (Pi.single j 1)
    obtain ⟨g, hg⟩ := alt S
    have := hg u
    simp only [hu, one, none g, zero_apply] at this
    exact zero_ne_one this
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Fin 2 → ℤ) (β := Fin 3 → ℤ)
    exact ⟨e, e.bijective⟩

end Arche.Drills.Items.TwentySevenTerms
