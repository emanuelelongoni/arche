import Arche.Lessons.Linear.LUMinors
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.Factorisation

/-!
Certificates for the drills of `library/drills/dev.lin.pivot.lu.factorisation.yaml`.

`Arche.Pivots.LU A L U` says that `L` is lower triangular with ones on the diagonal, that `U` is upper
triangular, and that `L * U = A`. Lean counts rows and columns from `0`, so the entry `l₂₁` of the
drills is `L 1 0`. `minor A k _` is the determinant of the block in the first `k` rows and columns.
-/

open Matrix Arche.Pivots Arche.Lessons.Linear.LUMinors

/-! ### Two factors, entry by entry -/

section Entries

variable {K : Type*} [Field K]

/-- With two rows and two columns: the pair `L`, `U` is a factorisation of `A` exactly when `L` has
the rows `(1, 0)`, `(x, 1)` and `U` the rows `(a, b)`, `(0, d)`, and the four entries of the product
are those of `A`. -/
theorem lu_two_iff (A L U : Matrix (Fin 2) (Fin 2) K) :
    LU A L U ↔ ∃ x a b d : K, L = !![1, 0; x, 1] ∧ U = !![a, b; 0, d] ∧
      A = !![a, b; x * a, x * b + d] := by
  constructor
  · rintro ⟨low, one, up, rfl⟩
    have l : L = !![1, 0; L 1 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | exact one _ | rfl | exact low (by decide)
    have u : U = !![U 0 0, U 0 1; 0, U 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact up (by decide)
    refine ⟨L 1 0, U 0 0, U 0 1, U 1 1, l, u, ?_⟩
    conv_lhs => rw [l, u]
    simp
  · rintro ⟨x, a, b, d, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · intro i
      fin_cases i <;> rfl
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The same with three rows and three columns. -/
theorem lu_three_iff (A L U : Matrix (Fin 3) (Fin 3) K) :
    LU A L U ↔ ∃ x y z a b c d e f : K,
      L = !![1, 0, 0; x, 1, 0; y, z, 1] ∧ U = !![a, b, c; 0, d, e; 0, 0, f] ∧
      A = !![a, b, c; x * a, x * b + d, x * c + e; y * a, y * b + z * d, y * c + z * e + f] := by
  constructor
  · rintro ⟨low, one, up, rfl⟩
    have l : L = !![1, 0, 0; L 1 0, 1, 0; L 2 0, L 2 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | exact one _ | rfl | exact low (by decide)
    have u : U = !![U 0 0, U 0 1, U 0 2; 0, U 1 1, U 1 2; 0, 0, U 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact up (by decide)
    refine ⟨L 1 0, L 2 0, L 2 1, U 0 0, U 0 1, U 0 2, U 1 1, U 1 2, U 2 2, l, u, ?_⟩
    conv_lhs => rw [l, u]
    simp [add_assoc]
  · rintro ⟨x, y, z, a, b, c, d, e, f, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, by simp [add_assoc]⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · intro i
      fin_cases i <;> rfl
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- If the multipliers are `x`, `y`, `z` and the first two pivots are not zero, there is only one
factorisation with these factors. The third pivot may be zero. -/
theorem lu_three_unique {x y z a b c d e f : K} (ha : a ≠ 0) (hd : d ≠ 0)
    {A L U : Matrix (Fin 3) (Fin 3) K}
    (hA : A = !![a, b, c; x * a, x * b + d, x * c + e;
      y * a, y * b + z * d, y * c + z * e + f]) :
    LU A L U ↔ L = !![1, 0, 0; x, 1, 0; y, z, 1] ∧ U = !![a, b, c; 0, d, e; 0, 0, f] := by
  constructor
  · intro h
    obtain ⟨x', y', z', a', b', c', d', e', f', rfl, rfl, q⟩ := (lu_three_iff _ _ _).1 h
    rw [hA] at q
    have g := fun i j => congrFun (congrFun q i) j
    have g00 : a = a' := g 0 0
    have g01 : b = b' := g 0 1
    have g02 : c = c' := g 0 2
    subst g00 g01 g02
    have g10 : x * a = x' * a := g 1 0
    have g20 : y * a = y' * a := g 2 0
    obtain rfl := mul_right_cancel₀ ha g10
    obtain rfl := mul_right_cancel₀ ha g20
    have g11 : x * b + d = x * b + d' := g 1 1
    have g12 : x * c + e = x * c + e' := g 1 2
    obtain rfl := add_left_cancel g11
    obtain rfl := add_left_cancel g12
    have g21 : y * b + z * d = y * b + z' * d := g 2 1
    obtain rfl := mul_right_cancel₀ hd (add_left_cancel g21)
    have g22 : y * c + z * e + f = y * c + z * e + f' := g 2 2
    obtain rfl := add_left_cancel g22
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (lu_three_iff _ _ _).2 ⟨x, y, z, a, b, c, d, e, f, rfl, rfl, hA⟩

end Entries

/-! ### Write down the steps -/

/-- Drill `dev.lin.pivot.lu.factorisation/find-the-factors`, over every field. The matrix with the rows
`(1, 2, 1)`, `(3, 7, 5)`, `(2, 6, 9)` has exactly one factorisation `LU`, and in it `l₂₁ = 3`,
`l₃₁ = 2`, `l₃₂ = 2`, `u₃₃ = 3`. Then the whole of `L` and `U`, and the steps of the explanation:
subtract `3` times the first row from the second, `2` times the first from the third, and `2` times the
new second row from the third. -/
theorem find_the_factors (K : Type*) [Field K] :
    let A : Matrix (Fin 3) (Fin 3) K := !![1, 2, 1; 3, 7, 5; 2, 6, 9]
    (∃ L U, LU A L U) ∧
    (∀ L U, LU A L U → L 1 0 = 3 ∧ L 2 0 = 2 ∧ L 2 1 = 2 ∧ U 2 2 = 3) ∧
    (∀ L U, LU A L U ↔ L = !![1, 0, 0; 3, 1, 0; 2, 2, 1] ∧ U = !![1, 2, 1; 0, 1, 2; 0, 0, 3]) ∧
    (let B := (A.updateRow 1 (A 1 - (3 : K) • A 0)).updateRow 2 (A 2 - (2 : K) • A 0);
      B = !![1, 2, 1; 0, 1, 2; 0, 2, 7] ∧
      B.updateRow 2 (B 2 - (2 : K) • B 1) = !![1, 2, 1; 0, 1, 2; 0, 0, 3]) := by
  intro A
  have key : ∀ L U, LU A L U ↔
      L = !![1, 0, 0; 3, 1, 0; 2, 2, 1] ∧ U = !![1, 2, 1; 0, 1, 2; 0, 0, 3] := by
    intro L U
    refine lu_three_unique one_ne_zero one_ne_zero ?_
    simp only [A]
    norm_num
  refine ⟨⟨_, _, (key _ _).2 ⟨rfl, rfl⟩⟩, fun L U h => ?_, key, ?_⟩
  · obtain ⟨rfl, rfl⟩ := (key L U).1 h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro B
    have hB : B = !![1, 2, 1; 0, 1, 2; 0, 2, 7] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, A, updateRow_apply] <;> norm_num
    refine ⟨hB, ?_⟩
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [updateRow_apply]; norm_num

/-! ### Look at the corners -/

lemma minor_one {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : 1 ≤ n) :
    minor A 1 h = A ⟨0, h⟩ ⟨0, h⟩ := by
  simp [minor, block, det_unique]
  rfl

lemma minor_two {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : 2 ≤ n) :
    minor A 2 h = A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨1, h⟩ ⟨1, h⟩ -
      A ⟨0, by omega⟩ ⟨1, h⟩ * A ⟨1, h⟩ ⟨0, by omega⟩ := by
  rw [minor, det_fin_two]
  rfl

lemma minor_full {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    minor A n le_rfl = A.det := rfl

lemma isUnit_of_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (h : A.det ≠ 0) : IsUnit A :=
  (isUnit_iff_isUnit_det A).2 h.isUnit

/-- Drill `dev.lin.pivot.lu.factorisation/which-have-factors`. The four matrices are invertible. The
first and the fourth can be written as `LU`, the second and the third cannot.
Then the numbers of the explanation: the determinants of the upper left blocks are `1`, `-2` for the
first, `0` for the block with one row of the second, `1`, `0` for the third and `2`, `6`, `36` for the
fourth. The first pivot of the second matrix is `0`; in the third, the entry in the place of the second
pivot is `0` when the first column has been cleared, and the entry below it is not `0`.
Last, the rule that decides, for invertible matrices of every size over every field: there are factors
exactly when no determinant of an upper left block is `0`. -/
theorem which_have_factors :
    let A₀ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 4]
    let A₁ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 2, 3]
    let A₂ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]
    let A₃ : Matrix (Fin 3) (Fin 3) ℚ := !![2, 0, 0; 1, 3, 0; 4, 5, 6]
    (IsUnit A₀ ∧ IsUnit A₁ ∧ IsUnit A₂ ∧ IsUnit A₃) ∧
    ((∃ L U, LU A₀ L U) ∧ (¬ ∃ L U, LU A₁ L U) ∧ (¬ ∃ L U, LU A₂ L U) ∧ ∃ L U, LU A₃ L U) ∧
    ((minor A₀ 1 (by omega) = 1 ∧ minor A₀ 2 (by omega) = -2) ∧
      minor A₁ 1 (by omega) = 0 ∧
      (minor A₂ 1 (by omega) = 1 ∧ minor A₂ 2 (by omega) = 0) ∧
      (minor A₃ 1 (by omega) = 2 ∧ minor A₃ 2 (by omega) = 6 ∧ minor A₃ 3 (by omega) = 36)) ∧
    (A₁ 0 0 = 0 ∧ A₂.updateRow 1 (A₂ 1 - A₂ 0) = !![1, 1, 0; 0, 0, 1; 0, 1, 1]) ∧
    (∀ (K : Type*) [Field K] (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) K, IsUnit A →
      ((∃ L U, LU A L U) ↔ ∀ k hk, 1 ≤ k → minor A k hk ≠ 0)) := by
  intro A₀ A₁ A₂ A₃
  have d₀ : A₀.det = -2 := by simp [A₀, det_fin_two]; norm_num
  have d₁ : A₁.det = -2 := by simp [A₁, det_fin_two]
  have d₂ : A₂.det = -1 := by simp [A₂, det_fin_three]
  have d₃ : A₃.det = 36 := by simp [A₃, det_fin_three]; norm_num
  have u₀ := isUnit_of_det (A := A₀) (by rw [d₀]; norm_num)
  have u₁ := isUnit_of_det (A := A₁) (by rw [d₁]; norm_num)
  have u₂ := isUnit_of_det (A := A₂) (by rw [d₂]; norm_num)
  have u₃ := isUnit_of_det (A := A₃) (by rw [d₃]; norm_num)
  have m₀ : minor A₀ 1 (by omega) = 1 ∧ minor A₀ 2 (by omega) = -2 :=
    ⟨by rw [minor_one]; rfl, d₀⟩
  have m₁ : minor A₁ 1 (by omega) = 0 := by rw [minor_one]; rfl
  have m₂ : minor A₂ 1 (by omega) = 1 ∧ minor A₂ 2 (by omega) = 0 :=
    ⟨by rw [minor_one]; rfl, by rw [minor_two]; simp [A₂]⟩
  have m₃ : minor A₃ 1 (by omega) = 2 ∧ minor A₃ 2 (by omega) = 6 ∧
      minor A₃ 3 (by omega) = 36 :=
    ⟨by rw [minor_one]; rfl, by rw [minor_two]; simp [A₃]; norm_num, d₃⟩
  refine ⟨⟨u₀, u₁, u₂, u₃⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨m₀, m₁, m₂, m₃⟩, ⟨rfl, ?_⟩,
    fun K _ n hn A a => (lu_minors hn a).1⟩
  · refine (lu_minors (by omega) u₀).1.2 fun k hk h => ?_
    interval_cases k
    · rw [m₀.1]; norm_num
    · rw [m₀.2]; norm_num
  · exact fun h => (lu_minors (by omega) u₁).1.1 h 1 (by omega) le_rfl m₁
  · exact fun h => (lu_minors (by omega) u₂).1.1 h 2 (by omega) (by omega) m₂.2
  · refine (lu_minors (by omega) u₃).1.2 fun k hk h => ?_
    interval_cases k
    · rw [m₃.1]; norm_num
    · rw [m₃.2.1]; norm_num
    · rw [m₃.2.2]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A₂, updateRow_apply]

section Down

variable {K : Type*} [Field K] {n : ℕ}

/-- One step of clearing downwards: a multiple of a row is subtracted from a lower row. -/
def Down (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (i j : Fin n) (c : K), j < i ∧ B = A.updateRow i (A i - c • A j)

/-- `B` is reached from `A` by clearing downwards, in any number of steps. -/
def ClearsTo (A B : Matrix (Fin n) (Fin n) K) : Prop := Relation.ReflTransGen Down A B

/-- Adding `c` times row `j` to row `i` is the product with a matrix on the left. -/
lemma transvection_mul_eq {R ι m : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (i j : ι) (c : R)
    (A : Matrix ι m R) : transvection i j c * A = A.updateRow i (A i + c • A j) := by
  ext a b
  by_cases h : a = i
  · subst h
    simp
  · simp [h]

/-- Clearing downwards changes the determinant of no upper left block. -/
theorem minor_clearsTo {A B : Matrix (Fin n) (Fin n) K} (h : ClearsTo A B) (k : ℕ) (hk : k ≤ n) :
    minor B k hk = minor A k hk := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := s
    rw [← ih, sub_eq_add_neg, ← neg_smul, ← transvection_mul_eq]
    refine minor_mul ⟨fun a b hab => ?_, fun a => ?_⟩ _ k hk
    · have h2 : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hij hab.not_gt
      simp [transvection, hab.ne, h2]
    · have h2 : ¬ (i = a ∧ j = a) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ hij
      simp [transvection, h2]

/-- In an upper triangular matrix the determinant of the block with `k` rows is the product of the
first `k` diagonal entries. -/
theorem minor_upper {U : Matrix (Fin n) (Fin n) K} (h : U.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    minor U k hk = ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) :=
  minor_prod (L := 1) ⟨fun i j (a : i < j) => one_apply_ne a.ne, fun _ => one_apply_eq _, h,
    one_mul U⟩ k hk

end Down

/-- Drill `dev.lin.pivot.lu.factorisation/pivots-from-corners`. Let `A` have three rows and three
columns over a field in which `6` is not `0`, for instance over the rational numbers, and let the
determinants of its upper left blocks be `2`, `6`, `-12`. If one clears downwards, in any order of the
steps, and arrives at a triangular matrix, then its diagonal entries, the pivots, are `2`, `3`, `-2`.
One can arrive there. There is such a matrix `A`.
Then the reasons, for matrices of every size over every field: the steps change no determinant of an
upper left block, and at the end the determinant of the block with `k` rows is the product of the first
`k` pivots. -/
theorem pivots_from_corners :
    (∀ (K : Type*) [Field K], (6 : K) ≠ 0 → ∀ A : Matrix (Fin 3) (Fin 3) K,
      minor A 1 (by omega) = 2 → minor A 2 (by omega) = 6 → minor A 3 (by omega) = -12 →
      (∀ U, ClearsTo A U → U.IsUpperTriangular → U 0 0 = 2 ∧ U 1 1 = 3 ∧ U 2 2 = -2) ∧
      ∃ U, ClearsTo A U ∧ U.IsUpperTriangular) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      minor A 1 (by omega) = 2 ∧ minor A 2 (by omega) = 6 ∧ minor A 3 (by omega) = -12) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), ClearsTo A B →
      (∀ k hk, minor B k hk = minor A k hk) ∧
      (B.IsUpperTriangular →
        ∀ k hk, minor A k hk = ∏ i : Fin k, B (Fin.castLE hk i) (Fin.castLE hk i))) ∧
    ((6 / 2 : ℚ) = 3 ∧ (-12 / 6 : ℚ) = -2) := by
  refine ⟨fun K _ six A h1 h2 h3 => ⟨fun U c u => ?_, ?_⟩, ?_, fun K _ n A B h =>
    ⟨minor_clearsTo h, fun u k hk => by rw [← minor_clearsTo h, minor_upper u]⟩, by norm_num⟩
  · have two : (2 : K) ≠ 0 := fun z => six (by linear_combination 3 * z)
    rw [← minor_clearsTo c, minor_upper u] at h1 h2 h3
    have e1 : U 0 0 = 2 := by simpa using h1
    have e2 : U 0 0 * U 1 1 = 6 := by simpa [Fin.prod_univ_two] using h2
    have e3 : U 0 0 * U 1 1 * U 2 2 = -12 := by simpa [Fin.prod_univ_three] using h3
    refine ⟨e1, mul_left_cancel₀ two ?_, mul_left_cancel₀ six ?_⟩
    · rw [← e1, e2, e1]; norm_num
    · rw [← e2, e3, e2]; norm_num
  · have two : (2 : K) ≠ 0 := fun z => six (by linear_combination 3 * z)
    have a : A 0 0 = 2 := by rw [minor_one] at h1; exact h1
    have b : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 6 := by rw [minor_two] at h2; exact h2
    -- the first column is cleared, and then the second
    let B := A.updateRow 1 (A 1 - (A 1 0 / 2) • A 0)
    let C := B.updateRow 2 (B 2 - (A 2 0 / 2) • B 0)
    let D := C.updateRow 2 (C 2 - (C 2 1 / C 1 1) • C 1)
    have c11 : C 1 1 ≠ 0 := by
      have e : (2 : K) * C 1 1 = 6 := by
        rw [← b, a]
        simp [C, B, updateRow_apply]
        field_simp
      intro z
      rw [z, mul_zero] at e
      exact six e.symm
    have c10 : C 1 0 = 0 := by simp [C, B, updateRow_apply, a, two]
    have c20 : C 2 0 = 0 := by simp [C, B, updateRow_apply, a, two]
    refine ⟨D, ((Relation.ReflTransGen.single ⟨1, 0, _, by decide, rfl⟩).tail
      ⟨2, 0, _, by decide, rfl⟩).tail ⟨2, 1, _, by decide, rfl⟩, ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | simp [D, updateRow_apply, c10, c20, c11]
  · refine ⟨!![2, 0, 0; 0, 3, 0; 0, 0, -2], ?_, ?_, ?_⟩
    · rw [minor_one]; rfl
    · rw [minor_two]; simp; norm_num
    · rw [minor_full]; simp [det_fin_three]; norm_num

/-! ### Exchange and keep the record -/

/-- Drill `dev.lin.pivot.lu.factorisation/record-after-an-exchange`, over every field. `P` exchanges the
last two rows. `PA` has exactly one factorisation `LU`, and in it `l₂₁ = 3`, `l₃₁ = 2`, `l₃₂ = 0`; the
determinant of `A` is `-3`. Then the steps of the explanation: the multipliers `2` and `3` leave the
rows `(0, 0, 3)` and `(0, 1, 1)`, and after the exchange the matrix is triangular. Its diagonal has the
product `3`, and `P` has the determinant `-1`.
Last, the rule of the note for every matrix with three rows: if the multipliers `x`, `y` stand in front
of the last two rows, then after an exchange of these rows they stand there as `y`, `x`, with the same
ones on the diagonal. -/
theorem record_after_an_exchange (K : Type*) [Field K] :
    let A : Matrix (Fin 3) (Fin 3) K := !![1, 2, 1; 2, 4, 5; 3, 7, 4]
    let P : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    (P * A = !![1, 2, 1; 3, 7, 4; 2, 4, 5] ∧ ∃ L U, LU (P * A) L U) ∧
    (∀ L U, LU (P * A) L U → L 1 0 = 3 ∧ L 2 0 = 2 ∧ L 2 1 = 0) ∧
    A.det = -3 ∧
    (∀ L U, LU (P * A) L U ↔
      L = !![1, 0, 0; 3, 1, 0; 2, 0, 1] ∧ U = !![1, 2, 1; 0, 1, 1; 0, 0, 3]) ∧
    (let B := (A.updateRow 1 (A 1 - (2 : K) • A 0)).updateRow 2 (A 2 - (3 : K) • A 0);
      B = !![1, 2, 1; 0, 0, 3; 0, 1, 1] ∧ P * B = !![1, 2, 1; 0, 1, 1; 0, 0, 3]) ∧
    P.det = -1 ∧
    (∀ (x y : K) (B : Matrix (Fin 3) (Fin 3) K),
      P * (!![1, 0, 0; x, 1, 0; y, 0, 1] * B) = !![1, 0, 0; y, 1, 0; x, 0, 1] * (P * B)) := by
  intro A P
  have hPA : P * A = !![1, 2, 1; 3, 7, 4; 2, 4, 5] := by
    simp [P, A]
  have key : ∀ L U, LU (P * A) L U ↔
      L = !![1, 0, 0; 3, 1, 0; 2, 0, 1] ∧ U = !![1, 2, 1; 0, 1, 1; 0, 0, 3] := by
    intro L U
    refine lu_three_unique one_ne_zero one_ne_zero ?_
    rw [hPA]
    norm_num
  refine ⟨⟨hPA, _, _, (key _ _).2 ⟨rfl, rfl⟩⟩, fun L U h => ?_, ?_, key, ?_, ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := (key L U).1 h
    exact ⟨rfl, rfl, rfl⟩
  · simp [A, det_fin_three]; norm_num
  · intro B
    have hB : B = !![1, 2, 1; 0, 0, 3; 0, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, A, updateRow_apply] <;> norm_num
    refine ⟨hB, ?_⟩
    rw [hB]
    simp [P]
  · simp [P, det_fin_three]
  · intro x y B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    simp [P]

/-! ### None, one, or many -/

section Ways

variable {K : Type*} [Field K]

/-- If the first column is zero, any number `x` can stand below the diagonal of `L`. -/
lemma ways_zero (b d x : K) : LU !![0, b; 0, d] !![1, 0; x, 1] !![0, b; 0, d - x * b] :=
  (lu_two_iff _ _ _).2 ⟨x, 0, b, d - x * b, rfl, rfl, by simp⟩

/-- The matrix with four entries `1` has exactly one pair of factors. -/
lemma ways_one (L U : Matrix (Fin 2) (Fin 2) K) :
    LU !![1, 1; 1, 1] L U ↔ L = !![1, 0; 1, 1] ∧ U = !![1, 1; 0, 0] := by
  constructor
  · intro h
    obtain ⟨x, a, b, d, rfl, rfl, q⟩ := (lu_two_iff _ _ _).1 h
    have g00 : 1 = a := congrFun (congrFun q 0) 0
    have g01 : 1 = b := congrFun (congrFun q 0) 1
    have g10 : 1 = x * a := congrFun (congrFun q 1) 0
    have g11 : 1 = x * b + d := congrFun (congrFun q 1) 1
    subst g00 g01
    obtain rfl : x = 1 := by simpa using g10.symm
    obtain rfl : d = 0 := by simpa using g11
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (lu_two_iff _ _ _).2 ⟨1, 1, 1, 0, rfl, rfl, by simp⟩

end Ways

/-- Drill `dev.lin.pivot.lu.factorisation/more-than-one-way`. The four matrices over the rational
numbers have more than one, exactly one, no, and more than one pair of factors `L`, `U`.
Then the reasons, over every field: if the first column of a matrix with two rows and two columns is
zero, every number `x` can stand below the diagonal of `L`; for the first matrix `U` then has the rows
`(0, 1)`, `(0, 1 - x)`. For the second the only factors have `x = 1` and `U` with the rows `(1, 1)`,
`(0, 0)`, although this matrix is not invertible. The third has no factors, although it is
invertible. -/
theorem more_than_one_way :
    (let ways : Matrix (Fin 2) (Fin 2) ℚ →
        Set (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
        fun A => {p | LU A p.1 p.2};
      (ways !![0, 1; 0, 1]).Nontrivial ∧ (∃! p, p ∈ ways !![1, 1; 1, 1]) ∧
      ways !![0, 1; 1, 0] = ∅ ∧ (ways !![0, 0; 0, 0]).Nontrivial) ∧
    (∀ (K : Type*) [Field K],
      (∀ b d x : K, LU !![0, b; 0, d] !![1, 0; x, 1] !![0, b; 0, d - x * b]) ∧
      (∀ x : K, LU !![0, 1; 0, 1] !![1, 0; x, 1] !![0, 1; 0, 1 - x]) ∧
      (∀ L U : Matrix (Fin 2) (Fin 2) K,
        LU !![1, 1; 1, 1] L U ↔ L = !![1, 0; 1, 1] ∧ U = !![1, 1; 0, 0]) ∧
      ¬ IsUnit (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K) ∧
      (¬ ∃ L U : Matrix (Fin 2) (Fin 2) K, LU !![0, 1; 1, 0] L U) ∧
      IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) := by
  have two : ∀ b d : ℚ, ({p | LU !![0, b; 0, d] p.1 p.2} :
      Set (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)).Nontrivial := by
    intro b d
    refine ⟨(_, _), ways_zero b d 0, (_, _), ways_zero b d 1, fun h => ?_⟩
    have g : (0 : ℚ) = 1 := congrFun (congrFun (congrArg Prod.fst h) 1) 0
    exact zero_ne_one g
  refine ⟨⟨two 1 1, ⟨(_, _), (ways_one _ _).2 ⟨rfl, rfl⟩, fun p hp => ?_⟩, ?_, two 0 0⟩,
    fun K _ => ⟨ways_zero, fun x => by simpa using ways_zero 1 1 x, ways_one, ?_, noLU K, ?_⟩⟩
  · exact Prod.ext ((ways_one _ _).1 hp).1 ((ways_one _ _).1 hp).2
  · exact Set.eq_empty_of_forall_notMem fun p hp => noLU ℚ ⟨_, _, hp⟩
  · rw [isUnit_iff_isUnit_det, det_fin_two]
    simp
  · rw [isUnit_iff_isUnit_det, det_fin_two]
    simp

/-! ### Only additions -/

section Additions

variable {R : Type*} [CommRing R] {n : ℕ}

/-- One step: a multiple of one row is added to another row. The multiples are by elements of the ring
`R` that also holds the entries. -/
def Add (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (i j : Fin n) (c : R), i ≠ j ∧ B = A.updateRow i (A i + c • A j)

/-- `B` is reached from `A` by such steps alone. -/
def Reaches (A B : Matrix (Fin n) (Fin n) R) : Prop := Relation.ReflTransGen Add A B

lemma add_symm {A B : Matrix (Fin n) (Fin n) R} (h : Add A B) : Add B A := by
  obtain ⟨i, j, c, hij, rfl⟩ := h
  refine ⟨i, j, -c, hij, ?_⟩
  ext a b
  by_cases ha : a = i
  · subst ha
    simp [updateRow_ne hij.symm]
  · simp [ha]

/-- The steps can be undone. -/
theorem reaches_symm {A B : Matrix (Fin n) (Fin n) R} (h : Reaches A B) : Reaches B A := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact Relation.ReflTransGen.head (add_symm s) ih

/-- The steps do not change the determinant. -/
theorem det_reaches {A B : Matrix (Fin n) (Fin n) R} (h : Reaches A B) : B.det = A.det := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := s
    rw [det_updateRow_add_smul_self _ hij, ih]

end Additions

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- Six additions multiply row `i` by `c` and row `j` by the inverse of `c`. -/
lemma reaches_diag {i j : Fin n} (hij : i ≠ j) {c : K} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    Reaches A ((SpecialLinearGroup.diag2n hij c hc).val * A) := by
  have tr : ∀ {i j : Fin n} (_ : i ≠ j) (c : K) (A : Matrix (Fin n) (Fin n) K),
      Reaches A (transvection i j c * A) := fun hij c A =>
    .single ⟨_, _, c, hij, transvection_mul_eq _ _ c A⟩
  have e : (SpecialLinearGroup.diag2n hij c hc).val * A =
      transvection i j c * (transvection j i (-c⁻¹) * (transvection i j c *
        (transvection i j (-1) * (transvection j i 1 * (transvection i j (-1) * A))))) := by
    rw [SpecialLinearGroup.diag2n_coe]
    ext a b
    rw [diagonal_mul]
    by_cases ai : a = i
    · subst ai
      simp [hij, hij.symm]
      field_simp
      ring
    · by_cases aj : a = j
      · subst aj
        simp [hij, hij.symm]
        field_simp
        ring
      · simp [ai, aj]
  rw [e]
  exact ((((tr hij _ _).trans (tr hij.symm _ _)).trans (tr hij _ _)).trans (tr hij _ _)).trans
    ((tr hij.symm _ _).trans (tr hij _ _))

/-- Multiplying by a matrix of determinant `1` on the left can be done by additions of rows. -/
lemma reaches_special (M : SpecialLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    Reaches A (M.val * A) := by
  rcases subsingleton_or_nontrivial (Fin n) with h | h
  · obtain rfl : M = 1 := Subsingleton.elim _ _
    have e : (1 : SpecialLinearGroup (Fin n) K).val * A = A := Matrix.one_mul A
    rw [e]
    exact Relation.ReflTransGen.refl
  · have tr : ∀ (i j : Fin n) (hij : i ≠ j) (c : K) (A : Matrix (Fin n) (Fin n) K),
        Reaches A ((SpecialLinearGroup.transvection hij c).val * A) := fun i j hij c A =>
      .single ⟨i, j, c, hij, transvection_mul_eq i j c A⟩
    have mul : ∀ M N : SpecialLinearGroup (Fin n) K,
        (∀ A : Matrix (Fin n) (Fin n) K, Reaches A (M.val * A)) →
        (∀ A : Matrix (Fin n) (Fin n) K, Reaches A (N.val * A)) →
        ∀ A : Matrix (Fin n) (Fin n) K, Reaches A ((M * N).val * A) := by
      intro M N hM hN A
      have e : (M * N).val * A = M.val * (N.val * A) := Matrix.mul_assoc _ _ _
      rw [e]
      exact (hN A).trans (hM _)
    refine SpecialLinearGroup.diagonal_transvection_induction'
      (fun M => ∀ A : Matrix (Fin n) (Fin n) K, Reaches A (M.val * A)) M ?_ tr mul A
    intro i j hij c hc
    exact fun A => reaches_diag hij hc A

/-- Over a field, one invertible matrix is reached from another by additions of rows exactly when the
two have the same determinant. -/
theorem reaches_iff {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) (B : Matrix (Fin n) (Fin n) K) :
    Reaches A B ↔ B.det = A.det := by
  refine ⟨det_reaches, fun h => ?_⟩
  have u : IsUnit A.det := hA.isUnit
  have d : (B * A⁻¹).det = 1 := by
    rw [det_mul, h, ← det_mul, mul_nonsing_inv A u, det_one]
  simpa [Matrix.mul_assoc, nonsing_inv_mul A u] using reaches_special ⟨B * A⁻¹, d⟩ A

lemma reaches_six (six : (6 : K) ≠ 0) :
    Reaches (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) K) !![6, 0; 0, 1] := by
  have d : (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) K).det = 6 := by
    rw [det_fin_two_of]; norm_num
  exact (reaches_iff (by rwa [d]) _).2 (by rw [d, det_fin_two_of]; norm_num)

end Field

/-- Drill `dev.lin.pivot.lu.factorisation/reach-by-additions`. With rational multiples, the matrix with
the rows `(2, 0)`, `(0, 3)` can be turned into the one with the rows `(6, 0)`, `(0, 1)`, and so over
every field in which `6` is not `0`.
The reasons: both have the determinant `6`. Over every field, every invertible matrix can be brought to
the diagonal matrix with the entries `1, …, 1, d`, where `d` is its determinant. The steps can be
undone, and they never change the determinant, over any commutative ring. So one invertible matrix over
a field can be turned into another exactly when the determinants are equal.
The multiples have to be allowed to be fractions: with whole multiples alone it is impossible. -/
theorem reach_by_additions :
    Reaches (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℚ) !![6, 0; 0, 1] ∧
    (∀ (K : Type*) [Field K], (6 : K) ≠ 0 →
      Reaches (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) K) !![6, 0; 0, 1]) ∧
    ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℚ).det = 6 ∧
      (!![6, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det = 6) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K), A.det ≠ 0 →
      Reaches A (diagonal (Function.update 1 (Fin.last n) A.det))) ∧
    (∀ (R : Type*) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), Reaches A B →
      Reaches B A ∧ B.det = A.det) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A.det ≠ 0 →
      (Reaches A B ↔ B.det = A.det)) ∧
    ¬ Reaches (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ) !![6, 0; 0, 1] := by
  refine ⟨reaches_six (by norm_num), fun K _ => reaches_six, ⟨by rw [det_fin_two_of]; norm_num,
    by rw [det_fin_two_of]; norm_num⟩, fun K _ n A hA => (reaches_iff hA _).2 ?_,
    fun R _ n A B h => ⟨reaches_symm h, det_reaches h⟩, fun K _ n A B hA => reaches_iff hA B, ?_⟩
  · rw [det_diagonal, Fin.prod_univ_castSucc]
    simp
  · intro h
    -- every entry of the second column stays a multiple of `3`
    have inv : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, Reaches !![2, 0; 0, 3] B → ∀ i, 3 ∣ B i 1 := by
      intro B hB
      induction hB with
      | refl => intro i; fin_cases i <;> simp
      | tail _ s ih =>
        obtain ⟨i, j, c, -, rfl⟩ := s
        intro a
        by_cases ha : a = i
        · subst ha
          simpa using dvd_add (ih a) ((ih j).mul_left c)
        · simpa [ha] using ih a
    have := inv _ h 1
    norm_num at this

end Arche.Drills.Items.Factorisation
