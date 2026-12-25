import Arche.Lessons.First.L1Bases.Maps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The matrix of a linear map

Certificates of `lin.bases.matrix-laws.proof`, `lin.bases.change.proof`, `lin.bases.eg-shift`,
`lin.bases.false-one-basis.witness` and `x.lin.bases.mirror.solution`. Mathlib's `LinearMap.toMatrix` is
not used: the matrix is written down column by column, and the laws are proved from the definition.
The column `[v]_b` of the coordinates is `b.repr v`. Bases have finite index types.
-/

open Set Function Submodule Module Matrix

namespace Arche.Lessons.First.L1Bases.Matrices

variable {K V Y Z n m l : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype l]

/-- `[T]_{c,b}`, the matrix whose `j`-th column is `[T(b_j)]_c` (`lin.bases.matrix`). -/
noncomputable def mat {K V Y n m : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    (c : Basis m K Y) (b : Basis n K V) (T : V →ₗ[K] Y) : Matrix m n K :=
  fun i j => c.repr (T (b j)) i

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- The entries are determined by `T(b_j) = ∑ a_ij c_i`. -/
lemma mat_eq_iff (c : Basis m K Y) (b : Basis n K V) (T : V →ₗ[K] Y) (A : Matrix m n K) :
    mat c b T = A ↔ ∀ j, T (b j) = ∑ i, A i j • c i := by
  constructor
  · rintro rfl j
    exact (c.sum_repr (T (b j))).symm
  · intro h
    ext i j
    change c.repr (T (b j)) i = A i j
    rw [h j, c.repr_sum_self]

/-! ### The laws -/

omit [DecidableEq n] [DecidableEq m] in
/-- Step 1: `T(v) = ∑_i (∑_j a_ij x_j) c_i`. -/
lemma coordinates (b : Basis n K V) (c : Basis m K Y) (T : V →ₗ[K] Y) (v : V) :
    ⇑(c.repr (T v)) = mat c b T *ᵥ ⇑(b.repr v) := by
  have expand : T v = ∑ i, (∑ j, mat c b T i j * b.repr v j) • c i := by
    calc T v = T (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
      _ = ∑ j, b.repr v j • T (b j) := by simp only [map_sum, map_smul]
      _ = ∑ j, b.repr v j • ∑ i, mat c b T i j • c i := by
        simp only [← (mat_eq_iff c b T _).mp rfl]
      _ = ∑ i, (∑ j, mat c b T i j * b.repr v j) • c i := by
        simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  rw [expand, c.repr_sum_self]
  rfl

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- Step 2: the columns of `S + rT`. -/
lemma mat_add_smul (b : Basis n K V) (c : Basis m K Y) (S T : V →ₗ[K] Y) (r : K) :
    mat c b (S + r • T) = mat c b S + r • mat c b T := by
  ext i j
  simp [mat]

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- Step 2: a matrix prescribes the images of the basis vectors, and one linear map has them. -/
lemma mat_bijective (b : Basis n K V) (c : Basis m K Y) :
    Bijective (mat c b : (V →ₗ[K] Y) → Matrix m n K) := by
  have ext := Maps.free_step1 b.linearIndependent b.span_eq Y
  constructor
  · intro S T h
    refine ext.1 (funext fun j => ?_)
    exact ((mat_eq_iff c b S _).mp h j).trans ((mat_eq_iff c b T _).mp rfl j).symm
  · intro A
    obtain ⟨T, hT⟩ := ext.2 fun j => ∑ i, A i j • c i
    exact ⟨T, (mat_eq_iff c b T A).mpr fun j => congrFun hT j⟩

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- Step 3: the `j`-th columns of both sides. -/
lemma mat_comp (b : Basis n K V) (c : Basis m K Y) (d : Basis l K Z) (T : V →ₗ[K] Y) (S : Y →ₗ[K] Z) :
    mat d b (S ∘ₗ T) = mat d c S * mat c b T := by
  ext i j
  exact congrFun (coordinates c d S (T (b j))) i

omit [Fintype n] in
lemma mat_id (b : Basis n K V) : mat b b LinearMap.id = 1 := by
  ext i j
  simp [mat, Matrix.one_apply, Finsupp.single_apply]

/-- Step 4, first half: the matrix of the inverse is a two-sided inverse. -/
lemma mat_symm (b : Basis n K V) (c : Basis m K Y) (e : V ≃ₗ[K] Y) :
    mat b c (e.symm : Y →ₗ[K] V) * mat c b (e : V →ₗ[K] Y) = 1 ∧
    mat c b (e : V →ₗ[K] Y) * mat b c (e.symm : Y →ₗ[K] V) = 1 := by
  constructor
  · rw [← mat_comp, ← mat_id b]
    exact congrArg _ (LinearMap.ext e.symm_apply_apply)
  · rw [← mat_comp, ← mat_id c]
    exact congrArg _ (LinearMap.ext e.apply_symm_apply)

/-- Step 4, second half: a two-sided inverse is the matrix of a map, and this map is the inverse. -/
lemma of_inverse (b : Basis n K V) (c : Basis m K Y) (T : V →ₗ[K] Y) (B : Matrix n m K)
    (h : B * mat c b T = 1) (h' : mat c b T * B = 1) :
    ∃ e : V ≃ₗ[K] Y, (e : V →ₗ[K] Y) = T ∧ B = mat b c (e.symm : Y →ₗ[K] V) := by
  obtain ⟨S, rfl⟩ := (mat_bijective c b).2 B
  have left : S ∘ₗ T = LinearMap.id :=
    (mat_bijective b b).1 (by rw [mat_comp b c b, h, mat_id])
  have right : T ∘ₗ S = LinearMap.id :=
    (mat_bijective c c).1 (by rw [mat_comp c b c, h', mat_id])
  exact ⟨LinearEquiv.ofLinearMap T S right left, rfl, rfl⟩

/-- Certifies `lin.bases.matrix-laws.proof`: parts (a), (b), (c) and (d), for the matrix `mat c b T` with
the entries `[T(b_j)]_c` at the place `i` (first clause). -/
theorem matrix_laws (b : Basis n K V) (c : Basis m K Y) (d : Basis l K Z) :
    (∀ (T : V →ₗ[K] Y) i j, mat c b T i j = c.repr (T (b j)) i) ∧
    (∀ (T : V →ₗ[K] Y) v, ⇑(c.repr (T v)) = mat c b T *ᵥ ⇑(b.repr v)) ∧
    (∃ Φ : (V →ₗ[K] Y) ≃ₗ[K] Matrix m n K, ∀ T, Φ T = mat c b T) ∧
    ((∀ (T : V →ₗ[K] Y) (S : Y →ₗ[K] Z), mat d b (S ∘ₗ T) = mat d c S * mat c b T) ∧
      mat b b LinearMap.id = 1) ∧
    ∀ T : V →ₗ[K] Y,
      ((∃ e : V ≃ₗ[K] Y, (e : V →ₗ[K] Y) = T) ↔
        ∃ B : Matrix n m K, B * mat c b T = 1 ∧ mat c b T * B = 1) ∧
      ∀ B : Matrix n m K, B * mat c b T = 1 → mat c b T * B = 1 →
        ∀ e : V ≃ₗ[K] Y, (e : V →ₗ[K] Y) = T → B = mat b c (e.symm : Y →ₗ[K] V) := by
  refine ⟨fun _ _ _ => rfl, coordinates b c, ?_, ⟨mat_comp b c d, mat_id b⟩, fun T => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · let φ : (V →ₗ[K] Y) →ₗ[K] Matrix m n K :=
      { toFun := mat c b
        map_add' := fun S T => by simpa using mat_add_smul b c S T 1
        map_smul' := fun r T => by ext i j; simp [mat] }
    exact ⟨LinearEquiv.ofBijective φ (mat_bijective b c), fun _ => rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨_, mat_symm b c e⟩
  · rintro ⟨B, h, h'⟩
    obtain ⟨e, he, -⟩ := of_inverse b c T B h h'
    exact ⟨e, he⟩
  · intro B h h' e he
    obtain ⟨e', he', hB⟩ := of_inverse b c T B h h'
    have : e' = e := LinearEquiv.toLinearMap_injective (he'.trans he.symm)
    rw [hB, this]

/-! ### Change of basis -/

/-- Step 1: `P = [id]_{b,b'}` is invertible with the inverse `[id]_{b',b}`. -/
lemma change_inverse (b b' : Basis n K V) :
    IsUnit (mat b b' LinearMap.id) ∧ (mat b b' LinearMap.id)⁻¹ = mat b' b LinearMap.id := by
  obtain ⟨h, h'⟩ := mat_symm b' b (LinearEquiv.refl K V)
  exact ⟨IsUnit.of_mul_eq_one _ h', Matrix.inv_eq_right_inv h'⟩

omit [DecidableEq n] in
/-- Step 2: the product rule for `id ∘ T ∘ id`. -/
lemma change_map (b b' : Basis n K V) (c c' : Basis m K Y) (T : V →ₗ[K] Y) :
    mat c' b' T = (mat c c' LinearMap.id)⁻¹ * mat c b T * mat b b' LinearMap.id := by
  rw [(change_inverse c c').2, ← mat_comp, ← mat_comp]
  rfl

/-- Step 3: the vectors `∑_i p_ij b_i` are the images of a basis under an isomorphism. -/
lemma change_exists (b : Basis n K V) (P : Matrix n n K) (hP : IsUnit P) :
    ∃ b' : Basis n K V, (∀ j, b' j = ∑ i, P i j • b i) ∧ P = mat b b' LinearMap.id := by
  obtain ⟨T, hT⟩ := (mat_bijective b b).2 P
  obtain ⟨Q, h, h'⟩ := isUnit_iff_exists.mp hP
  obtain ⟨e, he, -⟩ := of_inverse b b T Q (by rw [hT, h']) (by rw [hT, h])
  have basis := (Maps.map_on_basis b T).2.2.mp ⟨e, he⟩
  have value : ∀ j, Basis.mk basis.1 basis.2.ge j = ∑ i, P i j • b i := fun j =>
    (Basis.mk_apply _ _ j).trans ((mat_eq_iff b b T P).mp hT j)
  exact ⟨Basis.mk basis.1 basis.2.ge, value, ((mat_eq_iff b _ LinearMap.id P).mpr value).symm⟩

/-- Certifies `lin.bases.change.proof`: parts (a), (b) with its special case, and (c). Here
`P = mat b b' id` and `Q = mat c c' id`, where `mat b b' id` has the entries `[b'_j]_b` at the place `i`. -/
theorem change (b b' : Basis n K V) (c c' : Basis m K Y) :
    (∀ i j, mat b b' LinearMap.id i j = b.repr (b' j) i) ∧
    (IsUnit (mat b b' LinearMap.id) ∧
      (∀ v, ⇑(b.repr v) = mat b b' LinearMap.id *ᵥ ⇑(b'.repr v)) ∧
      ∀ v, ⇑(b'.repr v) = (mat b b' LinearMap.id)⁻¹ *ᵥ ⇑(b.repr v)) ∧
    ((∀ T : V →ₗ[K] Y,
        mat c' b' T = (mat c c' LinearMap.id)⁻¹ * mat c b T * mat b b' LinearMap.id) ∧
      ∀ T : V →ₗ[K] V,
        mat b' b' T = (mat b b' LinearMap.id)⁻¹ * mat b b T * mat b b' LinearMap.id) ∧
    ∀ P : Matrix n n K, IsUnit P →
      ∃ b'' : Basis n K V, (∀ j, b'' j = ∑ i, P i j • b i) ∧ P = mat b b'' LinearMap.id := by
  refine ⟨fun _ _ => rfl, ⟨(change_inverse b b').1, coordinates b' b LinearMap.id, fun v => ?_⟩,
    ⟨change_map b b' c c', change_map b b' b b'⟩, change_exists b⟩
  rw [(change_inverse b b').2]
  exact coordinates b b' LinearMap.id v

/-! ### The shift of a polynomial -/

section Shift
open Polynomial

/-- `1, x, x²` is a basis of the polynomials of degree at most `2`. -/
lemma monomials : ∃ b : Basis (Fin 3) ℚ (degreeLE ℚ 2), ∀ i, (b i : ℚ[X]) = X ^ (i : ℕ) := by
  have deg : degreeLE ℚ 2 = degreeLT ℚ 3 := (degreeLT_succ_eq_degreeLE (R := ℚ) (n := 2)).symm
  let e : degreeLE ℚ 2 ≃ₗ[ℚ] (Fin 3 → ℚ) := (LinearEquiv.ofEq _ _ deg).trans (degreeLTEquiv ℚ 3)
  have he : ∀ p i, e p i = (p : ℚ[X]).coeff i := fun _ _ => rfl
  refine ⟨Basis.ofEquivFun e, fun i => ?_⟩
  have mem : (X : ℚ[X]) ^ (i : ℕ) ∈ degreeLE ℚ 2 := by
    rw [mem_degreeLE, degree_X_pow]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have : Basis.ofEquivFun e i = ⟨X ^ (i : ℕ), mem⟩ := by
    apply e.injective
    rw [Basis.coe_ofEquivFun, e.apply_symm_apply]
    ext k
    rw [he, coeff_X_pow, Pi.single_apply]
    simp only [Fin.ext_iff]
  rw [this]

/-- `T(p) = p(x+1)` as a linear map on the polynomials of degree at most `2`. -/
lemma shift_exists : ∃ T : degreeLE ℚ 2 →ₗ[ℚ] degreeLE ℚ 2,
    ∀ p, (T p : ℚ[X]) = (p : ℚ[X]).comp (X + 1) := by
  let S : ℚ[X] →ₗ[ℚ] ℚ[X] := (aeval (X + 1 : ℚ[X])).toLinearMap
  have hS : ∀ p, S p = p.comp (X + 1) := fun p => by simp [S, Polynomial.comp, aeval_def]
  refine ⟨S.restrict fun p hp => ?_, fun p => hS p⟩
  rw [mem_degreeLE] at hp ⊢
  rw [hS, ← C_1]
  refine degree_le_of_natDegree_le ?_
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
  exact natDegree_le_of_degree_le hp

/-- Certifies `lin.bases.eg-shift`: the two bases, the two matrices `A` and `B`, the matrix `P` of the change
of basis, the product `AP = PB` and `B = P⁻¹AP`. -/
theorem shift :
    ∃ T : degreeLE ℚ 2 →ₗ[ℚ] degreeLE ℚ 2, (∀ p, (T p : ℚ[X]) = (p : ℚ[X]).comp (X + 1)) ∧
    ∃ b b' : Basis (Fin 3) ℚ (degreeLE ℚ 2),
      ((b 0 : ℚ[X]) = 1 ∧ (b 1 : ℚ[X]) = X ∧ (b 2 : ℚ[X]) = X ^ 2) ∧
      ((b' 0 : ℚ[X]) = 1 ∧ (b' 1 : ℚ[X]) = X ∧ (b' 2 : ℚ[X]) = C (1 / 2) * (X * (X - 1))) ∧
      mat b b T = !![1, 1, 1; 0, 1, 2; 0, 0, 1] ∧
      mat b' b' T = !![1, 1, 0; 0, 1, 1; 0, 0, 1] ∧
      mat b b' LinearMap.id = !![1, 0, 0; 0, 1, -1 / 2; 0, 0, 1 / 2] ∧
      mat b b T * mat b b' LinearMap.id = !![1, 1, 0; 0, 1, 1 / 2; 0, 0, 1 / 2] ∧
      mat b b' LinearMap.id * mat b' b' T = !![1, 1, 0; 0, 1, 1 / 2; 0, 0, 1 / 2] ∧
      mat b' b' T = (mat b b' LinearMap.id)⁻¹ * mat b b T * mat b b' LinearMap.id ∧
      mat b b T ≠ mat b' b' T := by
  obtain ⟨T, hT⟩ := shift_exists
  obtain ⟨b, hb⟩ := monomials
  have b0 : (b 0 : ℚ[X]) = 1 := by simpa using hb 0
  have b1 : (b 1 : ℚ[X]) = X := by simpa using hb 1
  have b2 : (b 2 : ℚ[X]) = X ^ 2 := by simpa using hb 2
  -- the second basis, from the invertible matrix `P`
  have unit : IsUnit (!![1, 0, 0; 0, 1, -1 / 2; 0, 0, 1 / 2] : Matrix (Fin 3) (Fin 3) ℚ) := by
    refine IsUnit.of_mul_eq_one !![1, 0, 0; 0, 1, 1; 0, 0, 2] ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨b', hb', hP⟩ := change_exists b _ unit
  have two : (C 2 : ℚ[X]) = 2 := rfl
  have half : (C 2⁻¹ : ℚ[X]) * 2 = 1 := by
    rw [← two, ← C_mul]
    norm_num
  have c0 : (b' 0 : ℚ[X]) = 1 := by simp [hb', Fin.sum_univ_three, b0]
  have c1 : (b' 1 : ℚ[X]) = X := by simp [hb', Fin.sum_univ_three, b1]
  have c2 : (b' 2 : ℚ[X]) = C (1 / 2) * (X * (X - 1)) := by
    simp only [hb', Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul, b0, b1, b2, smul_eq_C_mul]
    simp [neg_div]
    ring
  -- `T(1) = 1`, `T(x) = 1 + x`, `T(x²) = 1 + 2x + x²`
  have hA : mat b b T = !![1, 1, 1; 0, 1, 2; 0, 0, 1] := by
    rw [mat_eq_iff]
    intro j
    apply Subtype.ext
    rw [hT]
    fin_cases j <;> simp [Fin.sum_univ_three, b0, b1, b2, smul_eq_C_mul, two] <;> ring
  -- `T(q) = q + x`
  have hB : mat b' b' T = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
    rw [mat_eq_iff]
    intro j
    apply Subtype.ext
    rw [hT]
    fin_cases j
    · simp [Fin.sum_univ_three, c0]
    · simp [Fin.sum_univ_three, c0, c1, add_comm]
    · simp only [Fin.reduceFinMk, Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul, c0, c1, c2]
      simp only [mul_comp, C_comp, X_comp, sub_comp, one_comp]
      simp
      linear_combination (X : ℚ[X]) * half
  refine ⟨T, hT, b, b', ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, hA, hB, hP.symm, ?_, ?_, change_map b b' b b' T, ?_⟩
  · rw [hA, ← hP]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [hB, ← hP]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [hA, hB]
    intro h
    simpa using congrFun (congrFun h 0) 2

end Shift

/-! ### A map whose square is zero -/

/-- Certifies `lin.bases.false-one-basis.witness`, for every field: `T(x,y) = (y,0)` has square `0` and is not
`0`; in no finite basis is its matrix diagonal with entries `0` and `1`, so the claim is false; and with the
bases `(e₂,e₁)` and `(e₁,e₂)` its matrix is diagonal with the entries `1` and `0`. -/
theorem one_basis (K : Type*) [Field K] :
    ∃ T : (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ x y, T ![x, y] = ![y, 0]) ∧ T ∘ₗ T = 0 ∧ T ≠ 0 ∧
      (∀ (I : Type) [Fintype I] [DecidableEq I] (b : Basis I K (Fin 2 → K)),
        ¬ ((∀ i j, mat b b T i j = 0 ∨ mat b b T i j = 1) ∧ ∀ i j, i ≠ j → mat b b T i j = 0)) ∧
      ∃ b c : Basis (Fin 2) K (Fin 2 → K), ⇑b = ![![0, 1], ![1, 0]] ∧ ⇑c = ![![1, 0], ![0, 1]] ∧
        mat c b T = !![1, 0; 0, 0] := by
  let T : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }
  have hT : ∀ x y, T ![x, y] = ![y, 0] := fun _ _ => rfl
  have square : T ∘ₗ T = 0 := by
    ext v i
    fin_cases i <;> simp [T]
  have ne : T ≠ 0 := by
    intro h
    have := congrFun (LinearMap.congr_fun h ![0, 1]) 0
    simp [hT] at this
  refine ⟨T, hT, square, ne, ?_, ?_⟩
  · rintro I _ _ b ⟨entries, off⟩
    have idem : mat b b T * mat b b T = mat b b T := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [off i k hk.symm, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)]
      by_cases hij : i = j
      · subst hij
        rcases entries i i with h | h <;> simp [h]
      · rw [off i j hij, mul_zero]
    have zero : mat b b (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = 0 := by
      ext i j
      simp [mat]
    apply ne
    apply (mat_bijective b b).1
    rw [zero, ← idem, ← mat_comp, square, zero]
  · let c := Pi.basisFun K (Fin 2)
    let b := c.reindex (Equiv.swap 0 1)
    have hc : ⇑c = ![![1, 0], ![0, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [c]
    have hb : ⇑b = ![![0, 1], ![1, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b, c]
    refine ⟨b, c, hb, hc, (mat_eq_iff c b T _).mpr fun j => ?_⟩
    rw [hb, hc]
    fin_cases j <;> ext i <;> fin_cases i <;> simp [hT]

/-! ### The mirror -/

/-- Certifies `x.lin.bases.mirror.solution`. The vectors `u = (1,2)` and `w = (2,-1)` form a basis `β`, so
there is exactly one linear map `T` with `T(u) = u` and `T(w) = -w`. The answers: (a) its matrix in `β`; (b) its
matrix in the standard basis; (c) `T(1,0)`, and `T ∘ T = id` from each of the two matrices. -/
theorem mirror :
    (∃! T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), T ![1, 2] = ![1, 2] ∧ T ![2, -1] = -![2, -1]) ∧
    ∃ β : Basis (Fin 2) ℚ (Fin 2 → ℚ), ⇑β = ![![1, 2], ![2, -1]] ∧
    ∀ T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), T ![1, 2] = ![1, 2] → T ![2, -1] = -![2, -1] →
      mat β β T = !![1, 0; 0, -1] ∧
      mat (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) T = (1 / 5 : ℚ) • !![-3, 4; 4, 3] ∧
      T ![1, 0] = ![-3 / 5, 4 / 5] ∧
      mat β β T * mat β β T = 1 ∧
      mat (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) T *
        mat (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) T = 1 ∧
      T ∘ₗ T = LinearMap.id := by
  -- Step 1
  have ind : LinearIndependent ℚ ![(![1, 2] : Fin 2 → ℚ), ![2, -1]] := by
    rw [LinearIndependent.pair_iff]
    intro a c h
    have h0 : a + 2 * c = 0 := by simpa [mul_comm] using congrFun h 0
    have h1 : 2 * a - c = 0 := by simpa [mul_comm, sub_eq_add_neg] using congrFun h 1
    constructor <;> linarith
  have spans : span ℚ (range ![(![1, 2] : Fin 2 → ℚ), ![2, -1]]) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0 / 5) • ((![1, 2] : Fin 2 → ℚ) + (2 : ℚ) • ![2, -1]) +
        (v 1 / 5) • ((2 : ℚ) • ![1, 2] - ![2, -1]) := by
      ext i
      fin_cases i <;> simp <;> ring
    have hu := subset_span (R := ℚ) (mem_range_self (f := ![(![1, 2] : Fin 2 → ℚ), ![2, -1]]) 0)
    have hw := subset_span (R := ℚ) (mem_range_self (f := ![(![1, 2] : Fin 2 → ℚ), ![2, -1]]) 1)
    rw [hv]
    exact add_mem (smul_mem _ _ (add_mem hu (smul_mem _ _ hw)))
      (smul_mem _ _ (sub_mem (smul_mem _ _ hu) hw))
  let β := Basis.mk ind spans.ge
  have hβ : ⇑β = ![![1, 2], ![2, -1]] := Basis.coe_mk _ _
  constructor
  · obtain ⟨inj, surj⟩ := Maps.free_step1 ind spans (Fin 2 → ℚ)
    obtain ⟨T, hT⟩ := surj ![![1, 2], -![2, -1]]
    refine ⟨T, ⟨congrFun hT 0, congrFun hT 1⟩, fun S hS => inj (Eq.trans ?_ hT.symm)⟩
    ext i : 1
    fin_cases i
    · exact hS.1
    · exact hS.2
  refine ⟨β, hβ, fun T hu hw => ?_⟩
  let ε := Pi.basisFun ℚ (Fin 2)
  have hD : mat β β T = !![1, 0; 0, -1] := by
    rw [mat_eq_iff, hβ]
    intro j
    fin_cases j
    · simpa using hu
    · simpa using hw
  -- Step 2: `P² = 5I`, `D = P⁻¹AP` and `A = PDP⁻¹`
  have hP : mat ε β LinearMap.id = !![1, 2; 2, -1] := by
    ext i j
    change ε.repr (β j) i = _
    rw [hβ]
    fin_cases i <;> fin_cases j <;> simp [ε]
  have square : (!![1, 2; 2, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, 2; 2, -1] = (5 : ℚ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have right : (!![1, 2; 2, -1] : Matrix (Fin 2) (Fin 2) ℚ) * ((1 / 5 : ℚ) • !![1, 2; 2, -1]) = 1 := by
    rw [Matrix.mul_smul, square, smul_smul]
    norm_num
  have inverse : (!![1, 2; 2, -1] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ = (1 / 5 : ℚ) • !![1, 2; 2, -1] :=
    Matrix.inv_eq_right_inv right
  have hA : mat ε ε T = (1 / 5 : ℚ) • !![-3, 4; 4, 3] := by
    have conj := change_map ε β ε β T
    rw [hD, hP] at conj
    calc mat ε ε T
        = (!![1, 2; 2, -1] * !![1, 2; 2, -1]⁻¹) * mat ε ε T * (!![1, 2; 2, -1] * !![1, 2; 2, -1]⁻¹) := by
          rw [inverse, right, Matrix.one_mul, Matrix.mul_one]
      _ = !![1, 2; 2, -1] * (!![1, 2; 2, -1]⁻¹ * mat ε ε T * !![1, 2; 2, -1]) * !![1, 2; 2, -1]⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = !![1, 2; 2, -1] * !![1, 0; 0, -1] * ((1 / 5 : ℚ) • !![1, 2; 2, -1]) := by rw [← conj, inverse]
      _ = (1 / 5 : ℚ) • !![-3, 4; 4, 3] := by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  -- Step 3
  have DD : mat β β T * mat β β T = 1 := by
    rw [hD]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have AA : mat ε ε T * mat ε ε T = 1 := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hD, hA, ?_, DD, AA, ?_⟩
  · have e0 : ε 0 = ![1, 0] := by
      ext i
      fin_cases i <;> simp [ε]
    ext i
    have := congrFun (congrFun hA i) 0
    change T (ε 0) i = _ at this
    rw [← e0, this]
    fin_cases i <;> norm_num
  · apply (mat_bijective ε ε).1
    rw [mat_comp ε ε ε, AA, mat_id]

end Arche.Lessons.First.L1Bases.Matrices
