import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Two examples and one exercise on volumes: a matrix over three rings, multiplication as a linear
map, and the sums of neighbours in a circle of vectors. -/

open Matrix Module
namespace Arche.Lessons.First.L2Volume.Examples

/-! ### One matrix over three rings -/

/-- The matrix of the example, over any commutative ring. -/
def A (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![3, 1; 1, 2]

lemma det_A (R : Type*) [CommRing R] : (A R).det = 5 := by
  rw [A, det_fin_two_of]; norm_num

lemma mul_A {R : Type*} [CommRing R] (x : Fin 2 → R) :
    A R *ᵥ x = ![3 * x 0 + x 1, x 0 + 2 * x 1] := by
  ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]

/-- The columns that `A` reaches over the integers, as a subgroup. -/
def reached : AddSubgroup (Fin 2 → ℤ) := (A ℤ).mulVecLin.toAddMonoidHom.range

/-- The test `2b₁ - b₂` modulo 5. -/
def test : (Fin 2 → ℤ) →+ ZMod 5 where
  toFun b := ((2 * b 0 - b 1 : ℤ) : ZMod 5)
  map_zero' := by simp
  map_add' b c := by simp only [Pi.add_apply]; push_cast; ring

lemma five_mul (x b : Fin 2 → ℤ) (h : A ℤ *ᵥ x = b) :
    5 * x 0 = 2 * b 0 - b 1 ∧ 5 * x 1 = -b 0 + 3 * b 1 := by
  rw [mul_A] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> linarith

lemma second_test (b : Fin 2 → ℤ) (h : 5 ∣ 2 * b 0 - b 1) : 5 ∣ -b 0 + 3 * b 1 := by
  have e : 3 * (2 * b 0 - b 1) + (-b 0 + 3 * b 1) = 5 * b 0 := by ring
  exact (dvd_add_right (h.mul_left 3)).mp (e ▸ dvd_mul_right 5 (b 0))

lemma reached_iff (b : Fin 2 → ℤ) :
    (∃ x, A ℤ *ᵥ x = b) ↔ 5 ∣ 2 * b 0 - b 1 ∧ 5 ∣ -b 0 + 3 * b 1 := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨⟨x 0, (five_mul x b h).1.symm⟩, ⟨x 1, (five_mul x b h).2.symm⟩⟩
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨![p, q], ?_⟩
    rw [mul_A]
    ext i; fin_cases i <;> simp <;> linarith

lemma index_reached : reached.index = 5 := by
  have hk : reached = test.ker := by
    ext b
    rw [AddMonoidHom.mem_ker]
    change (∃ x, A ℤ *ᵥ x = b) ↔ ((2 * b 0 - b 1 : ℤ) : ZMod 5) = 0
    rw [reached_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => h.1, fun h => ⟨h, second_test b h⟩⟩
  have hs : test.range = ⊤ := by
    rw [AddMonoidHom.range_eq_top]
    intro z
    refine ⟨![0, -(z.val : ℤ)], ?_⟩
    simp [test]
  rw [hk, AddSubgroup.index_ker, hs]
  simp

/-- lin.volume.eg-remainders. -/
theorem remainders :
    (A ℤ).det = 5 ∧ (A ℤ).adjugate = !![2, -1; -1, 3] ∧
    -- over the integers
    (∀ z : ℤ, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, A ℤ * B = 1) ∧
    (∀ x : Fin 2 → ℤ, A ℤ *ᵥ x = 0 → x = 0) ∧
    (∀ x b : Fin 2 → ℤ, A ℤ *ᵥ x = b → (5 : ℤ) • x = (A ℤ).adjugate *ᵥ b ∧
      (A ℤ).adjugate *ᵥ b = ![2 * b 0 - b 1, -b 0 + 3 * b 1]) ∧
    (∀ b : Fin 2 → ℤ, (∃ x, A ℤ *ᵥ x = b) ↔ 5 ∣ 2 * b 0 - b 1 ∧ 5 ∣ -b 0 + 3 * b 1) ∧
    (∀ b : Fin 2 → ℤ, 3 * (2 * b 0 - b 1) + (-b 0 + 3 * b 1) = 5 * b 0 ∧
      (5 ∣ 2 * b 0 - b 1 → 5 ∣ -b 0 + 3 * b 1)) ∧
    (∀ b, b ∈ reached ↔ 5 ∣ 2 * b 0 - b 1) ∧ reached.index = 5 ∧
    -- modulo 5
    (A (ZMod 5)).det = 0 ∧ (![1, 2] : Fin 2 → ZMod 5) ≠ 0 ∧ A (ZMod 5) *ᵥ ![1, 2] = 0 ∧
    -- modulo 7
    (A (ZMod 7)).det * 3 = 1 ∧ IsUnit (A (ZMod 7)).det ∧
    (3 : ZMod 7) • (!![2, -1; -1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = !![6, 4; 4, 2] ∧
    A (ZMod 7) * !![6, 4; 4, 2] = 1 ∧ !![6, 4; 4, 2] * A (ZMod 7) = 1 := by
  have adjA : (A ℤ).adjugate = !![2, -1; -1, 3] := by rw [A, adjugate_fin_two_of]
  have inv7 : (A (ZMod 7)).det * 3 = 1 := by rw [det_A]; decide
  refine ⟨det_A ℤ, adjA, fun z => Int.isUnit_iff, ?_, ?_, ?_, reached_iff,
    fun b => ⟨by ring, second_test b⟩, ?_, index_reached, ?_, by decide, ?_, inv7,
    IsUnit.of_mul_eq_one _ inv7, by decide, by decide, by decide⟩
  · rintro ⟨B, h⟩
    have hd := congrArg det h
    rw [det_mul, det_one, det_A] at hd
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hd) with h | h <;> norm_num at h
  · intro x h
    obtain ⟨h0, h1⟩ := five_mul x 0 h
    simp at h0 h1
    ext i; fin_cases i <;> assumption
  · intro x b h
    have e : (A ℤ).adjugate *ᵥ b = ![2 * b 0 - b 1, -b 0 + 3 * b 1] := by
      rw [adjA]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    refine ⟨?_, e⟩
    rw [← h, mulVec_mulVec, adjugate_mul, det_A, smul_mulVec, one_mulVec]
  · intro b
    change (∃ x, A ℤ *ᵥ x = b) ↔ _
    rw [reached_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, second_test b h⟩⟩
  · rw [det_A]; decide
  · decide

/-! ### Multiplication by a number -/

/-- The real numbers `a + b√2` with rational `a`, `b`. -/
def V : Subalgebra ℚ ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    push_cast
    linear_combination (b * d : ℝ) * this
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  algebraMap_mem' q := ⟨q, 0, by simp⟩

/-- `a + b√2` as an element of `V`. -/
noncomputable def el (a b : ℚ) : V := ⟨a + b * √2, a, b, rfl⟩

lemma el_mul (a b c d : ℚ) : el a b * el c d = el (a * c + 2 * b * d) (a * d + b * c) := by
  apply Subtype.ext
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  change ((a : ℝ) + b * √2) * (c + d * √2) = _
  simp only [el]
  push_cast
  linear_combination (b * d : ℝ) * this

lemma el_add (a b c d : ℚ) : el a b + el c d = el (a + c) (b + d) := by
  apply Subtype.ext
  change ((a : ℝ) + b * √2) + (c + d * √2) = _
  simp only [el]
  push_cast
  ring

lemma el_smul (q a b : ℚ) : q • el a b = el (q * a) (q * b) := by
  apply Subtype.ext
  change q • ((a : ℝ) + b * √2) = _
  simp only [el, Rat.smul_def]
  push_cast
  ring

lemma el_eq_zero (a b : ℚ) (h : el a b = 0) : a = 0 ∧ b = 0 := by
  have h' : (a : ℝ) + b * √2 = 0 := congrArg Subtype.val h
  have hb : b = 0 := by
    by_contra hb
    apply irrational_sqrt_two
    refine ⟨-a / b, ?_⟩
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith
  subst hb
  simpa using h'

/-- The basis `1, √2`. -/
noncomputable def b₁ : Basis (Fin 2) ℚ V :=
  Basis.mk (v := ![el 1 0, el 0 1])
    (LinearIndependent.pair_iff.mpr fun s t h => by
      rw [el_smul, el_smul, el_add] at h
      simpa using el_eq_zero _ _ h)
    (by
      rintro ⟨_, a, b, rfl⟩ _
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      exact ⟨a, b, by rw [el_smul, el_smul, el_add]; simp [el]⟩)

/-- The basis `1, 1 + √2`. -/
noncomputable def b₂ : Basis (Fin 2) ℚ V :=
  Basis.mk (v := ![el 1 0, el 1 1])
    (LinearIndependent.pair_iff.mpr fun s t h => by
      rw [el_smul, el_smul, el_add] at h
      have := el_eq_zero _ _ h
      simp at this
      exact ⟨by linarith, this.2⟩)
    (by
      rintro ⟨_, a, b, rfl⟩ _
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      exact ⟨a - b, b, by rw [el_smul, el_smul, el_add]; simp [el]⟩)

/-- `m_x(v) = xv`, as a linear map over `ℚ`. -/
noncomputable def m (x : V) : V →ₗ[ℚ] V := LinearMap.mulLeft ℚ x

/-- A matrix is read off from the images of the basis vectors. -/
lemma toMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module ℚ W]
    (b : Basis ι ℚ W) (T : W →ₗ[ℚ] W) (M : Matrix ι ι ℚ)
    (h : ∀ j, T (b j) = ∑ i, M i j • b i) : LinearMap.toMatrix b b T = M := by
  ext i j
  rw [LinearMap.toMatrix_apply, h, b.repr_sum_self]

lemma matrix₁ (a b : ℚ) : LinearMap.toMatrix b₁ b₁ (m (el a b)) = !![a, 2 * b; b, a] := by
  apply toMatrix_eq
  intro j
  fin_cases j <;>
    simp [b₁, m, Fin.sum_univ_two, el_mul, el_smul, el_add]

lemma matrix₂ (a b : ℚ) : LinearMap.toMatrix b₂ b₂ (m (el a b)) = !![a - b, b; b, a + b] := by
  apply toMatrix_eq
  intro j
  fin_cases j <;>
    simp [b₂, m, Fin.sum_univ_two, el_mul, el_smul, el_add]
  congr 1; ring

lemma det_m (a b : ℚ) : LinearMap.det (m (el a b)) = a ^ 2 - 2 * b ^ 2 := by
  rw [← LinearMap.det_toMatrix b₁, matrix₁, det_fin_two_of]; ring

/-- The identity for squares, from `m_{xy} = m_x m_y`. -/
lemma squares (a b c d : ℚ) :
    (a ^ 2 - 2 * b ^ 2) * (c ^ 2 - 2 * d ^ 2) =
      (a * c + 2 * b * d) ^ 2 - 2 * (a * d + b * c) ^ 2 := by
  have h : m (el a b * el c d) = m (el a b) ∘ₗ m (el c d) := by
    ext v; simp [m]
  rw [← det_m, ← det_m, ← LinearMap.det_comp, ← h, el_mul, det_m]

open Polynomial in
/-- `p(t) ↦ p(q)` for a polynomial `q` of degree at most one, on the polynomials of degree at most
`n` over `ℚ`. -/
noncomputable def subst (n : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ 1) :
    degreeLT ℚ (n+1) →ₗ[ℚ] degreeLT ℚ (n+1) :=
  (Polynomial.aeval q).toLinearMap.restrict fun p hp => by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hp ⊢
    change (Polynomial.aeval q p).natDegree ≤ n
    rw [← comp_eq_aeval]
    exact natDegree_comp_le.trans (by nlinarith)

open Polynomial in
lemma subst_coe (n : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ 1) (p : degreeLT ℚ (n+1)) :
    ((subst n q hq p : degreeLT ℚ (n+1)) : ℚ[X]) = (p : ℚ[X]).comp q := by
  rw [comp_eq_aeval]; rfl

open Polynomial in
lemma subst_entry (n : ℕ) (q : ℚ[X]) (hq : q.natDegree ≤ 1) (i j : Fin (n+1)) :
    LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1)) (subst n q hq) i j =
      (q ^ (j : ℕ)).coeff i := by
  rw [LinearMap.toMatrix_apply, degreeLT.basis_repr, subst_coe, degreeLT.basis_val, X_pow_comp]

open Polynomial in
lemma double_matrix (n : ℕ) (h : (2 * X : ℚ[X]).natDegree ≤ 1) :
    LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1)) (subst n (2 * X) h) =
      diagonal fun i : Fin (n+1) => (2 : ℚ) ^ (i : ℕ) := by
  ext i j
  rw [subst_entry, mul_pow, show (2 : ℚ[X]) = C 2 from rfl, ← C_pow, coeff_C_mul, coeff_X_pow,
    diagonal_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Fin.val_inj]

open Polynomial in
lemma double_det (n : ℕ) (h : (2 * X : ℚ[X]).natDegree ≤ 1) :
    LinearMap.det (subst n (2 * X) h) = 2 ^ (n * (n + 1) / 2) := by
  rw [← LinearMap.det_toMatrix (degreeLT.basis ℚ (n+1)), double_matrix, det_diagonal,
    Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  rw [Nat.add_sub_cancel, mul_comm]

open Polynomial in
/-- The matrix of `p(t) ↦ p(t+1)` is triangular with ones on the diagonal. -/
lemma shift_matrix (n : ℕ) (h : (X + 1 : ℚ[X]).natDegree ≤ 1) :
    (∀ i j, j < i → LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1))
      (subst n (X + 1) h) i j = 0) ∧
    ∀ i, LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1))
      (subst n (X + 1) h) i i = 1 := by
  constructor
  · intro i j hij
    rw [subst_entry, coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by exact_mod_cast hij),
      Nat.cast_zero]
  · intro i
    rw [subst_entry, coeff_X_add_one_pow, Nat.choose_self, Nat.cast_one]

open Polynomial in
lemma shift_det (n : ℕ) (h : (X + 1 : ℚ[X]).natDegree ≤ 1) :
    LinearMap.det (subst n (X + 1) h) = 1 := by
  rw [← LinearMap.det_toMatrix (degreeLT.basis ℚ (n+1)),
    det_of_isUpperTriangular fun i j hij => (shift_matrix n h).1 i j hij]
  exact Finset.prod_eq_one fun i _ => (shift_matrix n h).2 i

open Polynomial in
/-- lin.volume.eg-norm. -/
theorem norm :
    -- the two bases, and `m_x`
    (((b₁ 0 : V) : ℝ) = 1 ∧ ((b₁ 1 : V) : ℝ) = √2 ∧ ((b₂ 0 : V) : ℝ) = 1 ∧
      ((b₂ 1 : V) : ℝ) = 1 + √2) ∧
    (∀ x v : V, m x v = x * v) ∧
    -- two matrices, one determinant
    (∀ a b : ℚ, LinearMap.toMatrix b₁ b₁ (m (el a b)) = !![a, 2 * b; b, a] ∧
      LinearMap.toMatrix b₂ b₂ (m (el a b)) = !![a - b, b; b, a + b] ∧
      (!![a, 2 * b; b, a] : Matrix (Fin 2) (Fin 2) ℚ).det = a ^ 2 - 2 * b ^ 2 ∧
      (!![a - b, b; b, a + b] : Matrix (Fin 2) (Fin 2) ℚ).det = a ^ 2 - 2 * b ^ 2 ∧
      LinearMap.det (m (el a b)) = a ^ 2 - 2 * b ^ 2) ∧
    -- the identity
    (∀ x y : V, m (x * y) = m x ∘ₗ m y) ∧
    (∀ a b c d : ℚ, el a b * el c d = el (a * c + 2 * b * d) (a * d + b * c) ∧
      (a ^ 2 - 2 * b ^ 2) * (c ^ 2 - 2 * d ^ 2) =
        (a * c + 2 * b * d) ^ 2 - 2 * (a * d + b * c) ^ 2) ∧
    (LinearMap.det (m (el 3 1)) = 7 ∧ LinearMap.det (m (el 1 1)) = -1 ∧
      el 3 1 * el 1 1 = el 5 4 ∧ LinearMap.det (m (el 5 4)) = -7) ∧
    -- two maps on the polynomials of degree at most `n`
    ∀ n : ℕ, ∃ D S : degreeLT ℚ (n+1) →ₗ[ℚ] degreeLT ℚ (n+1),
      (∀ p, (D p : ℚ[X]) = (p : ℚ[X]).comp (2 * X)) ∧
      LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1)) D =
        diagonal (fun i : Fin (n+1) => (2 : ℚ) ^ (i : ℕ)) ∧
      LinearMap.det D = 2 ^ (n * (n + 1) / 2) ∧
      (∀ p, (S p : ℚ[X]) = (p : ℚ[X]).comp (X + 1)) ∧
      (∀ i j, j < i →
        LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1)) S i j = 0) ∧
      (∀ i, LinearMap.toMatrix (degreeLT.basis ℚ (n+1)) (degreeLT.basis ℚ (n+1)) S i i = 1) ∧
      LinearMap.det S = 1 := by
  refine ⟨by simp [b₁, b₂, el], fun _ _ => rfl, fun a b => ⟨matrix₁ a b, matrix₂ a b, ?_, ?_,
    det_m a b⟩, ?_, fun a b c d => ⟨el_mul a b c d, squares a b c d⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [det_fin_two_of]; ring
  · rw [det_fin_two_of]; ring
  · intro x y; ext v; simp [m]
  · rw [det_m]; norm_num
  · rw [det_m]; norm_num
  · rw [el_mul]; norm_num
  · rw [det_m]; norm_num
  · intro n
    have h2 : (2 * X : ℚ[X]).natDegree ≤ 1 := natDegree_C_mul_le (2 : ℚ) X |>.trans natDegree_X_le
    have h1 : (X + 1 : ℚ[X]).natDegree ≤ 1 := (natDegree_X_add_C (1 : ℚ)).le
    exact ⟨subst n (2 * X) h2, subst n (X + 1) h1, subst_coe n _ h2, double_matrix n h2,
      double_det n h2, subst_coe n _ h1, (shift_matrix n h1).1, (shift_matrix n h1).2,
      shift_det n h1⟩

/-! ### Sums of neighbours -/

/-- Step 1: only two terms of the expansion survive. The places are `0, …, n+1`, and `i + 1` is the
next place round the circle. -/
lemma two_terms {R W N : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup N]
    [Module R N] (n : ℕ) (ω : W [⋀^Fin (n+2)]→ₗ[R] N) (v : Fin (n+2) → W) :
    ω (fun i => v i + v (i + 1)) = ω v + (-1 : ℤ) ^ (n + 1) • ω v := by
  -- a term is given by the set `s` of the places at which the first summand is chosen
  have expand := ω.map_add_univ v (fun i => v (i + 1))
  change ω (v + fun i => v (i + 1)) = _
  rw [expand]
  have step (s : Finset (Fin (n+2))) (i : Fin (n+2)) (hi : i ∉ s) (hi' : i + 1 ∈ s) :
      ω (s.piecewise v fun i => v (i + 1)) = 0 := by
    apply ω.map_eq_zero_of_eq _ (i := i) (j := i + 1)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_mem _ _ _ hi']
    · simp
  have circle (s : Finset (Fin (n+2))) (h : ω (s.piecewise v fun i => v (i + 1)) ≠ 0)
      (hs : s ≠ Finset.univ) : s = ∅ := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! hc
      exact hs (Finset.eq_univ_of_forall hc)
    have all (k : Fin (n+2)) : i + k ∉ s := by
      induction k using Fin.induction with
      | zero => simpa using hi
      | succ k ih =>
        intro hk
        apply h (step s _ ih _)
        rwa [← Fin.coeSucc_eq_succ, ← add_assoc] at hk
    refine Finset.eq_empty_of_forall_notMem fun j => ?_
    have := all (j - i)
    rwa [add_sub_cancel] at this
  have ne : (Finset.univ : Finset (Fin (n+2))) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [Finset.sum_eq_add_of_mem Finset.univ ∅ (Finset.mem_univ _) (Finset.mem_univ _) ne]
  · -- the second term is a shift by one place
    have shift : ω (fun i => v (i + 1)) = (-1 : ℤ) ^ (n + 1) • ω v := by
      have := ω.map_perm v (finRotate (n+2))
      rw [sign_finRotate] at this
      have e : (v ∘ finRotate (n+2)) = fun i => v (i + 1) := by
        funext i; simp
      rw [e] at this
      rw [this, Units.smul_def]
      simp
    rw [Finset.piecewise_univ, Finset.piecewise_empty, shift]
  · intro s _ hs
    by_contra h
    exact hs.2 (circle s h hs.1)

/-- x.lin.volume.neighbours.solution. The number of vectors is `n + 2 ≥ 2`. The first part holds
for every alternating map; the second is the value of the volume with `ω(v) = 1`; the third is the
answer. -/
theorem neighbours {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (n : ℕ)
    (v : Basis (Fin (n+2)) K W) :
    (∀ (ω : W [⋀^Fin (n+2)]→ₗ[K] K) (w : Fin (n+2) → W),
      ω (fun i => w i + w (i + 1)) = (1 + (-1) ^ (n + 2 - 1)) * ω w) ∧
    (∃ ω : W [⋀^Fin (n+2)]→ₗ[K] K, ω v = 1 ∧
      ω (fun i => v i + v (i + 1)) = 1 + (-1) ^ (n + 2 - 1)) ∧
    ((LinearIndependent K (fun i => v i + v (i + 1)) ∧
        Submodule.span K (Set.range fun i => v i + v (i + 1)) = ⊤) ↔
      Odd (n + 2) ∧ (1 + 1 : K) ≠ 0) := by
  have value (ω : W [⋀^Fin (n+2)]→ₗ[K] K) (w : Fin (n+2) → W) :
      ω (fun i => w i + w (i + 1)) = (1 + (-1) ^ (n + 2 - 1)) * ω w := by
    rw [two_terms, zsmul_eq_mul]
    push_cast
    ring
  have one : v.det (fun i => v i + v (i + 1)) = 1 + (-1) ^ (n + 2 - 1) := by
    rw [value, v.det_self, mul_one]
  refine ⟨value, ⟨v.det, v.det_self, one⟩, ?_⟩
  -- the vectors form a basis exactly when the value is not `0`
  rw [Basis.is_basis_iff_det v, one, isUnit_iff_ne_zero, show n + 2 - 1 = n + 1 from rfl]
  rcases Nat.even_or_odd (n + 1) with h | h
  · rw [h.neg_one_pow]
    exact ⟨fun h2 => ⟨h.add_one, h2⟩, fun h2 => h2.2⟩
  · rw [h.neg_one_pow]
    refine ⟨fun h2 => absurd (add_neg_cancel 1) h2, fun h2 => ?_⟩
    exact absurd h.add_one (Nat.not_even_iff_odd.mpr h2.1)

end Arche.Lessons.First.L2Volume.Examples
