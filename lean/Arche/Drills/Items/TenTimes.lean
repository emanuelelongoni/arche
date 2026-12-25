import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TenTimes

/-!
Certificates for the drills of `library/drills/dev.lin.invariant.lines.ten-times.yaml`.

Eigenvectors and eigenvalues are defined here in the words of the drills. A matrix acts on columns.
-/

open Polynomial

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `v` is an eigenvector of `T` for the eigenvalue `l`: `v ≠ 0` and `T v = l v`. -/
def IsEigenvector (T : V →ₗ[K] V) (l : K) (v : V) : Prop := v ≠ 0 ∧ T v = l • v

/-- `l` is an eigenvalue of `T`: it belongs to some eigenvector. -/
def IsEigenvalue (T : V →ₗ[K] V) (l : K) : Prop := ∃ v, IsEigenvector T l v

/-- The definition of the drills agrees with that of Mathlib. -/
theorem isEigenvalue_iff (T : Module.End K V) (l : K) : IsEigenvalue T l ↔ T.HasEigenvalue l := by
  constructor
  · rintro ⟨v, h0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- The eigenvalues of a matrix are the zeros of `det (l I - A)`. -/
theorem isEigenvalue_matrix_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) (l : K) :
    IsEigenvalue (Matrix.mulVecLin A) l ↔ (l • (1 : Matrix n n K) - A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
    eq_comm]

/-- The operator that multiplies the basis vector `b i` by `d i` has exactly the numbers `d i` as
eigenvalues. -/
theorem isEigenvalue_diagonal {ι : Type*} (b : Module.Basis ι K V) (d : ι → K) (l : K) :
    IsEigenvalue (b.constr K fun i => d i • b i) l ↔ ∃ i, d i = l := by
  have key : ∀ (v : V) (i : ι),
      b.repr (b.constr K (fun i => d i • b i) v) i = d i * b.repr v i := by
    intro v i
    have h : (b.coord i) ∘ₗ (b.constr K fun i => d i • b i) = d i • b.coord i := by
      refine b.ext fun j => ?_
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    simpa using LinearMap.congr_fun h v
  constructor
  · rintro ⟨v, h0, hv⟩
    by_contra hne
    push Not at hne
    refine h0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
    have h := key v i
    rw [hv, map_smul, smul_apply, smul_eq_mul] at h
    have h' : (d i - l) * b.repr v i = 0 := by linear_combination -h
    simpa [sub_ne_zero.2 (hne i)] using h'
  · rintro ⟨i, rfl⟩
    exact ⟨b i, b.ne_zero i, by simp⟩

end General

/-- **Which vectors are eigenvectors of the matrix with the rows `(1, 2)` and `(3, 2)`?** `(2, 3)` is
one, for `4`; `(1, -1)` is one, for `-1`; `(1, 1)` is sent to `(3, 5)` and is none; `(-4, -6)` is one,
for `4`; `(0, 0)` is none. -/
theorem test_the_vectors :
    let T := Matrix.mulVecLin !![(1 : ℝ), 2; 3, 2]
    IsEigenvector T 4 ![2, 3] ∧ IsEigenvector T (-1) ![1, -1] ∧
      (T ![1, 1] = ![3, 5] ∧ ¬ ∃ l, IsEigenvector T l ![1, 1]) ∧
      IsEigenvector T 4 ![-4, -6] ∧ ¬ ∃ l, IsEigenvector T l ![0, 0] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h; simpa using congrFun h 0
  · ext i; fin_cases i <;> norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  · intro h; simpa using congrFun h 0
  · ext i; fin_cases i <;> norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  · rintro ⟨l, -, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  · intro h; simpa using congrFun h 0
  · ext i; fin_cases i <;> norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  · rintro ⟨l, h, -⟩
    exact h (by ext i; fin_cases i <;> rfl)

/-- **Five times.** Every linear map of the real plane with `T(1, 1) = (3, 3)` and
`T(1, -1) = (-1, 1)` sends `(2, 0)`, applied five times, to `(242, 244)`; and there is exactly one such
map. -/
theorem five_times :
    (∀ T : Module.End ℝ (ℝ × ℝ), T (1, 1) = (3, 3) → T (1, -1) = (-1, 1) →
      (T ^ 5) (2, 0) = (242, 244)) ∧
    ∃! T : Module.End ℝ (ℝ × ℝ), T (1, 1) = (3, 3) ∧ T (1, -1) = (-1, 1) := by
  have form : ∀ T : Module.End ℝ (ℝ × ℝ), T (1, 1) = (3, 3) → T (1, -1) = (-1, 1) →
      ∀ x y : ℝ, T (x, y) = (x + 2 * y, 2 * x + y) := by
    intro T h1 h2 x y
    have e : ((x, y) : ℝ × ℝ) = ((x + y) / 2) • (1, 1) + ((x - y) / 2) • (1, -1) := by
      ext <;> simp <;> ring
    rw [e, map_add, map_smul, map_smul, h1, h2]
    ext <;> simp <;> ring
  constructor
  · intro T h1 h2
    have f := form T h1 h2
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, f]
    norm_num
  · refine ⟨((LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ).prod
      ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)), ⟨?_, ?_⟩, ?_⟩
    · ext <;> norm_num
    · ext <;> norm_num
    · rintro T ⟨h1, h2⟩
      refine LinearMap.ext fun ⟨x, y⟩ => ?_
      rw [form T h1 h2]
      ext <;> simp

/-- **The largest and the smallest eigenvalue.** The first matrix has the characteristic polynomial
`t² - 5t - 6 = (t - 6)(t + 1)` and exactly the eigenvalues `6` and `-1`. The second has
`(t - 2)(t - 5)(t - 3)` and exactly the eigenvalues `2, 5, 3`. So the numbers are `6, -1, 5, 2`. -/
theorem largest_and_smallest :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 4; 3, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![2, 7, 1; 0, 5, 8; 0, 0, 3]
    (A.charpoly = X ^ 2 - 5 * X - 6 ∧ A.charpoly = (X - 6) * (X + 1) ∧
      B.charpoly = (X - 2) * (X - 5) * (X - 3)) ∧
    ({l | IsEigenvalue (Matrix.mulVecLin A) l} = {6, -1} ∧
      {l | IsEigenvalue (Matrix.mulVecLin B) l} = {2, 5, 3}) ∧
    IsGreatest {l | IsEigenvalue (Matrix.mulVecLin A) l} 6 ∧
    IsLeast {l | IsEigenvalue (Matrix.mulVecLin A) l} (-1) ∧
    IsGreatest {l | IsEigenvalue (Matrix.mulVecLin B) l} 5 ∧
    IsLeast {l | IsEigenvalue (Matrix.mulVecLin B) l} 2 := by
  intro A B
  have hA : {l | IsEigenvalue (Matrix.mulVecLin A) l} = {6, -1} := by
    ext l
    have e : (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = (l - 6) * (l + 1) := by
      simp [A, Matrix.det_fin_two]; ring
    rw [Set.mem_ofPred_eq, isEigenvalue_matrix_iff, e, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
    simp
  have hB : {l | IsEigenvalue (Matrix.mulVecLin B) l} = {2, 5, 3} := by
    ext l
    have e : (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B).det = (l - 2) * ((l - 5) * (l - 3)) := by
      simp [B, Matrix.det_fin_three]; ring
    rw [Set.mem_ofPred_eq, isEigenvalue_matrix_iff, e, mul_eq_zero, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, sub_eq_zero]
    simp
  have cA : A.charpoly = X ^ 2 - 5 * X - 6 := by
    have h5 : (C (5 : ℝ) : ℝ[X]) = 5 := rfl
    have h6 : (C (-6 : ℝ) : ℝ[X]) = -6 := by rw [C_neg]; rfl
    have t : A.trace = 5 := by norm_num [A, Matrix.trace_fin_two]
    have d : A.det = -6 := by norm_num [A, Matrix.det_fin_two]
    rw [Matrix.charpoly_fin_two, t, d, h5, h6]; ring
  refine ⟨⟨cA, by rw [cA]; ring, ?_⟩, ⟨hA, hB⟩, ?_⟩
  · have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
    have h3 : (C (3 : ℝ) : ℝ[X]) = 3 := rfl
    have h5 : (C (5 : ℝ) : ℝ[X]) = 5 := rfl
    simp [B, Matrix.charpoly, Matrix.det_fin_three, h2, h3, h5]
  · rw [hA, hB]
    refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩ <;>
      intro x hx <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;>
      first
      | (rcases hx with h | h | h <;> norm_num [h])
      | (rcases hx with h | h <;> norm_num [h])

/-- **Trace and determinant.** Every `2` by `2` matrix has the characteristic polynomial
`t² - (tr A) t + det A`. A real one with the trace `9` and the determinant `14` has exactly the
eigenvalues `7` and `2`; and there is such a matrix. -/
theorem trace_and_determinant :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.charpoly = X ^ 2 - C A.trace * X + C A.det) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 9 → A.det = 14 →
      {l | IsEigenvalue (Matrix.mulVecLin A) l} = {7, 2}) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 9 ∧ A.det = 14 := by
  refine ⟨fun A => Matrix.charpoly_fin_two A, fun A ht hd => ?_, !![7, 0; 0, 2], ?_, ?_⟩
  · ext l
    have e : (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = (l - 7) * (l - 2) := by
      rw [Matrix.trace_fin_two] at ht
      rw [Matrix.det_fin_two] at hd
      simp [Matrix.det_fin_two]
      linear_combination hd - l * ht
    rw [Set.mem_ofPred_eq, isEigenvalue_matrix_iff, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp
  · norm_num [Matrix.trace_fin_two]
  · norm_num [Matrix.det_fin_two]

/-- **The derivative on the real polynomials.** `0` is an eigenvalue, `1` is none, the derivative is
not injective, and it is surjective. Moreover `0` is the only eigenvalue, and its eigenvectors are the
constants other than `0`. On a space of finite dimension an operator with the eigenvalue `0` is never
surjective. -/
theorem derivative_of_polynomials :
    let D : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative
    (IsEigenvalue D 0 ∧ ¬ IsEigenvalue D 1 ∧ ¬ Function.Injective D ∧ Function.Surjective D) ∧
    (∀ l, IsEigenvalue D l ↔ l = 0) ∧
    (∀ f, IsEigenvector D 0 f ↔ ∃ c : ℝ, c ≠ 0 ∧ f = C c) ∧
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : V →ₗ[K] V), IsEigenvalue T 0 → ¬ Function.Surjective T := by
  intro D
  have h0 : IsEigenvalue D 0 := ⟨C 1, by simp, by simp [D]⟩
  have only : ∀ l, IsEigenvalue D l → l = 0 := by
    rintro l ⟨f, hf, h⟩
    by_contra hl
    have h' : derivative f = l • f := h
    have hd := degree_derivative_lt hf
    rw [h', smul_eq_C_mul, degree_C_mul hl] at hd
    exact lt_irrefl _ hd
  refine ⟨⟨h0, fun h => one_ne_zero (only 1 h), fun h => ?_, fun f => ?_⟩,
    fun l => ⟨only l, fun h => h ▸ h0⟩, fun f => ⟨?_, ?_⟩, ?_⟩
  · have : (C 1 : ℝ[X]) = 0 := h (by simp [D])
    simp at this
  · induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add D a b⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [D, hn]
  · rintro ⟨hf, h⟩
    have h' : derivative f = 0 := by simpa [D] using h
    have e := eq_C_of_derivative_eq_zero h'
    refine ⟨f.coeff 0, fun h => hf ?_, e⟩
    rw [e, h, C_0]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨by simpa using hc, by simp [D]⟩
  · rintro K V _ _ _ _ T ⟨v, hv, h⟩ hs
    exact hv (LinearMap.injective_iff_surjective.2 hs (by simpa using h))

/-- **How many eigenvalues in dimension 3?** On every real vector space of dimension `3` there are
operators whose eigenvalues are exactly `1, 2, 3`, exactly `4, 0`, and exactly `0` (the zero operator),
and none with exactly `1, 2, 3, 4`. Every operator on it has at most three eigenvalues. -/
theorem at_most_the_dimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Module.finrank ℝ V = 3) :
    (∃ T : V →ₗ[ℝ] V, {l | IsEigenvalue T l} = {1, 2, 3}) ∧
    (∃ T : V →ₗ[ℝ] V, {l | IsEigenvalue T l} = {4, 0}) ∧
    {l | IsEigenvalue (0 : V →ₗ[ℝ] V) l} = {0} ∧
    (¬ ∃ T : V →ₗ[ℝ] V, {l | IsEigenvalue T l} = {1, 2, 3, 4}) ∧
    ∀ (T : V →ₗ[ℝ] V) (s : Finset ℝ), (∀ l ∈ s, IsEigenvalue T l) → s.card ≤ 3 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℝ V hV
  have bound : ∀ (T : V →ₗ[ℝ] V) (s : Finset ℝ), (∀ l ∈ s, IsEigenvalue T l) → s.card ≤ 3 := by
    intro T s hs
    choose v hv using fun l : s => hs l l.2
    have li : LinearIndependent ℝ v :=
      Module.End.eigenvectors_linearIndependent' T (fun l : s => (l : ℝ)) Subtype.val_injective v
        fun l => Module.End.hasEigenvector_iff.2
          ⟨Module.End.mem_eigenspace_iff.2 (hv l).2, (hv l).1⟩
    simpa [hV] using li.fintype_card_le_finrank
  refine ⟨⟨b.constr ℝ fun i => (![1, 2, 3] : Fin 3 → ℝ) i • b i, ?_⟩,
    ⟨b.constr ℝ fun i => (![4, 4, 0] : Fin 3 → ℝ) i • b i, ?_⟩, ?_, ?_, bound⟩
  · ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_diagonal]
    simp [Fin.exists_fin_succ, eq_comm]
  · ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_diagonal]
    simp [Fin.exists_fin_succ, eq_comm]
  · ext l
    constructor
    · rintro ⟨v, hv, h⟩
      have h' : l • v = 0 := by simpa using h.symm
      exact (smul_eq_zero.1 h').resolve_right hv
    · rintro rfl
      exact ⟨b 0, b.ne_zero 0, by simp⟩
  · rintro ⟨T, hT⟩
    have h := bound T {1, 2, 3, 4} fun l hl => by
      have : l ∈ {l | IsEigenvalue T l} := by rw [hT]; simpa using hl
      exact this
    norm_num at h

/-- **The sum of two eigenvectors.** Over every field and in every dimension: if `v` and `w` are
eigenvectors of `T` for two different eigenvalues, they are independent, and `v + w` is not an
eigenvector of `T`, for no number. -/
theorem sum_of_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    {l m : K} {v w : V} (hlm : l ≠ m) (hv : IsEigenvector T l v) (hw : IsEigenvector T m w) :
    LinearIndependent K ![v, w] ∧ ¬ ∃ k, IsEigenvector T k (v + w) := by
  have li : LinearIndependent K ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 : s • l • v + t • m • w = 0 := by
      have := congrArg T h
      simpa [hv.2, hw.2] using this
    have h2 : (s * (l - m)) • v = 0 := by
      linear_combination (norm := module) h1 - m • h
    have hs : s = 0 := by simpa [hv.1, sub_ne_zero.2 hlm] using h2
    subst hs
    exact ⟨rfl, by simpa [hw.1] using h⟩
  refine ⟨li, ?_⟩
  rintro ⟨k, -, h⟩
  have h1 : (l - k) • v + (m - k) • w = 0 := by
    rw [map_add, hv.2, hw.2] at h
    linear_combination (norm := module) h
  obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 li _ _ h1
  exact hlm ((sub_eq_zero.1 a).trans (sub_eq_zero.1 b).symm)

/-- **Operators made from one.** If `v` is an eigenvector of `T` for `2`, it is an eigenvector of
`T³`, `5T - 3` and `T² - 3T + 1`, for `8`, `7` and `-1` and for no other numbers. That `T` is invertible
is not used. The last part says that the hypotheses of the drill can be met. -/
theorem made_from_one :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V) (v : V),
      IsEigenvector T 2 v →
      (∀ k, IsEigenvector (T ^ 3) k v ↔ k = 8) ∧
      (∀ k, IsEigenvector (5 * T - 3) k v ↔ k = 7) ∧
      (∀ k, IsEigenvector (T ^ 2 - 3 * T + 1) k v ↔ k = -1)) ∧
    ∃ (T : Module.End ℝ ℝ) (v : ℝ), IsUnit T ∧ IsEigenvector T 2 v := by
  constructor
  · intro V _ _ T v hv
    have key : ∀ (S : Module.End ℝ V) (c : ℝ), S v = c • v →
        ∀ k, IsEigenvector S k v ↔ k = c := by
      intro S c hS k
      constructor
      · rintro ⟨-, h⟩
        exact (smul_left_injective ℝ hv.1 (hS.symm.trans h)).symm
      · rintro rfl
        exact ⟨hv.1, hS⟩
    have n3 : ∀ x : V, (3 : Module.End ℝ V) x = (3 : ℝ) • x := fun x => by
      rw [Module.End.ofNat_apply]; exact (ofNat_smul_eq_nsmul ℝ _ x).symm
    have n5 : ∀ x : V, (5 : Module.End ℝ V) x = (5 : ℝ) • x := fun x => by
      rw [Module.End.ofNat_apply]; exact (ofNat_smul_eq_nsmul ℝ _ x).symm
    refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, hv.2, map_smul]
      module
    · simp only [LinearMap.sub_apply, mul_apply_eq_comp, hv.2, n3, n5]
      module
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, pow_succ, pow_zero, one_mul,
        mul_apply_eq_comp, one_apply_eq_self, hv.2, map_smul, n3]
      module
  · refine ⟨algebraMap ℝ (Module.End ℝ ℝ) 2, 1, (isUnit_iff_ne_zero.2 two_ne_zero).map _,
      one_ne_zero, by simp⟩

/-- The operator `S(x, y) = (y, 0)` of the real plane. -/
def S : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.snd ℝ ℝ ℝ).prod 0

/-- The operator `T(x, y) = (0, x)` of the real plane. -/
def T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →ₗ[ℝ] ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

/-- **The product of two operators.** `S` and `T` have `0` as their only eigenvalue. `ST`, with `T`
applied first, sends `(x, y)` to `(x, 0)`, is a projection, and has exactly the eigenvalues `1` and
`0`. So an eigenvalue of `ST` need not be a product of eigenvalues of `S` and `T`. -/
theorem product_of_two :
    ((∀ x y, S (x, y) = (y, 0)) ∧ ∀ x y, T (x, y) = (0, x)) ∧
    ({l | IsEigenvalue S l} = {0} ∧ {l | IsEigenvalue T l} = {0}) ∧
    ((∀ x y, (S ∘ₗ T) (x, y) = (x, 0)) ∧ (S ∘ₗ T) ∘ₗ (S ∘ₗ T) = S ∘ₗ T) ∧
    IsEigenvector (S ∘ₗ T) 1 (1, 0) ∧ IsEigenvector (S ∘ₗ T) 0 (0, 1) ∧
    {l | IsEigenvalue (S ∘ₗ T) l} = {1, 0} ∧
    ¬ ∀ k, IsEigenvalue (S ∘ₗ T) k → ∃ l m, IsEigenvalue S l ∧ IsEigenvalue T m ∧ k = l * m := by
  have hS : ∀ x y, S (x, y) = (y, 0) := fun _ _ => rfl
  have hT : ∀ x y, T (x, y) = (0, x) := fun _ _ => rfl
  have hST : ∀ x y, (S ∘ₗ T) (x, y) = (x, 0) := fun _ _ => rfl
  have eS : {l | IsEigenvalue S l} = {0} := by
    ext l
    constructor
    · rintro ⟨⟨x, y⟩, h0, h⟩
      simp only [hS, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      by_contra hl
      have hy : y = 0 := (mul_eq_zero.1 h.2.symm).resolve_left hl
      have hx : x = 0 := (mul_eq_zero.1 (h.1.symm.trans hy)).resolve_left hl
      exact h0 (by rw [hx, hy]; rfl)
    · rintro rfl
      exact ⟨(1, 0), by simp, by simp [hS]⟩
  have eT : {l | IsEigenvalue T l} = {0} := by
    ext l
    constructor
    · rintro ⟨⟨x, y⟩, h0, h⟩
      simp only [hT, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      by_contra hl
      have hx : x = 0 := (mul_eq_zero.1 h.1.symm).resolve_left hl
      have hy : y = 0 := (mul_eq_zero.1 (h.2.symm.trans hx)).resolve_left hl
      exact h0 (by rw [hx, hy]; rfl)
    · rintro rfl
      exact ⟨(0, 1), by simp, by simp [hT]⟩
  have v1 : IsEigenvector (S ∘ₗ T) 1 (1, 0) := ⟨by simp, by rw [hST, one_smul]⟩
  have v0 : IsEigenvector (S ∘ₗ T) 0 (0, 1) := ⟨by simp, by rw [hST, zero_smul]; rfl⟩
  refine ⟨⟨hS, hT⟩, ⟨eS, eT⟩, ⟨hST, rfl⟩, v1, v0, ?_, ?_⟩
  · ext l
    constructor
    · rintro ⟨⟨x, y⟩, h0, h⟩
      simp only [hST, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      by_contra hl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
      have hy : y = 0 := (mul_eq_zero.1 h.2.symm).resolve_left hl.2
      have hx : (l - 1) * x = 0 := by linear_combination -h.1
      have hx : x = 0 := (mul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 hl.1)
      exact h0 (by rw [hx, hy]; rfl)
    · rintro (rfl | rfl)
      exacts [⟨_, v1⟩, ⟨_, v0⟩]
  · intro h
    obtain ⟨l, m, hl, hm, e⟩ := h 1 ⟨_, v1⟩
    have hl : l = 0 := by simpa using eS.subset hl
    rw [hl, zero_mul] at e
    exact one_ne_zero e

end Arche.Drills.Items.TenTimes
