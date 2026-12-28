import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.invariant.roots`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.EigenvaluePageB

open Matrix Polynomial

/-- The number `c` is an eigenvalue of the operator `T`: some `v ≠ 0` satisfies `T v = c v`. -/
def IsEigenvalue {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (c : K) :
    Prop :=
  ∃ v : V, v ≠ 0 ∧ T v = c • v

/-- The number `c` is an eigenvalue of the square matrix `A`: some column `v ≠ 0` satisfies
`A v = c v`. -/
def IsMatrixEigenvalue {K ι : Type*} [Field K] [Fintype ι] (A : Matrix ι ι K) (c : K) : Prop :=
  ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = c • v

/-- The eigenvalues of an operator in the sense above are those of Mathlib. -/
theorem isEigenvalue_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (c : K) : IsEigenvalue T c ↔ Module.End.HasEigenvalue T c := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- The eigenvalues of a square matrix are the roots of its characteristic polynomial. -/
theorem isMatrixEigenvalue_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (c : K) : IsMatrixEigenvalue A c ↔ A.charpoly.eval c = 0 := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, eq_comm]
  simp [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec]

/-- The number `0` is an eigenvalue of an operator exactly if the operator is not injective. -/
theorem isEigenvalue_zero_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : IsEigenvalue T 0 ↔ ¬ Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  simp only [IsEigenvalue, zero_smul, LinearMap.mem_ker]
  push Not
  exact exists_congr fun v => and_comm

/-- `lin.invariant.roots#techniques`: `p(T)v = p(c)v` if `Tv = cv`, so an eigenvalue is a root of
each polynomial that is `0` at `T`; and at most `n` numbers `c` make `T - c` not bijective. -/
theorem techniques {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) :
    (∀ (c : K) (v : V), T v = c • v → ∀ p : K[X],
      aeval T p v = p.eval c • v ∧ (v ≠ 0 → aeval T p = 0 → p.eval c = 0)) ∧
    (FiniteDimensional K V →
      {c : K | ¬ Function.Bijective fun v => T v - c • v}.Finite ∧
      {c : K | ¬ Function.Bijective fun v => T v - c • v}.ncard ≤ Module.finrank K V) := by
  classical
  refine ⟨fun c v h p => ?_, fun _ => ?_⟩
  · have key : aeval T p v = p.eval c • v := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq, add_smul]
      | monomial k a =>
        have hk : (T ^ k) v = c ^ k • v := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
        simp [aeval_monomial, hk, mul_smul, smul_comm a]
    refine ⟨key, fun hv hp => ?_⟩
    rw [hp, LinearMap.zero_apply] at key
    exact (smul_eq_zero.1 key.symm).resolve_right hv
  · have sub : {c : K | ¬ Function.Bijective fun v => T v - c • v} ⊆
        (T.charpoly.roots.toFinset : Set K) := by
      intro c hc
      have hn : ¬ Function.Injective (T - c • LinearMap.id : V →ₗ[K] V) := fun h =>
        hc ⟨h, LinearMap.injective_iff_surjective.1 h⟩
      obtain ⟨v, hv, h0⟩ := (isEigenvalue_zero_iff _).2 hn
      have : IsEigenvalue T c := ⟨v, hv, by simpa [sub_eq_zero] using h0⟩
      have := (Module.End.hasEigenvalue_iff_isRoot_charpoly T c).1 ((isEigenvalue_iff T c).1 this)
      simpa [T.charpoly_monic.ne_zero] using this
    refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
    calc _ ≤ (T.charpoly.roots.toFinset : Set K).ncard :=
          Set.ncard_le_ncard sub (Finset.finite_toSet _)
      _ = T.charpoly.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ T.charpoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ T.charpoly.natDegree := Polynomial.card_roots' _
      _ = _ := T.charpoly_natDegree

/-- `lin.invariant.roots#neighbours`: a matrix and its transpose; the exchange matrix before and
after its rows are exchanged; two matrices with the characteristic polynomial `(t - 1)²` that are
not similar; and the number `0` as an eigenvalue. -/
theorem neighbours :
    (∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K),
      Aᵀ.charpoly = A.charpoly ∧ ∀ c, IsMatrixEigenvalue Aᵀ c ↔ IsMatrixEigenvalue A c) ∧
    (∀ c : ℝ, IsMatrixEigenvalue !![0, 1; 1, 0] c ↔ c = 1 ∨ c = -1) ∧
    (∀ c : ℝ, IsMatrixEigenvalue
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Equiv.swap 0 1) id) c ↔ c = 1) ∧
    (∀ (K : Type*) [Field K],
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K).charpoly = (X - 1) ^ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) K).charpoly = (X - 1) ^ 2 ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P ∧ P⁻¹ * !![1, 1; 0, 1] * P = 1) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : V →ₗ[K] V), (IsEigenvalue T 0 ↔ ¬ Function.Injective T) ∧
        (¬ Function.Injective T ↔ LinearMap.det T = 0)) := by
  refine ⟨?_, fun c => ?_, fun c => ?_, ?_, ?_⟩
  · intro K ι _ _ _ A
    refine ⟨A.charpoly_transpose, fun c => ?_⟩
    rw [isMatrixEigenvalue_iff, isMatrixEigenvalue_iff, A.charpoly_transpose]
  · rw [isMatrixEigenvalue_iff, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, ← sub_eq_add_neg, sub_eq_zero]
  · have : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Equiv.swap 0 1) id = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this, isMatrixEigenvalue_iff, Matrix.charpoly_one]
    simp [sub_eq_zero]
  · intro K _
    refine ⟨?_, by simp [Matrix.charpoly_one], ?_⟩
    · rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    · rintro ⟨P, hP, h⟩
      have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
      have e : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
        have := congrArg (fun M => P * M * P⁻¹) h
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
          Matrix.mul_nonsing_inv _ hd] using this
      simpa using congrFun (congrFun e 0) 1
  · intro K V _ _ _ _ T
    refine ⟨isEigenvalue_zero_iff T, ?_⟩
    rw [← isEigenvalue_zero_iff, isEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      LinearMap.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero]
    simp

/-- `lin.invariant.roots#discs`: each eigenvalue `c` of a complex matrix satisfies
`|c - a_ii| ≤ r_i` for some `i`, where `r_i` is the sum of the `|a_ij|` with `j ≠ i`; and if
`|a_ii| > r_i` for all `i`, the matrix can be inverted. -/
theorem discs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ c, IsMatrixEigenvalue A c → ∃ i, ‖c - A i i‖ ≤ ∑ j with j ≠ i, ‖A i j‖) ∧
    ((∀ i, ∑ j with j ≠ i, ‖A i j‖ < ‖A i i‖) → IsUnit A) := by
  have first : ∀ c, IsMatrixEigenvalue A c → ∃ i, ‖c - A i i‖ ≤ ∑ j with j ≠ i, ‖A i j‖ := by
    intro c h
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball ((isEigenvalue_iff A.mulVecLin c).1 h)
    refine ⟨i, ?_⟩
    rwa [mem_closedBall_iff_norm, ← Finset.filter_ne'] at hi
  refine ⟨first, fun h => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  obtain ⟨i, hi⟩ := first 0 ⟨v, hv, by simpa using h0⟩
  rw [zero_sub, norm_neg] at hi
  exact absurd (h i) (not_lt.2 hi)

/-- Deleting the first term of a real sequence. -/
def S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Putting a `0` in front of a real sequence. -/
def R : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := Nat.casesOn n 0 a
  map_add' a b := by funext n; cases n <;> simp
  map_smul' r a := by funext n; cases n <;> simp

/-- An eigenvalue of `A * B` other than `0` is one of `B * A`. -/
theorem eigenvalue_swap {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] (A : Matrix ι κ K)
    (B : Matrix κ ι K) {c : K} (hc : c ≠ 0) (h : IsMatrixEigenvalue (A * B) c) :
    IsMatrixEigenvalue (B * A) c := by
  obtain ⟨v, hv, h⟩ := h
  rw [← Matrix.mulVec_mulVec] at h
  refine ⟨B *ᵥ v, fun h0 => ?_, by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]⟩
  rw [h0, Matrix.mulVec_zero] at h
  exact (smul_ne_zero hc hv) h.symm

/-- `lin.invariant.roots#both-orders`: `A * B` and `B * A` have the same eigenvalues other than `0`,
and for square matrices also `0` belongs to both or to neither; for the operators `S` and `R` on the
real sequences `0` is an eigenvalue of `R ∘ S` and not of `S ∘ R`. -/
theorem both_orders :
    (∀ {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
      (c : K), c ≠ 0 → (IsMatrixEigenvalue (A * B) c ↔ IsMatrixEigenvalue (B * A) c)) ∧
    (∀ {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K),
      IsMatrixEigenvalue (A * B) 0 ↔ IsMatrixEigenvalue (B * A) 0) ∧
    (∀ (a : ℕ → ℝ) (n : ℕ), S a n = a (n + 1) ∧ R a 0 = 0 ∧ R a (n + 1) = a n) ∧
    IsEigenvalue (R ∘ₗ S) 0 ∧ ¬ IsEigenvalue (S ∘ₗ R) 0 := by
  refine ⟨fun A B c hc => ⟨eigenvalue_swap A B hc, eigenvalue_swap B A hc⟩, fun A B => ?_,
    fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨Pi.single 0 1, by simp, ?_⟩, ?_⟩
  · rw [isMatrixEigenvalue_iff, isMatrixEigenvalue_iff, Matrix.charpoly_mul_comm]
  · funext n
    cases n <;> simp [R, S]
  · rintro ⟨a, ha, h⟩
    exact ha (by simpa using (show a = (0 : ℝ) • a from h))

end Arche.Drills.Claims.EigenvaluePageB
