import Arche.Drills.Items.TenTimes
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwiceIsNothing

/-!
Certificates for the drills of `library/drills/dev.lin.invariant.diagonal.twice-is-nothing.yaml`.

Eigenvectors and eigenvalues are those of `Arche.Drills.Items.TenTimes`, defined in the words of the
drills. A matrix acts on columns.
-/

open Polynomial Arche.Drills.Items.TenTimes

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The space has a basis that consists of eigenvectors of `T`. -/
def HasEigenbasis (T : V →ₗ[K] V) : Prop :=
  ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i, ∃ l, IsEigenvector T l (b i)

/-- If the eigenvectors span a space of finite dimension, some of them form a basis. -/
theorem hasEigenbasis_of_span [FiniteDimensional K V] (T : V →ₗ[K] V)
    (h : ⊤ ≤ Submodule.span K {v | ∃ l, IsEigenvector T l v}) : HasEigenbasis T := by
  let b := Module.Basis.ofSpan h
  have hf := Module.Finite.finite_basis b
  obtain ⟨n, ⟨e⟩⟩ := hf.exists_equiv_fin
  refine ⟨Fin n, b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h ⟨_, rfl⟩

/-- If all eigenvectors lie in one subspace and there is a basis of them, the subspace is the whole
space. -/
theorem eq_top_of_hasEigenbasis {T : V →ₗ[K] V} (h : HasEigenbasis T) (W : Submodule K V)
    (hW : ∀ l v, IsEigenvector T l v → v ∈ W) : W = ⊤ := by
  obtain ⟨ι, b, hb⟩ := h
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨l, hl⟩ := hb i
  exact hW l _ hl

/-- If a product of different factors `t - l` vanishes at `T`, a space of finite dimension has a basis
of eigenvectors of `T`. -/
theorem hasEigenbasis_of_prod [FiniteDimensional K V] (T : Module.End K V) (s : Finset K)
    (h : aeval T (∏ l ∈ s, (X - C l)) = 0) : HasEigenbasis T := by
  classical
  refine hasEigenbasis_of_span T ?_
  have key : ∀ s : Finset K, LinearMap.ker (aeval T (∏ l ∈ s, (X - C l))) ≤
      Submodule.span K {v | ∃ l, IsEigenvector T l v} := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro v hv; simp_all
    | insert a s ha ih =>
      have hc : IsCoprime (X - C a) (∏ l ∈ s, (X - C l)) :=
        IsCoprime.prod_right fun l hl =>
          isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (by rintro rfl; exact ha hl)).isUnit
      rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc]
      refine sup_le (fun v hv => ?_) ih
      by_cases h0 : v = 0
      · rw [h0]; exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨a, h0, ?_⟩
        simpa [sub_eq_zero] using hv
  have := key s
  rwa [h, LinearMap.ker_zero] at this

end General

/-- **Splitting a table.** The matrix with the rows `(1, 8)` and `(2, 5)` is in exactly one way a sum
`X + Y` with `X` symmetric and `Y` changing its sign under the mirror. The parts are those of the
explanation, so the upper right entries are `5` and `3`, the mean and half the difference of `8` and
`2`. -/
theorem split_a_table :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 8; 2, 5]
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (M = X + Y ∧ X.transpose = X ∧ Y.transpose = -Y) ↔
      X = !![1, 5; 5, 5] ∧ Y = !![0, 3; -3, 0]) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, M = X + Y → X.transpose = X → Y.transpose = -Y →
      X 0 1 = 5 ∧ Y 0 1 = 3) ∧
    (1 / 2 * (8 + 2) = (5 : ℝ) ∧ 1 / 2 * (8 - 2) = (3 : ℝ)) := by
  intro M
  have key : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      (M = X + Y ∧ X.transpose = X ∧ Y.transpose = -Y) ↔
        X = !![1, 5; 5, 5] ∧ Y = !![0, 3; -3, 0] := by
    intro X Y
    constructor
    · rintro ⟨h, hX, hY⟩
      have a := fun i j => congrFun (congrFun h i) j
      have b := fun i j => congrFun (congrFun hX i) j
      have c := fun i j => congrFun (congrFun hY i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.neg_apply] at a b c
      have a00 : (1 : ℝ) = _ := a 0 0
      have a01 : (8 : ℝ) = _ := a 0 1
      have a10 : (2 : ℝ) = _ := a 1 0
      have a11 : (5 : ℝ) = _ := a 1 1
      have b01 := b 0 1
      have c00 := c 0 0
      have c01 := c 0 1
      have c11 := c 1 1
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨key, fun X Y h hX hY => ?_, by norm_num, by norm_num⟩
  obtain ⟨rfl, rfl⟩ := (key X Y).1 ⟨h, hX, hY⟩
  exact ⟨rfl, rfl⟩

/-- **Even and odd.** `f(x) = x³ + 2x² - x + 4` is in exactly one way the sum of an even function `g`
and an odd function `h`: `g(x) = 2x² + 4` and `h(x) = x³ - x`. So `g(2) = 12` and `h(2) = 6`. -/
theorem even_and_odd :
    let f : ℝ → ℝ := fun x => x ^ 3 + 2 * x ^ 2 - x + 4
    (∀ g h : ℝ → ℝ, (f = g + h ∧ (∀ x, g (-x) = g x) ∧ ∀ x, h (-x) = -h x) ↔
      (g = fun x => 2 * x ^ 2 + 4) ∧ h = fun x => x ^ 3 - x) ∧
    (∀ g h : ℝ → ℝ, f = g + h → (∀ x, g (-x) = g x) → (∀ x, h (-x) = -h x) →
      g 2 = 12 ∧ h 2 = 6) ∧
    ∀ x, 1 / 2 * (f x + f (-x)) = 2 * x ^ 2 + 4 ∧ 1 / 2 * (f x - f (-x)) = x ^ 3 - x := by
  intro f
  have key : ∀ g h : ℝ → ℝ, (f = g + h ∧ (∀ x, g (-x) = g x) ∧ ∀ x, h (-x) = -h x) ↔
      (g = fun x => 2 * x ^ 2 + 4) ∧ h = fun x => x ^ 3 - x := by
    intro g h
    constructor
    · rintro ⟨e, hg, hh⟩
      have a : ∀ x, x ^ 3 + 2 * x ^ 2 - x + 4 = g x + h x := fun x => congrFun e x
      constructor <;> funext x <;> have p := a x <;> have q := a (-x) <;>
        rw [hg, hh] at q <;> ring_nf at p q ⊢ <;> linarith
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, fun x => by ring, fun x => by ring⟩
      funext x
      simp only [f, Pi.add_apply]
      ring
  refine ⟨key, fun g h e hg hh => ?_, fun x => ⟨by simp only [f]; ring, by simp only [f]; ring⟩⟩
  obtain ⟨rfl, rfl⟩ := (key g h).1 ⟨e, hg, hh⟩
  norm_num

/-- **Which matrices have a basis of eigenvectors of `ℝ²`?** The first, the fourth and the fifth have
one, the second and the third have none. The first has exactly the eigenvalues `2, 3`. The second has
only `2`, and its eigenvectors are the nonzero multiples of `(1, 0)`. The third has the characteristic
polynomial `t² + 1`, which has no real root, and no eigenvector. The fourth has exactly the eigenvalues
`1, -1`. For the fifth every nonzero column is an eigenvector. -/
theorem which_have_a_basis :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
    (HasEigenbasis (Matrix.mulVecLin A) ∧ ¬ HasEigenbasis (Matrix.mulVecLin B) ∧
      ¬ HasEigenbasis (Matrix.mulVecLin R) ∧ HasEigenbasis (Matrix.mulVecLin S) ∧
      HasEigenbasis (Matrix.mulVecLin D)) ∧
    {l | IsEigenvalue (Matrix.mulVecLin A) l} = {2, 3} ∧
    ({l | IsEigenvalue (Matrix.mulVecLin B) l} = {2} ∧
      ∀ l v, IsEigenvector (Matrix.mulVecLin B) l v → ∃ c : ℝ, c ≠ 0 ∧ v = c • ![1, 0]) ∧
    (R.charpoly = X ^ 2 + 1 ∧ (∀ x : ℝ, x ^ 2 + 1 ≠ 0) ∧
      ∀ l, ¬ IsEigenvalue (Matrix.mulVecLin R) l) ∧
    {l | IsEigenvalue (Matrix.mulVecLin S) l} = {1, -1} ∧
    ∀ v, v ≠ 0 → IsEigenvector (Matrix.mulVecLin D) 2 v := by
  intro A B R S D
  have pos : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) (l m : ℝ),
      IsEigenvector (Matrix.mulVecLin M) l v → IsEigenvector (Matrix.mulVecLin M) m w →
      (∀ u : Fin 2 → ℝ, ∃ a b : ℝ, u = a • v + b • w) → HasEigenbasis (Matrix.mulVecLin M) := by
    intro M v w l m hv hw h
    refine hasEigenbasis_of_span _ fun u _ => ?_
    obtain ⟨a, b, rfl⟩ := h u
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hv⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hw⟩))
  have ev : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (l : ℝ), IsEigenvalue (Matrix.mulVecLin M) l ↔
      (l - M 0 0) * (l - M 1 1) - M 0 1 * M 1 0 = 0 := by
    intro M l
    rw [isEigenvalue_matrix_iff, Matrix.det_fin_two]
    simp
  have eB : {l | IsEigenvalue (Matrix.mulVecLin B) l} = {2} := by
    ext l; rw [Set.mem_ofPred_eq, ev]; simp [B, sub_eq_zero]
  have vB : ∀ l v, IsEigenvector (Matrix.mulVecLin B) l v → ∃ c : ℝ, c ≠ 0 ∧ v = c • ![1, 0] := by
    intro l v h
    have hl : l = 2 := eB.subset ⟨v, h⟩
    subst hl
    have h0 := congrFun h.2 0
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have e : v = v 0 • ![1, 0] := by ext i; fin_cases i <;> simp [h0]
    exact ⟨v 0, fun h' => h.1 (by rw [e, h', zero_smul]), e⟩
  have nR : ∀ l, ¬ IsEigenvalue (Matrix.mulVecLin R) l := by
    intro l; rw [ev]; simp [R]; nlinarith [mul_self_nonneg l]
  have vD : ∀ v, v ≠ 0 → IsEigenvector (Matrix.mulVecLin D) 2 v := by
    refine fun v hv => ⟨hv, ?_⟩
    ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨eB, vB⟩, ⟨?_, ?_, nR⟩, ?_, vD⟩
  · refine pos A ![1, 0] ![1, 1] 2 3 ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun u => ⟨u 0 - u 1, u 1, ?_⟩
    · intro h; simpa using congrFun h 0
    · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct]
    · intro h; simpa using congrFun h 0
    · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp
  · intro h
    have t := eq_top_of_hasEigenbasis h (LinearMap.ker (LinearMap.proj 1)) fun l v hv => by
      obtain ⟨c, -, rfl⟩ := vB l v hv
      simp
    have : (![0, 1] : Fin 2 → ℝ) ∈ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 1) := by
      rw [t]; trivial
    simp at this
  · intro h
    have t := eq_top_of_hasEigenbasis h ⊥ fun l v hv => (nR l ⟨v, hv⟩).elim
    exact bot_ne_top t
  · refine pos S ![1, 1] ![1, -1] 1 (-1) ⟨?_, ?_⟩ ⟨?_, ?_⟩
      fun u => ⟨(u 0 + u 1) / 2, (u 0 - u 1) / 2, ?_⟩
    · intro h; simpa using congrFun h 0
    · ext i; fin_cases i <;> norm_num [S, Matrix.mulVec, dotProduct]
    · intro h; simpa using congrFun h 0
    · ext i; fin_cases i <;> norm_num [S, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp <;> ring
  · refine pos D ![1, 0] ![0, 1] 2 2 (vD _ ?_) (vD _ ?_) fun u => ⟨u 0, u 1, ?_⟩
    · intro h; simpa using congrFun h 0
    · intro h; simpa using congrFun h 1
    · ext i; fin_cases i <;> simp
  · ext l; rw [Set.mem_ofPred_eq, ev]; simp [A, sub_eq_zero]
  · rw [Matrix.charpoly_fin_two]
    simp [R, Matrix.trace_fin_two, Matrix.det_fin_two]
  · intro x; positivity
  · ext l
    have e : l * l - 1 = (l - 1) * (l + 1) := by ring
    rw [Set.mem_ofPred_eq, ev]
    simp [S, e, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Two multiplicities.** The characteristic polynomial is `(t - 5)³`, so `t - 5` divides it exactly
three times. `Av = 5v` says exactly that the second entry of `v` is `0`, and the space of these `v` has
the dimension `2`. There is no basis of eigenvectors. -/
theorem two_multiplicities :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![5, 1, 0; 0, 5, 0; 0, 0, 5]
    A.charpoly = (X - C 5) ^ 3 ∧
    ((X - C 5) ^ 3 ∣ A.charpoly ∧ ¬ (X - C 5) ^ 4 ∣ A.charpoly ∧
      A.charpoly.rootMultiplicity 5 = 3) ∧
    (∀ v, Matrix.mulVec A v = (5 : ℝ) • v ↔ v 1 = 0) ∧
    Module.finrank ℝ (Module.End.eigenspace (Matrix.mulVecLin A) 5) = 2 ∧
    ¬ HasEigenbasis (Matrix.mulVecLin A) := by
  intro A
  have c : A.charpoly = (X - C 5) ^ 3 := by
    simp [A, Matrix.charpoly, Matrix.det_fin_three]; ring
  have k : ∀ v, Matrix.mulVec A v = (5 : ℝ) • v ↔ v 1 = 0 := by
    intro v
    constructor
    · intro h
      have := congrFun h 0
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · intro h
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]
  have e : Module.End.eigenspace (Matrix.mulVecLin A) 5 =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, k]
    simp
  refine ⟨c, ⟨c ▸ dvd_rfl, ?_, ?_⟩, k, ?_, ?_⟩
  · rw [c]
    intro h
    have := natDegree_le_of_dvd h (pow_ne_zero _ (X_sub_C_ne_zero 5))
    simp at this
  · rw [c, rootMultiplicity_X_sub_C_pow]
  · rw [e]
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
    rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective 1), finrank_top] at h
    simp at h
    omega
  · intro h
    have t := eq_top_of_hasEigenbasis h
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) fun l v hv => by
        have hl := (isEigenvalue_matrix_iff A l).1 ⟨v, hv⟩
        have d : (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = (l - 5) ^ 3 := by
          simp [A, Matrix.det_fin_three]; ring
        rw [d] at hl
        have hl : l = 5 := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hl)
        subst hl
        simpa using (k v).1 hv.2
    have : (![0, 1, 0] : Fin 3 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
      rw [t]; trivial
    simp at this

/-- The turn of the real plane by the angle `a`. -/
noncomputable def turn (a : ℝ) : Module.End ℝ (ℝ × ℝ) :=
  (Real.cos a • LinearMap.fst ℝ ℝ ℝ - Real.sin a • LinearMap.snd ℝ ℝ ℝ).prod
    (Real.sin a • LinearMap.fst ℝ ℝ ℝ + Real.cos a • LinearMap.snd ℝ ℝ ℝ)

theorem turn_apply (a x y : ℝ) :
    turn a (x, y) = (Real.cos a * x - Real.sin a * y, Real.sin a * x + Real.cos a * y) := rfl

/-- Two turns, one after the other, are the turn by the sum of the angles. -/
theorem turn_mul (a b : ℝ) : turn a * turn b = turn (a + b) := by
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  rw [mul_apply_eq_comp, turn_apply, turn_apply, turn_apply, Real.cos_add, Real.sin_add]
  ext <;> simp only <;> ring

/-- A turn whose angle has a sine other than `0` has no eigenvector. -/
theorem turn_no_eigenvector {a : ℝ} (ha : Real.sin a ≠ 0) (l : ℝ) (v : ℝ × ℝ) :
    ¬ IsEigenvector (turn a) l v := by
  obtain ⟨x, y⟩ := v
  rintro ⟨h0, h⟩
  rw [turn_apply, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, smul_eq_mul] at h
  have e : Real.sin a * (x ^ 2 + y ^ 2) = 0 := by linear_combination x * h.2 - y * h.1
  have e := (mul_eq_zero.1 e).resolve_left ha
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact h0 (by rw [hx, hy]; rfl)

/-- Without an eigenvector there is no basis of eigenvectors of the plane. -/
theorem turn_no_eigenbasis {a : ℝ} (ha : Real.sin a ≠ 0) : ¬ HasEigenbasis (turn a) := fun h =>
  bot_ne_top (eq_top_of_hasEigenbasis h ⊥ fun l v hv => (turn_no_eigenvector ha l v hv).elim)

/-- **Which equations force a basis of eigenvectors?** On every real space of finite dimension
`T² = T`, `T² = 1` and `T³ = 4T` do, and the three polynomials are the products of the explanation.
`T² = 0` does not: `T(x, y) = (y, 0)` satisfies it, and all its eigenvectors lie on the line `y = 0`.
`T² = -1` does not: the turn by a right angle satisfies it and has no eigenvector. -/
theorem which_equations :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : Module.End ℝ V),
      (T ^ 2 = T → HasEigenbasis T) ∧ (T ^ 2 = 1 → HasEigenbasis T) ∧
      (T ^ 3 = (4 : ℝ) • T → HasEigenbasis T)) ∧
    ((X ^ 2 - X : ℝ[X]) = X * (X - 1) ∧ (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) ∧
      (X ^ 3 - 4 * X : ℝ[X]) = X * (X - 2) * (X + 2)) ∧
    (∃ T : Module.End ℝ (ℝ × ℝ), (∀ x y, T (x, y) = (y, 0)) ∧ T ^ 2 = 0 ∧
      (∀ l v, IsEigenvector T l v → v.2 = 0) ∧ ¬ HasEigenbasis T) ∧
    ((∀ x y, turn (Real.pi / 2) (x, y) = (-y, x)) ∧ turn (Real.pi / 2) ^ 2 = -1 ∧
      (∀ l v, ¬ IsEigenvector (turn (Real.pi / 2)) l v) ∧
      ¬ HasEigenbasis (turn (Real.pi / 2))) := by
  have q : ∀ x y, turn (Real.pi / 2) (x, y) = (-y, x) := by
    intro x y; rw [turn_apply]; simp
  have hs : Real.sin (Real.pi / 2) ≠ 0 := by simp
  refine ⟨?_, ⟨by ring, by ring, by ring⟩, ?_, q, ?_, turn_no_eigenvector hs, turn_no_eigenbasis hs⟩
  · intro V _ _ _ T
    have c2 : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
    refine ⟨fun h => hasEigenbasis_of_prod T {0, 1} ?_, fun h => hasEigenbasis_of_prod T {1, -1} ?_,
      fun h => hasEigenbasis_of_prod T {0, 2, -2} ?_⟩
    · have e : ∏ l ∈ ({0, 1} : Finset ℝ), (X - C l) = X ^ 2 - X := by
        rw [Finset.prod_pair (by norm_num)]; simp; ring
      rw [e]; simp [h]
    · have e : ∏ l ∈ ({1, -1} : Finset ℝ), (X - C l) = X ^ 2 - 1 := by
        rw [Finset.prod_pair (by norm_num)]; simp; ring
      rw [e]; simp [h]
    · have e : ∏ l ∈ ({0, 2, -2} : Finset ℝ), (X - C l) = X ^ 3 - C 4 * X := by
        have c4 : (C (4 : ℝ) : ℝ[X]) = 4 := rfl
        rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
        simp only [C_neg, C_0, c2, c4]; ring
      rw [e, map_sub, map_mul, map_pow, aeval_X, aeval_C, h, Algebra.smul_def, sub_self]
  · refine ⟨S, fun _ _ => rfl, ?_, ?_⟩
    · refine LinearMap.ext fun ⟨x, y⟩ => ?_
      rw [pow_two]; rfl
    · have hv : ∀ l v, IsEigenvector S l v → v.2 = 0 := by
        rintro l ⟨x, y⟩ hv
        have h : ((y, 0) : ℝ × ℝ) = (l * x, l * y) := hv.2
        rw [Prod.mk.injEq] at h
        rcases mul_eq_zero.1 h.2.symm with hl | hy
        · rw [hl, zero_mul] at h; exact h.1
        · exact hy
      refine ⟨hv, fun h => ?_⟩
      have t := eq_top_of_hasEigenbasis h (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) hv
      have : ((0, 1) : ℝ × ℝ) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by rw [t]; trivial
      simp at this
  · refine LinearMap.ext fun ⟨x, y⟩ => ?_
    rw [pow_two, mul_apply_eq_comp, q, q]
    rfl

/-- If `v = x + y` with `Tx = 2x` and `Ty = 3y`, then `Tv = 2x + 3y` and `x = 3v - Tv`. -/
theorem part_formula {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V) (v x y : V)
    (e : v = x + y) (hx : T x = (2 : ℝ) • x) (hy : T y = (3 : ℝ) • y) :
    T v = (2 : ℝ) • x + (3 : ℝ) • y ∧ x = (3 : ℝ) • v + (-1 : ℝ) • T v := by
  have h : T v = (2 : ℝ) • x + (3 : ℝ) • y := by rw [e, map_add, hx, hy]
  exact ⟨h, by rw [h, e]; module⟩

/-- **Finding the part.** On every real space, of any dimension, if `(T - 2)(T - 3) = 0`, then every `v`
is a sum `x + y` with `Tx = 2x` and `Ty = 3y`. In each such sum `Tv = 2x + 3y` and
`x = 3v - Tv = L(T)v` with `L(t) = 3 - t`, which is `1` at `2` and `0` at `3`. Conversely `a = 3` and
`b = -1` are the only numbers with `x = av + bTv` for all such `T` and `v`. -/
theorem find_the_part :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V),
      (T - algebraMap ℝ _ 2) * (T - algebraMap ℝ _ 3) = 0 → ∀ v,
      (∃ x y, v = x + y ∧ T x = (2 : ℝ) • x ∧ T y = (3 : ℝ) • y) ∧
      ∀ x y, v = x + y → T x = (2 : ℝ) • x → T y = (3 : ℝ) • y →
        T v = (2 : ℝ) • x + (3 : ℝ) • y ∧ x = (3 : ℝ) • v + (-1 : ℝ) • T v ∧
          x = aeval T (C 3 - X : ℝ[X]) v) ∧
    ((∀ t : ℝ, (t - 3) / (2 - 3) = 3 - t) ∧ (C 3 - X : ℝ[X]).eval 2 = 1 ∧
      (C 3 - X : ℝ[X]).eval 3 = 0) ∧
    ∀ a b : ℝ, (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V),
      (T - algebraMap ℝ _ 2) * (T - algebraMap ℝ _ 3) = 0 → ∀ v x y, v = x + y →
        T x = (2 : ℝ) • x → T y = (3 : ℝ) • y → x = a • v + b • T v) ↔ a = 3 ∧ b = -1 := by
  refine ⟨?_, ⟨fun t => by ring, by simp; norm_num, by simp⟩, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · intro V _ _ T hT v
    have h : T (T v) - (3 : ℝ) • T v - (2 : ℝ) • (T v - (3 : ℝ) • v) = 0 := by
      have := LinearMap.congr_fun hT v
      simpa [Module.algebraMap_end_apply] using this
    refine ⟨⟨(3 : ℝ) • v - T v, T v - (2 : ℝ) • v, by module, ?_, ?_⟩, fun x y e hx hy => ?_⟩
    · rw [map_sub, map_smul]
      linear_combination (norm := module) -h
    · rw [map_sub, map_smul]
      linear_combination (norm := module) h
    · obtain ⟨h1, h2⟩ := part_formula T v x y e hx hy
      refine ⟨h1, h2, h2.trans ?_⟩
      rw [map_sub, aeval_C, aeval_X, LinearMap.sub_apply, Module.algebraMap_end_apply]
      module
  · have h2 := h ℝ (algebraMap ℝ _ 2) (by simp) 1 1 0 (by simp) (by simp) (by simp)
    have h3 := h ℝ (algebraMap ℝ _ 3) (by simp) 1 0 1 (by simp) (by simp) (by simp)
    simp at h2 h3
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ V _ _ T - v x y e hx hy
    exact (part_formula T v x y e hx hy).2

/-- The operator `P(x, y, z, w) = (w, x, y, z)` on the space of four coordinates from `K`. -/
def P (K : Type*) [Field K] : Module.End K (Fin 4 → K) where
  toFun v := ![v 3, v 0, v 1, v 2]
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

/-- Over every field: `P⁴ = 1`, the eigenvalues of `P` are the `l` with `l⁴ = 1`, and the eigenspace is
the line of `(1, l⁻¹, l⁻², l⁻³)`. -/
theorem P_general (K : Type*) [Field K] :
    P K ^ 4 = 1 ∧ (∀ l, IsEigenvalue (P K) l ↔ l ^ 4 = 1) ∧
    ∀ l : K, l ^ 4 = 1 → IsEigenvector (P K) l ![1, l⁻¹, l⁻¹ ^ 2, l⁻¹ ^ 3] ∧
      Module.End.eigenspace (P K) l = Submodule.span K {![1, l⁻¹, l⁻¹ ^ 2, l⁻¹ ^ 3]} ∧
      Module.finrank K (Module.End.eigenspace (P K) l) = 1 := by
  have p4 : P K ^ 4 = 1 := by
    refine LinearMap.ext fun v => ?_
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp]
    ext i; fin_cases i <;> rfl
  have ev : ∀ l : K, l ^ 4 = 1 → IsEigenvector (P K) l ![1, l⁻¹, l⁻¹ ^ 2, l⁻¹ ^ 3] := by
    intro l hl
    have h0 : l ≠ 0 := by rintro rfl; simp at hl
    refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
    ext i; fin_cases i
    · change l⁻¹ ^ 3 = l * 1
      field_simp; exact hl.symm
    · change 1 = l * l⁻¹
      field_simp
    · change l⁻¹ = l * l⁻¹ ^ 2
      field_simp
    · change l⁻¹ ^ 2 = l * l⁻¹ ^ 3
      field_simp
  refine ⟨p4, fun l => ⟨?_, fun h => ⟨_, ev l h⟩⟩, fun l hl => ?_⟩
  · rintro ⟨v, h0, h⟩
    have h4 : (P K ^ 4) v = l ^ 4 • v := by
      simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, h, map_smul, smul_smul, mul_assoc]
    rw [p4, one_apply_eq_self] at h4
    have : (l ^ 4 - 1) • v = 0 := by rw [sub_smul, ← h4, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h0)
  · have hs : Module.End.eigenspace (P K) l =
        Submodule.span K {![1, l⁻¹, l⁻¹ ^ 2, l⁻¹ ^ 3]} := by
      have h0 : l ≠ 0 := by rintro rfl; simp at hl
      refine le_antisymm (fun v hv => ?_) ?_
      · rw [Module.End.mem_eigenspace_iff] at hv
        have h1 : v 0 = l * v 1 := congrFun hv 1
        have h2 : v 1 = l * v 2 := congrFun hv 2
        have h3 : v 2 = l * v 3 := congrFun hv 3
        refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
        ext i; fin_cases i
        · simp
        · simp [h1]; field_simp
        · simp [h1, h2]; field_simp
        · simp [h1, h2, h3]; field_simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Module.End.mem_eigenspace_iff.2 (ev l hl).2
    exact ⟨ev l hl, hs, by rw [hs, finrank_span_singleton (ev l hl).1]⟩

/-- **Four in a circle.** `P⁴ = 1`. On `ℂ⁴` the eigenvalues are exactly `1, -1, i, -i`, four numbers. On
`ℝ⁴` they are exactly `1, -1`, two numbers. The space of all `v` in `ℝ⁴` with `Pv = -v` is the line of
`(1, -1, 1, -1)`, of dimension `1`. Every eigenspace, complex or real, is a line, spanned by
`(1, l⁻¹, l⁻², l⁻³)`. -/
theorem four_in_a_circle :
    ((∀ x y z w : ℂ, P ℂ ![x, y, z, w] = ![w, x, y, z]) ∧
      ∀ x y z w : ℝ, P ℝ ![x, y, z, w] = ![w, x, y, z]) ∧
    (P ℂ ^ 4 = 1 ∧ P ℝ ^ 4 = 1) ∧
    ({l : ℂ | l ^ 4 = 1} = {1, -1, Complex.I, -Complex.I} ∧
      {l | IsEigenvalue (P ℂ) l} = {1, -1, Complex.I, -Complex.I} ∧
      {l | IsEigenvalue (P ℂ) l}.ncard = 4) ∧
    ({l | IsEigenvalue (P ℝ) l} = {1, -1} ∧ {l | IsEigenvalue (P ℝ) l}.ncard = 2) ∧
    (∃ E : Submodule ℝ (Fin 4 → ℝ), (∀ v, v ∈ E ↔ P ℝ v = -v) ∧
      E = Submodule.span ℝ {![1, -1, 1, -1]} ∧ Module.finrank ℝ E = 1) ∧
    (∀ l, IsEigenvalue (P ℂ) l → IsEigenvector (P ℂ) l ![1, l⁻¹, l⁻¹ ^ 2, l⁻¹ ^ 3] ∧
      Module.finrank ℂ (Module.End.eigenspace (P ℂ) l) = 1) ∧
    ∀ l, IsEigenvalue (P ℝ) l → Module.finrank ℝ (Module.End.eigenspace (P ℝ) l) = 1 := by
  obtain ⟨c4, ce, cs⟩ := P_general ℂ
  obtain ⟨r4, re, rs⟩ := P_general ℝ
  have hc : {l : ℂ | l ^ 4 = 1} = {1, -1, Complex.I, -Complex.I} := by
    ext l
    have e : l ^ 4 - 1 = (l - 1) * ((l + 1) * ((l - Complex.I) * (l + Complex.I))) := by
      linear_combination (l ^ 2 - 1) * Complex.I_sq
    rw [Set.mem_ofPred_eq, ← sub_eq_zero, e]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hc' : {l | IsEigenvalue (P ℂ) l} = {1, -1, Complex.I, -Complex.I} := by
    rw [← hc]; ext l; exact ce l
  have hr : {l | IsEigenvalue (P ℝ) l} = {1, -1} := by
    ext l
    rw [Set.mem_ofPred_eq, re]
    constructor
    · intro h
      have e : (l - 1) * (l + 1) = 0 := by
        have : (l ^ 2 + 1) * ((l - 1) * (l + 1)) = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using e
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ⟨c4, r4⟩, ⟨hc, hc', ?_⟩, ⟨hr, ?_⟩,
    ⟨Module.End.eigenspace (P ℝ) (-1), fun v => ?_, ?_, (rs (-1) (by norm_num)).2.2⟩,
    fun l hl => ⟨(cs l ((ce l).1 hl)).1, (cs l ((ce l).1 hl)).2.2⟩,
    fun l hl => (rs l ((re l).1 hl)).2.2⟩
  · have e : {l : ℂ | l ^ 4 = 1} = (nthRootsFinset 4 (1 : ℂ) : Set ℂ) := by ext l; simp
    rw [hc', ← hc, e, Set.ncard_coe_finset,
      (Complex.isPrimitiveRoot_exp 4 (by norm_num)).card_nthRootsFinset]
  · rw [hr, Set.ncard_pair (by norm_num)]
  · rw [Module.End.mem_eigenspace_iff, neg_one_smul]
  · rw [(rs (-1) (by norm_num)).2.1]
    norm_num

/-- The numbers modulo `7` are a field. -/
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- **Which fields allow it?** In every finite dimension: over `ℂ` the equation `T⁵ = 1` gives a basis
of eigenvectors, over `ℝ` the equation `T² = 1` does, and over the numbers modulo `7` the equation
`T³ = 1` does. The numbers of roots are those of the explanation. Over `ℝ` the equation `T³ = 1` does
not: the turn by a third of a full turn has no eigenvector. Modulo `2` the equation `T² = 1` does not:
for `(x + y, y)` all eigenvectors lie on the line `y = 0`. -/
theorem which_fields_allow_it :
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : Module.End ℂ V),
      T ^ 5 = 1 → HasEigenbasis T) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : Module.End ℝ V),
      T ^ 2 = 1 → HasEigenbasis T) ∧
    (turn (2 * Real.pi / 3) ^ 3 = 1 ∧
      (∀ l v, ¬ IsEigenvector (turn (2 * Real.pi / 3)) l v) ∧
      ¬ HasEigenbasis (turn (2 * Real.pi / 3))) ∧
    (∃ T : Module.End (ZMod 2) (ZMod 2 × ZMod 2), (∀ x y, T (x, y) = (x + y, y)) ∧ T ^ 2 = 1 ∧
      (∀ l v, IsEigenvector T l v → v.2 = 0) ∧ ¬ HasEigenbasis T) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] [FiniteDimensional (ZMod 7) V]
      (T : Module.End (ZMod 7) V), T ^ 3 = 1 → HasEigenbasis T) ∧
    ({l : ℂ | l ^ 5 = 1}.ncard = 5 ∧ {l : ℝ | l ^ 2 = 1} = {1, -1} ∧
      {l : ZMod 7 | l ^ 3 = 1} = {1, 2, 4}) := by
  have z := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  refine ⟨fun T h => ?_, fun T h => (which_equations.1 T).2.1 h, ⟨?_, ?_⟩, ?_, fun T h => ?_,
    ?_, ?_, ?_⟩
  · refine hasEigenbasis_of_prod T (nthRootsFinset 5 (1 : ℂ)) ?_
    rw [← X_pow_sub_one_eq_prod (by norm_num) z]
    simp [h]
  · rw [pow_succ, pow_two, turn_mul, turn_mul]
    have e : 2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3 = 2 * Real.pi := by ring
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    rw [e, turn_apply]
    simp
  · have hs : Real.sin (2 * Real.pi / 3) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    exact ⟨turn_no_eigenvector hs, turn_no_eigenbasis hs⟩
  · let T : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
      (LinearMap.fst _ _ _ + LinearMap.snd _ _ _).prod (LinearMap.snd _ _ _)
    have hv : ∀ l v, IsEigenvector T l v → v.2 = 0 := by
      have : ∀ l x y : ZMod 2, (x + y, y) = (l * x, l * y) → y = 0 := by decide
      rintro l ⟨x, y⟩ h
      exact this l x y h.2
    refine ⟨T, fun _ _ => rfl, ?_, hv, fun h => ?_⟩
    · refine LinearMap.ext fun ⟨x, y⟩ => ?_
      have : ∀ x y : ZMod 2, (x + y + y, y) = (x, y) := by decide
      rw [pow_two]
      exact this x y
    · have t := eq_top_of_hasEigenbasis h (LinearMap.ker (LinearMap.snd (ZMod 2) _ _)) hv
      have : ((0, 1) : ZMod 2 × ZMod 2) ∈ LinearMap.ker (LinearMap.snd (ZMod 2) _ _) := by
        rw [t]; trivial
      simp at this
  · refine hasEigenbasis_of_prod T {1, 2, 4} ?_
    have e : ∏ l ∈ ({1, 2, 4} : Finset (ZMod 7)), (X - C l) = X ^ 3 - 1 := by
      have c2 : (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 := rfl
      have c4 : (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 := rfl
      have h7 : (7 : (ZMod 7)[X]) = 0 := by
        have : (C (7 : ZMod 7) : (ZMod 7)[X]) = 0 := by
          rw [show (7 : ZMod 7) = 0 by decide, C_0]
        exact this
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), c2, c4, C_1]
      linear_combination (-X ^ 2 + 2 * X - 1) * h7
    rw [e]; simp [h]
  · have e : {l : ℂ | l ^ 5 = 1} = (nthRootsFinset 5 (1 : ℂ) : Set ℂ) := by
      ext l; simp
    rw [e, Set.ncard_coe_finset, z.card_nthRootsFinset]
  · ext l; simp
  · ext l; revert l; decide

end Arche.Drills.Items.TwiceIsNothing
