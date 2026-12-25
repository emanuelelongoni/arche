import Arche.Developments.TenTimes.Claim6
import Arche.Drills.Items.TenTimes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.LinearAlgebra.Charpoly.Quotient

set_option autoImplicit false

namespace Arche.Drills.Items.DeckOfCards

/-!
Certificates for the drills of `library/drills/dev.lin.invariant.blocks.deck-of-cards.yaml`.

Eigenvectors and eigenvalues are those of `Arche.Drills.Items.TenTimes`, in the words of the drills:
`v ≠ 0` and `T v = l v`. A matrix acts on columns, and column `j` of the matrix of `T` holds the
coordinates of `T (b j)`. The basis vectors `b₁, b₂, b₃` of the drills are `b 0, b 1, b 2`.
-/

open Polynomial Module
open Arche.Drills.Items.TenTimes (IsEigenvector IsEigenvalue isEigenvalue_iff
  isEigenvalue_matrix_iff)

/-- `T` keeps the subspace `U`: `T u ∈ U` for every `u ∈ U`. -/
def Kept {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (U : Submodule K V) : Prop := ∀ u ∈ U, T u ∈ U

/-- A span is kept exactly if the images of the spanning vectors lie in it. -/
theorem kept_span_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (s : Set V) : Kept T (Submodule.span K s) ↔ ∀ v ∈ s, T v ∈ Submodule.span K s :=
  ⟨fun h v hv => h v (Submodule.subset_span hv),
    fun h => (Submodule.span_le (p := (Submodule.span K s).comap T)).2 h⟩

/-- **Which spans are kept?** Let `T` have the matrix with the rows `(2, 1, 5)`, `(0, 3, 0)`,
`(0, 4, 1)` in a basis `b₁, b₂, b₃` of a real vector space. Then `T b₁ = 2b₁`,
`T b₂ = b₁ + 3b₂ + 4b₃`, `T b₃ = 5b₁ + b₃`. The spans of `b₁` and of `b₁, b₃` are kept; those of
`b₁, b₂`, of `b₃` and of `b₂, b₃` are not. Every span of basis vectors with `b₂` but without `b₁` or
without `b₃` is not kept. -/
theorem which_spans {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 3) ℝ V)
    (T : V →ₗ[ℝ] V) (hT : LinearMap.toMatrix b b T = !![2, 1, 5; 0, 3, 0; 0, 4, 1]) :
    (T (b 0) = (2 : ℝ) • b 0 ∧ T (b 1) = b 0 + (3 : ℝ) • b 1 + (4 : ℝ) • b 2 ∧
      T (b 2) = (5 : ℝ) • b 0 + b 2) ∧
    Kept T (Submodule.span ℝ {b 0}) ∧
    ¬ Kept T (Submodule.span ℝ {b 0, b 1}) ∧
    Kept T (Submodule.span ℝ {b 0, b 2}) ∧
    ¬ Kept T (Submodule.span ℝ {b 2}) ∧
    ¬ Kept T (Submodule.span ℝ {b 1, b 2}) ∧
    ∀ s : Set (Fin 3), 1 ∈ s → (0 ∉ s ∨ 2 ∉ s) → ¬ Kept T (Submodule.span ℝ (b '' s)) := by
  have col : ∀ j, T (b j) = ∑ i, (!![2, 1, 5; 0, 3, 0; 0, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ) i j • b i := by
    intro j
    rw [← hT]
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr _).symm
  have h0 : T (b 0) = (2 : ℝ) • b 0 := by simp [col, Fin.sum_univ_three]
  have h1 : T (b 1) = b 0 + (3 : ℝ) • b 1 + (4 : ℝ) • b 2 := by simp [col, Fin.sum_univ_three]
  have h2 : T (b 2) = (5 : ℝ) • b 0 + b 2 := by simp [col, Fin.sum_univ_three]
  -- a vector of the span of some basis vectors has the coordinate 0 at the others
  have out : ∀ (s : Set (Fin 3)) (i : Fin 3) (v : V), i ∉ s → v ∈ Submodule.span ℝ (b '' s) →
      b.repr v i = 0 := by
    intro s i v hi hv
    by_contra h
    exact hi (b.mem_span_image.1 hv (Finsupp.mem_support_iff.2 h))
  have gen : ∀ s : Set (Fin 3), 1 ∈ s → (0 ∉ s ∨ 2 ∉ s) →
      ¬ Kept T (Submodule.span ℝ (b '' s)) := by
    intro s hs h k
    have m := k _ (Submodule.subset_span ⟨1, hs, rfl⟩)
    rw [h1] at m
    rcases h with h | h
    · simpa [Finsupp.single_apply] using out s 0 _ h m
    · simpa [Finsupp.single_apply] using out s 2 _ h m
  refine ⟨⟨h0, h1, h2⟩, ?_, ?_, ?_, ?_, ?_, gen⟩
  · rw [kept_span_iff]
    rintro _ rfl
    rw [h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have := gen {0, 1} (by simp) (by simp)
    rwa [Set.image_pair] at this
  · rw [kept_span_iff]
    have m0 : b 0 ∈ Submodule.span ℝ {b 0, b 2} := Submodule.subset_span (by simp)
    have m2 : b 2 ∈ Submodule.span ℝ {b 0, b 2} := Submodule.subset_span (by simp)
    rintro _ (rfl | rfl)
    · rw [h0]; exact Submodule.smul_mem _ _ m0
    · rw [h2]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ m0) m2
  · intro k
    have m := k _ (Submodule.subset_span rfl)
    rw [h2, ← Set.image_singleton] at m
    simpa [Finsupp.single_apply] using out {2} 0 _ (by simp) m
  · have := gen {1, 2} (by simp) (by simp)
    rwa [Set.image_pair] at this

/-- The map `T(x, y) = (4x + y, 2x + 3y)` of the real plane. -/
def P : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  ((4 : ℝ) • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod
    ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • LinearMap.snd ℝ ℝ ℝ)

/-- The line `x - y = c` of the real plane. -/
def parallel (c : ℝ) : Set (ℝ × ℝ) := {p | p.1 - p.2 = c}

/-- **Where the parallels go.** `T(x, y) = (4x + y, 2x + 3y)` keeps the line `U` through `0` and
`(1, 1)`, and its parallels `v + U` are the lines `x - y = c`. `T` maps the line `x - y = c` into the
line `x - y = d` exactly if `d = 2c`; so `3` gives `6` and `0` gives `0`. On `U` the map is
multiplication by `5`, and on the quotient by `U` it is multiplication by `2`. -/
theorem where_the_parallels_go :
    let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(1, 1)}
    (∀ x y, P (x, y) = (4 * x + y, 2 * x + 3 * y)) ∧
    (∀ v : ℝ × ℝ, {p | p - v ∈ U} = parallel (v.1 - v.2)) ∧
    (∀ d, Set.MapsTo P (parallel 3) (parallel d) ↔ d = 6) ∧
    (∀ d, Set.MapsTo P (parallel 0) (parallel d) ↔ d = 0) ∧
    (∀ c d, Set.MapsTo P (parallel c) (parallel d) ↔ d = 2 * c) ∧
    P (1, 1) = (5, 5) ∧ (∀ u ∈ U, P u = (5 : ℝ) • u) ∧
    ∃ h : U ≤ U.comap P, ∀ q, U.mapQ U P h q = (2 : ℝ) • q := by
  intro U
  have hP : ∀ x y, P (x, y) = (4 * x + y, 2 * x + 3 * y) := fun x y => by simp [P]
  have hU : ∀ p : ℝ × ℝ, p ∈ U ↔ p.1 = p.2 := by
    rintro ⟨x, y⟩
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, h⟩
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h
      exact h.1.symm.trans h.2
    · intro h
      exact ⟨x, by simpa using h⟩
  have key : ∀ c d, Set.MapsTo P (parallel c) (parallel d) ↔ d = 2 * c := by
    intro c d
    constructor
    · intro h
      have m : P (c, 0) ∈ parallel d := h (show c - 0 = c by ring)
      rw [hP] at m
      have m' : 4 * c + 0 - (2 * c + 3 * 0) = d := m
      linarith
    · rintro rfl ⟨x, y⟩ h
      have h' : x - y = c := h
      rw [hP]
      change 4 * x + y - (2 * x + 3 * y) = 2 * c
      linarith
  have five : ∀ u ∈ U, P u = (5 : ℝ) • u := by
    rintro ⟨x, y⟩ h
    have h' : x = y := (hU _).1 h
    rw [hP, h']
    ext <;> simp <;> ring
  refine ⟨hP, ?_, fun d => ?_, fun d => ?_, key, ?_, five, fun u hu => ?_, fun q => ?_⟩
  · intro v
    ext p
    change p - v ∈ U ↔ p.1 - p.2 = v.1 - v.2
    rw [hU, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> linarith
  · rw [key]; norm_num
  · rw [key]; norm_num
  · rw [hP]; norm_num
  · change P u ∈ U
    rw [five u hu]
    exact U.smul_mem _ hu
  · obtain ⟨⟨x, y⟩, rfl⟩ := U.mkQ_surjective q
    change U.mkQ (P (x, y)) = (2 : ℝ) • U.mkQ (x, y)
    rw [← map_smul, ← sub_eq_zero, ← map_sub, U.mkQ_apply, Submodule.Quotient.mk_eq_zero, hU, hP]
    simp
    ring

/-- **A 4 by 4 matrix with two blocks.** The matrix has the determinant `-40` and the trace `10`, and
exactly the eigenvalues `4, -1, 5, 2`; the largest is `5` and the smallest is `-1`. The two blocks have
the polynomials `t² - 3t - 4 = (t - 4)(t + 1)` and `(t - 5)(t - 2)`, the determinants `-4` and `10` and
the traces `3` and `7`. The determinant, the trace and the eigenvalues are the same for every choice of
the four entries `p, q, r, s` in the upper right block. -/
theorem four_by_four :
    let M : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      fun p q r s => !![1, 2, p, q; 3, 2, r, s; 0, 0, 5, 0; 0, 0, 9, 2]
    let N := M 7 8 6 5
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 9, 2]
    (N.det = -40 ∧ N.trace = 10 ∧
      IsGreatest {l | IsEigenvalue (Matrix.mulVecLin N) l} 5 ∧
      IsLeast {l | IsEigenvalue (Matrix.mulVecLin N) l} (-1)) ∧
    (A.charpoly = X ^ 2 - 3 * X - 4 ∧ A.charpoly = (X - 4) * (X + 1) ∧
      B.charpoly = (X - 5) * (X - 2)) ∧
    (A.det = -4 ∧ B.det = 10 ∧ A.trace = 3 ∧ B.trace = 7) ∧
    ∀ p q r s, (M p q r s).det = -40 ∧ (M p q r s).trace = 10 ∧
      {l | IsEigenvalue (Matrix.mulVecLin (M p q r s)) l} = {4, -1, 5, 2} := by
  intro M N A B
  have all : ∀ p q r s, (M p q r s).det = -40 ∧ (M p q r s).trace = 10 ∧
      {l | IsEigenvalue (Matrix.mulVecLin (M p q r s)) l} = {4, -1, 5, 2} := by
    intro p q r s
    refine ⟨?_, ?_, ?_⟩
    · simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    · simp [M, Matrix.trace, Fin.sum_univ_succ]
      norm_num
    · ext l
      have e : (l • (1 : Matrix (Fin 4) (Fin 4) ℝ) - M p q r s).det =
          (l - 4) * ((l + 1) * ((l - 5) * (l - 2))) := by
        simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.one_apply]
        ring
      rw [Set.mem_ofPred_eq, isEigenvalue_matrix_iff, e, mul_eq_zero, mul_eq_zero, mul_eq_zero,
        sub_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      simp
  have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
  have h3 : (C (3 : ℝ) : ℝ[X]) = 3 := rfl
  have h4 : (C (-4 : ℝ) : ℝ[X]) = -4 := by rw [C_neg]; rfl
  have h7 : (C (7 : ℝ) : ℝ[X]) = 7 := rfl
  have h10 : (C (10 : ℝ) : ℝ[X]) = 10 := rfl
  have dA : A.det = -4 := by norm_num [A, Matrix.det_fin_two]
  have dB : B.det = 10 := by norm_num [B, Matrix.det_fin_two]
  have tA : A.trace = 3 := by norm_num [A, Matrix.trace_fin_two]
  have tB : B.trace = 7 := by norm_num [B, Matrix.trace_fin_two]
  have cA : A.charpoly = X ^ 2 - 3 * X - 4 := by
    rw [Matrix.charpoly_fin_two, tA, dA, h3, h4]; ring
  obtain ⟨d, t, e⟩ := all 7 8 6 5
  refine ⟨⟨d, t, ?_, ?_⟩, ⟨cA, by rw [cA]; ring, ?_⟩, ⟨dA, dB, tA, tB⟩, all⟩
  · rw [e]
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl | rfl) <;> norm_num
  · rw [e]
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl | rfl) <;> norm_num
  · rw [Matrix.charpoly_fin_two, tB, dB, h7, h10]; ring

/-- **The other two eigenvalues.** Let `T` be an operator on a real vector space of dimension `3` with
the trace `9`, the determinant `24` and a vector `v ≠ 0` with `T v = 4v`. Then `T` keeps the line of
`v`; on the quotient, which has dimension `2`, it has the trace `5`, the determinant `6` and the
polynomial `t² - 5t + 6 = (t - 2)(t - 3)`; the polynomial of `T` is `(t - 4)(t - 2)(t - 3)`, and its
eigenvalues are exactly `4, 2, 3`. The last part says that there is such an operator. -/
theorem the_other_two :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V),
      finrank ℝ V = 3 → LinearMap.trace ℝ V T = 9 → LinearMap.det T = 24 → v ≠ 0 →
      T v = (4 : ℝ) • v →
      {l | IsEigenvalue T l} = {4, 2, 3} ∧ T.charpoly = (X - 4) * ((X - 2) * (X - 3)) ∧
      ∃ h : Submodule.span ℝ {v} ≤ (Submodule.span ℝ {v}).comap T,
        let Q := (Submodule.span ℝ {v}).mapQ (Submodule.span ℝ {v}) T h
        finrank ℝ (V ⧸ Submodule.span ℝ {v}) = 2 ∧ LinearMap.trace ℝ _ Q = 5 ∧
          LinearMap.det Q = 6 ∧ Q.charpoly = X ^ 2 - 5 * X + 6 ∧
          Q.charpoly = (X - 2) * (X - 3)) ∧
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (v : Fin 3 → ℝ),
      LinearMap.trace ℝ _ T = 9 ∧ LinearMap.det T = 24 ∧ v ≠ 0 ∧ T v = (4 : ℝ) • v := by
  have c2 : (C (2 : ℝ) : ℝ[X]) = 2 := rfl
  have c3 : (C (3 : ℝ) : ℝ[X]) = 3 := rfl
  have c4 : (C (4 : ℝ) : ℝ[X]) = 4 := rfl
  have c5 : (C (5 : ℝ) : ℝ[X]) = 5 := rfl
  have c6 : (C (6 : ℝ) : ℝ[X]) = 6 := rfl
  constructor
  · intro V _ _ _ T v hV ht hd hv hTv
    have h : Submodule.span ℝ {v} ≤ (Submodule.span ℝ {v}).comap T := by
      refine (kept_span_iff T {v}).2 fun w hw => ?_
      obtain rfl : w = v := hw
      rw [hTv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 : finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv
    have hQ : finrank ℝ (V ⧸ Submodule.span ℝ {v}) = 2 := by
      have := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {v})
      omega
    -- on the line of `v` the polynomial is `X - 4`
    let R : Module.End ℝ (Submodule.span ℝ {v}) := T.restrict h
    have cU : R.charpoly = X - C 4 := by
      have ev : R.HasEigenvalue 4 := by
        rw [← isEigenvalue_iff]
        refine ⟨⟨v, Submodule.subset_span rfl⟩, fun e => hv (congrArg Subtype.val e), ?_⟩
        exact Subtype.ext hTv
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← dvd_iff_isRoot] at ev
      refine (eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C _) (LinearMap.charpoly_monic _)
        ev ?_)
      rw [LinearMap.charpoly_natDegree, h1, natDegree_X_sub_C]
    have prod := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ T h
    let Q := (Submodule.span ℝ {v}).mapQ (Submodule.span ℝ {v}) T h
    let c := Module.finBasisOfFinrankEq ℝ _ hQ
    let b := Module.finBasisOfFinrankEq ℝ V hV
    have cQ : Q.charpoly = X ^ 2 - C (LinearMap.trace ℝ _ Q) * X + C (LinearMap.det Q) := by
      rw [← LinearMap.charpoly_toMatrix Q c, Matrix.charpoly_fin_two, LinearMap.det_toMatrix,
        ← LinearMap.trace_eq_matrix_trace]
    have full : T.charpoly =
        (X - C 4) * (X ^ 2 - C (LinearMap.trace ℝ _ Q) * X + C (LinearMap.det Q)) := by
      rw [prod, cU, ← cQ]
    have expand : T.charpoly = X ^ 3 - C (LinearMap.trace ℝ _ Q + 4) * X ^ 2 +
        C (LinearMap.det Q + 4 * LinearMap.trace ℝ _ Q) * X - C (4 * LinearMap.det Q) := by
      rw [full]; simp only [C_add, C_mul]; ring
    have dQ : LinearMap.det Q = 6 := by
      have e := Matrix.det_eq_sign_charpoly_coeff (LinearMap.toMatrix b b T)
      rw [LinearMap.det_toMatrix, LinearMap.charpoly_toMatrix, expand, hd] at e
      simp [coeff_X, coeff_C] at e
      linarith
    have tQ : LinearMap.trace ℝ _ Q = 5 := by
      have e := Matrix.trace_eq_neg_charpoly_coeff (LinearMap.toMatrix b b T)
      rw [← LinearMap.trace_eq_matrix_trace, LinearMap.charpoly_toMatrix, expand, ht] at e
      simp [coeff_X_pow, -map_add, -map_mul] at e
      linarith
    have cQ' : Q.charpoly = X ^ 2 - 5 * X + 6 := by rw [cQ, dQ, tQ, c5, c6]
    have cT : T.charpoly = (X - 4) * ((X - 2) * (X - 3)) := by
      rw [full, dQ, tQ, c5, c6, c4]; ring
    refine ⟨?_, cT, h, hQ, tQ, dQ, cQ', by rw [cQ']; ring⟩
    ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly, cT,
      ← c2, ← c3, ← c4]
    simp [sub_eq_zero]
  · refine ⟨Matrix.mulVecLin (Matrix.diagonal ![4, 2, 3]), Pi.single 0 1, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.trace_mulVecLin_eq]
      simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    · rw [Matrix.det_mulVecLin, Matrix.det_diagonal]
      simp [Fin.prod_univ_three]; norm_num
    · simp
    · ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The shear `T(x, y) = (x + y, y)` of the real plane. -/
def shear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

/-- The hypotheses of the drill `same-parts`: `U` is a line through `0`, `T u = u` for all `u ∈ U`, and
`T` maps each parallel `v + U` into itself. That `T` keeps `U` follows from the second. -/
structure SameParts (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (U : Submodule ℝ (ℝ × ℝ)) : Prop where
  line : finrank ℝ U = 1
  kept : Kept T U
  inside : ∀ u ∈ U, T u = u
  parallels : ∀ v, Set.MapsTo T {p | p - v ∈ U} {p | p - v ∈ U}

/-- **The identity on both parts.** If `T` is the identity on a line `U` of the real plane and maps
each parallel of `U` into itself, then `det T = 1`, `T` is invertible, and `1` is the only possible
number `λ` with `T v = λ v` and `v ≠ 0`. In every basis that begins with a vector of `U` the matrix has
the rows `(1, c)` and `(0, 1)`, there is such a basis, and the polynomial is `(t - 1)²`. If `T` is not
the identity, all eigenvectors lie in `U`, and there is no basis of vectors with `T v = v`. The shear
with the horizontal line meets the hypotheses and is not the identity. -/
theorem same_parts :
    (∀ (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (U : Submodule ℝ (ℝ × ℝ)), SameParts T U →
      (LinearMap.det T = 1 ∧ Function.Bijective T ∧ ∀ (l : ℝ) v, v ≠ 0 → T v = l • v → l = 1) ∧
      (∀ b : Basis (Fin 2) ℝ (ℝ × ℝ), b 0 ∈ U →
        ∃ c : ℝ, LinearMap.toMatrix b b T = !![1, c; 0, 1]) ∧
      (∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), b 0 ∈ U) ∧
      T.charpoly = (X - 1) ^ 2 ∧
      (T ≠ LinearMap.id → (∀ l v, IsEigenvector T l v → v ∈ U) ∧
        ¬ ∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), ∀ i, T (b i) = b i)) ∧
    SameParts shear (Submodule.span ℝ {(1, 0)}) ∧ shear ≠ LinearMap.id ∧
    ¬ ∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), ∀ i, shear (b i) = b i := by
  have basis_id : ∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, (∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), ∀ i, T (b i) = b i) →
      T = LinearMap.id := fun T ⟨b, hb⟩ => b.ext hb
  have ne : shear ≠ LinearMap.id := by
    intro h
    have := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
    simp [shear] at this
  refine ⟨fun T U H => ?_, ⟨?_, ?_, ?_, ?_⟩, ne, fun h => ne (basis_id _ h)⟩
  · have slide : ∀ v, T v - v ∈ U := fun v =>
      H.parallels v (show v - v ∈ U by rw [sub_self]; exact U.zero_mem)
    have only : ∀ (l : ℝ) v, v ≠ 0 → T v = l • v → l = 1 := by
      intro l v hv h
      by_contra hl
      have m : (l - 1) • v ∈ U := by
        have := slide v
        rwa [h, show l • v - v = (l - 1) • v by module] at this
      have m' : v ∈ U := (U.smul_mem_iff (sub_ne_zero.2 hl)).1 m
      have e : (l - 1) • v = 0 := by
        have := H.inside v m'
        rw [h] at this
        rw [sub_smul, one_smul, this, sub_self]
      exact (smul_eq_zero.1 e).elim (sub_ne_zero.2 hl) hv
    have mat : ∀ b : Basis (Fin 2) ℝ (ℝ × ℝ), b 0 ∈ U →
        ∃ c : ℝ, LinearMap.toMatrix b b T = !![1, c; 0, 1] := by
      intro b hb
      have hU : Submodule.span ℝ {b 0} = U := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_le]; rintro _ rfl; exact hb
        · rw [finrank_span_singleton (b.ne_zero 0), H.line]
      have s := slide (b 1)
      rw [← hU, Submodule.mem_span_singleton] at s
      obtain ⟨c, hc⟩ := s
      have h1 : T (b 1) = c • b 0 + b 1 := by rw [hc]; abel
      refine ⟨c, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, H.inside _ hb, h1]
    have ex : ∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), b 0 ∈ U := by
      have two : finrank ℝ (ℝ × ℝ) = 2 := by simp
      obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
        rintro rfl
        have := H.line
        simp at this)
      obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
        by_contra hn
        push Not at hn
        have := H.line
        rw [Submodule.eq_top_iff'.2 hn, finrank_top, two] at this
        omega
      have li : LinearIndependent ℝ ![u, w] := by
        rw [LinearIndependent.pair_iff' u0]
        intro a ha
        exact hw (ha ▸ U.smul_mem a hu)
      refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), ?_⟩
      simpa using hu
    obtain ⟨b, hb⟩ := ex
    obtain ⟨c, hc⟩ := mat b hb
    have det1 : LinearMap.det T = 1 := by
      rw [← LinearMap.det_toMatrix b, hc, Matrix.det_fin_two]; simp
    refine ⟨⟨det1, ?_, only⟩, mat, ⟨b, hb⟩, ?_, fun hT => ⟨?_, fun h => hT (basis_id T h)⟩⟩
    · have u : IsUnit (LinearMap.det T) := by rw [det1]; exact isUnit_one
      exact (LinearEquiv.ofIsUnitDet (f := T) (v := b) (v' := b)
        (by rw [LinearMap.det_toMatrix]; exact u)).bijective
    · have c2 : (C (1 + 1 : ℝ) : ℝ[X]) = 2 := by rw [C_add, C_1]; norm_num
      rw [← LinearMap.charpoly_toMatrix T b, hc, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
        Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, c2]
      simp
      ring
    · rintro l v ⟨v0, hv⟩
      by_contra hvU
      have l1 := only l v v0 hv
      rw [l1, one_smul] at hv
      refine hT (b.ext fun i => ?_)
      -- `v` and `b 0` are fixed and independent
      have li : LinearIndependent ℝ ![b 0, v] := by
        rw [LinearIndependent.pair_iff' (b.ne_zero 0)]
        intro a ha
        exact hvU (ha ▸ U.smul_mem a hb)
      let d := basisOfLinearIndependentOfCardEqFinrank li (by simp)
      have : T = LinearMap.id := basis_id T ⟨d, fun j => by
        fin_cases j
        · simpa [d] using H.inside _ hb
        · simpa [d] using hv⟩
      rw [this]
  · exact finrank_span_singleton (by simp)
  · intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact Submodule.mem_span_singleton.2 ⟨a, by simp [shear]⟩
  · intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    simp [shear]
  · rintro ⟨x, y⟩ ⟨p, q⟩ h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, Prod.mk.injEq] at ha
    refine Submodule.mem_span_singleton.2 ⟨a + q, ?_⟩
    ext
    · simp [shear]; linarith [ha.1]
    · simpa [shear] using ha.2

/-- The map `(x + y, 2y)` of the real plane. -/
def stretch : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod ((2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)

/-- The map `(-y, x)` of the real plane, a turn by a right angle. -/
def turn : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

/-- The lines through `0` that `T` sends into themselves. -/
def keptLines (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) : Set (Submodule ℝ (ℝ × ℝ)) :=
  {L | finrank ℝ L = 1 ∧ Kept T L}

/-- The kept lines are the lines of the eigenvectors. -/
theorem mem_keptLines (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (L : Submodule ℝ (ℝ × ℝ)) :
    L ∈ keptLines T ↔ ∃ l w, IsEigenvector T l w ∧ L = Submodule.span ℝ {w} := by
  constructor
  · rintro ⟨h1, hk⟩
    obtain ⟨w, w0, hw⟩ := finrank_eq_one_iff'.1 h1
    have e : L = Submodule.span ℝ {(w : ℝ × ℝ)} := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨c, hc⟩ := hw ⟨x, hx⟩
        exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
      · rw [Submodule.span_le]; rintro _ rfl; exact w.2
    have m : T w ∈ Submodule.span ℝ {(w : ℝ × ℝ)} := e.le (hk w w.2)
    rw [Submodule.mem_span_singleton] at m
    obtain ⟨l, hl⟩ := m
    exact ⟨l, w, ⟨fun h => w0 (Subtype.ext h), hl.symm⟩, e⟩
  · rintro ⟨l, w, ⟨w0, hw⟩, rfl⟩
    refine ⟨finrank_span_singleton w0, (kept_span_iff _ _).2 ?_⟩
    rintro _ rfl
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **How many lines are kept?** `(x + y, y)` keeps exactly one line through `0`, the line `y = 0`;
`(x + y, 2y)` keeps exactly two, those of `(1, 0)` and `(1, 1)`, and has exactly the eigenvalues `1`
and `2`; `(-y, x)` keeps none. -/
theorem how_many_lines :
    ((∀ x y, shear (x, y) = (x + y, y)) ∧ (∀ x y, stretch (x, y) = (x + y, 2 * y)) ∧
      ∀ x y, turn (x, y) = (-y, x)) ∧
    ((keptLines shear).ncard = 1 ∧ (keptLines stretch).ncard = 2 ∧ (keptLines turn).ncard = 0) ∧
    keptLines shear = {Submodule.span ℝ {(1, 0)}} ∧
    keptLines stretch = {Submodule.span ℝ {(1, 0)}, Submodule.span ℝ {(1, 1)}} ∧
    keptLines turn = ∅ ∧
    ∀ l v, IsEigenvector stretch l v ↔
      (l = 1 ∧ ∃ a : ℝ, a ≠ 0 ∧ v = a • (1, 0)) ∨ (l = 2 ∧ ∃ a : ℝ, a ≠ 0 ∧ v = a • (1, 1)) := by
  have hs : ∀ x y, shear (x, y) = (x + y, y) := fun _ _ => rfl
  have ht : ∀ x y, stretch (x, y) = (x + y, 2 * y) := fun _ _ => rfl
  have hr : ∀ x y, turn (x, y) = (-y, x) := fun _ _ => rfl
  have ev : ∀ l v, IsEigenvector stretch l v ↔
      (l = 1 ∧ ∃ a : ℝ, a ≠ 0 ∧ v = a • (1, 0)) ∨
        (l = 2 ∧ ∃ a : ℝ, a ≠ 0 ∧ v = a • (1, 1)) := by
    rintro l ⟨x, y⟩
    constructor
    · rintro ⟨h0, h⟩
      simp only [ht, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := fun hx => h0 (by rw [hx]; rfl)
        have e : (l - 1) * x = 0 := by linear_combination -h.1
        exact .inl ⟨sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hx), x, hx, by simp⟩
      · have e : (l - 2) * y = 0 := by linear_combination -h.2
        have l2 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)
        subst l2
        have xy : x = y := by linear_combination -h.1
        exact .inr ⟨rfl, y, hy, by simp [xy]⟩
    · rintro (⟨rfl, a, ha, h⟩ | ⟨rfl, a, ha, h⟩)
      · rw [h]
        exact ⟨by simpa using ha, by simp [ht]⟩
      · rw [h]
        refine ⟨by simpa using ha, ?_⟩
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, ht, Prod.mk.injEq, and_true]
        ring
  have spa : ∀ (a : ℝ) (w : ℝ × ℝ), a ≠ 0 →
      Submodule.span ℝ {a • w} = Submodule.span ℝ {w} := fun a w ha =>
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ha) w
  have ks : keptLines shear = {Submodule.span ℝ {(1, 0)}} := by
    ext L
    rw [mem_keptLines, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, ⟨x, y⟩, ⟨h0, h⟩, rfl⟩
      simp only [hs, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
      have hy : y = 0 := by
        by_contra hy
        have e : (l - 1) * y = 0 := by linear_combination -h.2
        have l1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)
        subst l1
        exact hy (by linear_combination h.1)
      subst hy
      have hx : x ≠ 0 := fun hx => h0 (by rw [hx]; rfl)
      rw [← spa x (1, 0) hx]
      simp
    · rintro rfl
      exact ⟨1, (1, 0), ⟨by simp, by simp [hs]⟩, rfl⟩
  have kt : keptLines stretch = {Submodule.span ℝ {(1, 0)}, Submodule.span ℝ {(1, 1)}} := by
    ext L
    rw [mem_keptLines, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, w, h, rfl⟩
      rcases (ev l w).1 h with ⟨-, a, ha, rfl⟩ | ⟨-, a, ha, rfl⟩
      · exact .inl (spa a _ ha)
      · exact .inr (spa a _ ha)
    · rintro (rfl | rfl)
      · exact ⟨1, _, (ev _ _).2 (.inl ⟨rfl, 1, one_ne_zero, by simp⟩), rfl⟩
      · exact ⟨2, _, (ev _ _).2 (.inr ⟨rfl, 1, one_ne_zero, by simp⟩), rfl⟩
  have kr : keptLines turn = ∅ := by
    ext L
    rw [mem_keptLines, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, ⟨x, y⟩, ⟨h0, h⟩, -⟩
    simp only [hr, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    have hy : (l ^ 2 + 1) * y = 0 := by linear_combination -l * h.2 - h.1
    have hy : y = 0 := (mul_eq_zero.1 hy).resolve_left (by positivity)
    have hx : x = 0 := by rw [h.2, hy, mul_zero]
    exact h0 (by rw [hx, hy]; rfl)
  have ne : Submodule.span ℝ {((1, 0) : ℝ × ℝ)} ≠ Submodule.span ℝ {(1, 1)} := by
    intro e
    have m : ((1, 0) : ℝ × ℝ) ∈ Submodule.span ℝ {((1, 1) : ℝ × ℝ)} :=
      e ▸ Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 m
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ha
    exact one_ne_zero (ha.1.symm.trans ha.2)
  refine ⟨⟨hs, ht, hr⟩, ⟨?_, ?_, ?_⟩, ks, kt, kr, ev⟩
  · rw [ks, Set.ncard_singleton]
  · rw [kt, Set.ncard_pair ne]
  · rw [kr, Set.ncard_empty]

section Functions

open Arche.Developments.TenTimes.Claim6 (Smooth mem_smooth)
open scoped ContDiff

/-- The derivative as an operator on the space `Smooth` of the functions that can be differentiated as
often as one likes. -/
noncomputable abbrev D : Module.End ℝ Smooth := Arche.Developments.TenTimes.Claim6.D

/-- The polynomial functions of degree at most `5`. -/
def polyFive : Submodule ℝ Smooth where
  carrier := {f | ∃ p : ℝ[X], p.natDegree ≤ 5 ∧ ∀ x, f.1 x = p.eval x}
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    refine ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun x => ?_⟩
    rw [eval_add, ← hf, ← hg]; rfl
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨p, hp, hf⟩
    refine ⟨c • p, (natDegree_smul_le c p).trans hp, fun x => ?_⟩
    rw [eval_smul, ← hf]; rfl

/-- The functions with `f(0) = 0`. -/
def zeroAtZero : Submodule ℝ Smooth where
  carrier := {f | f.1 0 = 0}
  add_mem' := by
    rintro f g (hf : f.1 0 = 0) (hg : g.1 0 = 0)
    change f.1 0 + g.1 0 = 0
    rw [hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    rintro c f (hf : f.1 0 = 0)
    change c * f.1 0 = 0
    rw [hf, mul_zero]

/-- The function `sin x`. -/
noncomputable def sinS : Smooth := ⟨Real.sin, mem_smooth.2 Real.contDiff_sin⟩

/-- The function `cos x`. -/
noncomputable def cosS : Smooth := ⟨Real.cos, mem_smooth.2 Real.contDiff_cos⟩

/-- The function `e^x`. -/
noncomputable def expS : Smooth := ⟨Real.exp, mem_smooth.2 Real.contDiff_exp⟩

/-- The function `x e^x`. -/
noncomputable def xexpS : Smooth :=
  ⟨fun x => x * Real.exp x, mem_smooth.2 (contDiff_id.mul Real.contDiff_exp)⟩

/-- The function `x`. -/
noncomputable def idS : Smooth := ⟨fun x => x, mem_smooth.2 contDiff_id⟩

/-- **Which spaces of functions does the derivative keep?** In the space of all real functions that can
be differentiated as often as one likes: the polynomials of degree at most `5` are kept, the multiples
of `sin x` are not, the span of `sin x` and `cos x` is kept, the functions with `f(0) = 0` are not, and
the span of `e^x` and `x e^x` is kept. With the derivatives that the explanation names. -/
theorem kept_by_the_derivative :
    (∀ f : Smooth, (D f).1 = deriv f.1) ∧
    Kept D polyFive ∧ ¬ Kept D (Submodule.span ℝ {sinS}) ∧
    Kept D (Submodule.span ℝ {sinS, cosS}) ∧ ¬ Kept D zeroAtZero ∧
    Kept D (Submodule.span ℝ {expS, xexpS}) ∧
    (D sinS = cosS ∧ D cosS = -sinS ∧ D expS = expS ∧ D xexpS = expS + xexpS) ∧
    idS ∈ zeroAtZero ∧ (D idS).1 0 = 1 := by
  have hD : ∀ f : Smooth, (D f).1 = deriv f.1 := fun _ => rfl
  have ds : D sinS = cosS := Subtype.ext (by rw [hD]; exact Real.deriv_sin)
  have dc : D cosS = -sinS := Subtype.ext (by rw [hD]; exact Real.deriv_cos')
  have de : D expS = expS := Subtype.ext (by rw [hD]; exact Real.deriv_exp)
  have dx : D xexpS = expS + xexpS := Subtype.ext (by
    rw [hD]
    funext x
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
    have e : deriv (fun x => x * Real.exp x) x = 1 * Real.exp x + x * Real.exp x := h.deriv
    change deriv (fun x => x * Real.exp x) x = Real.exp x + x * Real.exp x
    rw [e, one_mul])
  have di : (D idS).1 0 = 1 := by
    rw [hD]
    exact deriv_id 0
  have i0 : idS ∈ zeroAtZero := rfl
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ⟨ds, dc, de, dx⟩, i0, di⟩
  · rintro f ⟨p, hp, hf⟩
    refine ⟨derivative p, (natDegree_derivative_le p).trans (by omega), fun x => ?_⟩
    rw [hD, show f.1 = fun x => p.eval x from funext hf]
    exact (p.hasDerivAt x).deriv
  · intro h
    have m := h _ (Submodule.subset_span rfl)
    rw [ds, Submodule.mem_span_singleton] at m
    obtain ⟨a, ha⟩ := m
    have e : a * Real.sin 0 = Real.cos 0 := congrFun (congrArg Subtype.val ha) 0
    simp at e
  · rw [kept_span_iff]
    rintro _ (rfl | rfl)
    · rw [ds]; exact Submodule.subset_span (by simp)
    · rw [dc]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  · intro h
    have m : (D idS).1 0 = 0 := h _ i0
    rw [di] at m
    exact one_ne_zero m
  · rw [kept_span_iff]
    have me : expS ∈ Submodule.span ℝ {expS, xexpS} := Submodule.subset_span (by simp)
    rintro _ (rfl | rfl)
    · rw [de]; exact me
    · rw [dx]; exact Submodule.add_mem _ me (Submodule.subset_span (by simp))

end Functions

/-- The operator that replaces `f(x)` by `f(x + 1)`, on the real polynomials of degree at most `3`
(degree less than `4`). -/
noncomputable def step : degreeLT ℝ 4 →ₗ[ℝ] degreeLT ℝ 4 := (taylorLinearEquiv (1 : ℝ) 4).toLinearMap

/-- **One step to the right.** On the real polynomials of degree at most `3` let `T` replace `f(x)` by
`f(x + 1)`. In the basis `1, x, x², x³` its matrix is triangular with `1` on the diagonal. The
determinant is `1`; `1` is the only eigenvalue, so their number is `1`; and `T f = f` exactly if `f` is
constant, so the space of these `f` has the dimension `1`. -/
theorem one_step_to_the_right :
    ((∀ f : ℝ[X], f ∈ degreeLT ℝ 4 ↔ f.natDegree ≤ 3) ∧
      (∀ f x, (step f : ℝ[X]).eval x = (f : ℝ[X]).eval (x + 1)) ∧
      ∀ i : Fin 4, (degreeLT.basis ℝ 4 i : ℝ[X]) = X ^ (i : ℕ)) ∧
    (LinearMap.det step = 1 ∧ {l | IsEigenvalue step l}.ncard = 1 ∧
      finrank ℝ (LinearMap.eqLocus step LinearMap.id) = 1) ∧
    LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 4) step =
      !![1, 1, 1, 1; 0, 1, 2, 3; 0, 0, 1, 3; 0, 0, 0, 1] ∧
    {l | IsEigenvalue step l} = {1} ∧
    ∀ f, step f = f ↔ ∃ c : ℝ, (f : ℝ[X]) = C c := by
  have coe : ∀ f, (step f : ℝ[X]) = taylor 1 (f : ℝ[X]) := fun _ => rfl
  have ev : ∀ f x, (step f : ℝ[X]).eval x = (f : ℝ[X]).eval (x + 1) := fun f x => by
    rw [coe, taylor_eval]
  have mat : LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 4) step =
      !![1, 1, 1, 1; 0, 1, 2, 3; 0, 0, 1, 3; 0, 0, 0, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply, degreeLT.basis_repr, coe, degreeLT.basis_val, taylor_apply,
      X_pow_comp, coeff_X_add_C_pow]
    fin_cases i <;> fin_cases j <;> norm_num [Nat.choose]
  have fixed : ∀ f, step f = f ↔ ∃ c : ℝ, (f : ℝ[X]) = C c := by
    intro f
    constructor
    · intro h
      have per : ∀ n : ℕ, (f : ℝ[X]).eval (n : ℝ) = (f : ℝ[X]).eval 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, ← ev, h, ih]
      refine ⟨(f : ℝ[X]).eval 0, eq_of_infinite_eval_eq _ _ ?_⟩
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
      rintro _ ⟨n, rfl⟩
      simpa using per n
    · rintro ⟨c, hc⟩
      exact Subtype.ext (by rw [coe, hc, taylor_C])
  have eig : {l | IsEigenvalue step l} = {1} := by
    ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← LinearMap.charpoly_toMatrix step (degreeLT.basis ℝ 4), mat, IsRoot.def, Matrix.eval_charpoly]
    have e : (Matrix.scalar (Fin 4) l -
        !![1, 1, 1, 1; 0, 1, 2, 3; 0, 0, 1, 3; 0, 0, 0, 1]).det = (l - 1) ^ 4 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [e, pow_eq_zero_iff (by norm_num), sub_eq_zero, Set.mem_singleton_iff]
  refine ⟨⟨fun f => ?_, ev, fun _ => degreeLT.basis_val _⟩, ⟨?_, ?_, ?_⟩, mat, eig, fixed⟩
  · rw [mem_degreeLT, natDegree_le_iff_degree_le]
    constructor
    · intro h; exact Order.le_of_lt_succ h
    · intro h; exact h.trans_lt (by norm_num)
  · exact det_taylorLinearEquiv_toLinearMap
  · rw [eig, Set.ncard_singleton]
  · have one : (C 1 : ℝ[X]) ∈ degreeLT ℝ 4 := by
      rw [mem_degreeLT]; exact degree_C_le.trans_lt (by norm_num)
    have e : LinearMap.eqLocus step LinearMap.id = Submodule.span ℝ {⟨C 1, one⟩} := by
      ext f
      rw [LinearMap.mem_eqLocus, LinearMap.id_apply, fixed, Submodule.mem_span_singleton]
      refine exists_congr fun c => ⟨fun h => Subtype.ext ?_, fun h => ?_⟩
      · rw [h]; simp [smul_eq_C_mul]
      · rw [← h]; simp [smul_eq_C_mul]
    rw [e]
    exact finrank_span_singleton fun h => by simpa using congrArg Subtype.val h

end Arche.Drills.Items.DeckOfCards
