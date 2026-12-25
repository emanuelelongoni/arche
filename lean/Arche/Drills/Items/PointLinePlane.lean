import Arche.Drills.Items.TenTimes
import Arche.Lessons.CharPoly.Triangular

set_option autoImplicit false

namespace Arche.Drills.Items.PointLinePlane

/-!
Certificates for the drills of `library/drills/dev.lin.invariant.flag.point-line-plane.yaml`.

A matrix acts on columns, and the column number `j` of the matrix of `T` holds the coordinates of the
image of the basis vector number `j`. In Lean the numbering begins with `0`: the vectors
`v_1, v_2, v_3` of the drills are `v 0, v 1, v 2`. `Matrix.IsUpperTriangular` says that all entries
below the diagonal are `0`. Eigenvectors and eigenvalues are those of `TenTimes`.
-/

open Polynomial TenTimes

/-- **One step down.** Over every field, let the matrix `M` of `T` in the basis `v` be upper triangular
with the diagonal `d`.

* `T v₂ = c v₁ + d₂ v₂`, so `T v₂ - d₂ v₂` is a multiple of `v₁`;
* `(T - d₁)(T - d₂)(T - d₃) = 0`: the factors send the space into the span of `v₁, v₂`, this into the
  span of `v₁`, and this to `0`;
* the spans of `v₁` and of `v₁, v₂` are kept;
* `v₂` is an eigenvector, or `T v₂` a multiple of `v₂`, only if `c = 0`, and the span of `v₂, v₃` is
  kept only if neither `T v₂` nor `T v₃` contains `v₁`.

The last part: over every field, in every space with such a basis and for every diagonal, the two
other options fail for some `T`. -/
theorem one_step_down {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : Module.Basis (Fin 3) K V) :
    (∀ T : Module.End K V, (LinearMap.toMatrix v v T).IsUpperTriangular →
      let M := LinearMap.toMatrix v v T
      let d := fun i => M i i
      let F := fun i => T - algebraMap K (Module.End K V) (d i)
      (T (v 1) = M 0 1 • v 0 + d 1 • v 1 ∧ T (v 1) - d 1 • v 1 = M 0 1 • v 0) ∧
      F 0 * F 1 * F 2 = 0 ∧
      ((∀ x, F 2 x ∈ Submodule.span K {v 0, v 1}) ∧
        (∀ x ∈ Submodule.span K {v 0, v 1}, F 1 x ∈ Submodule.span K {v 0}) ∧
        ∀ x ∈ Submodule.span K {v 0}, F 0 x = 0) ∧
      ((∀ x ∈ Submodule.span K {v 0}, T x ∈ Submodule.span K {v 0}) ∧
        ∀ x ∈ Submodule.span K {v 0, v 1}, T x ∈ Submodule.span K {v 0, v 1}) ∧
      ((∃ l, IsEigenvector T l (v 1)) ↔ M 0 1 = 0) ∧
      ((∃ l : K, T (v 1) = l • v 1) ↔ M 0 1 = 0) ∧
      ((∀ x ∈ Submodule.span K {v 1, v 2}, T x ∈ Submodule.span K {v 1, v 2}) ↔
        M 0 1 = 0 ∧ M 0 2 = 0)) ∧
    ∀ d : Fin 3 → K, ∃ T : Module.End K V,
      (LinearMap.toMatrix v v T).IsUpperTriangular ∧ (∀ i, LinearMap.toMatrix v v T i i = d i) ∧
      (¬ ∃ l : K, T (v 1) = l • v 1) ∧
      ¬ ∀ x ∈ Submodule.span K {v 1, v 2}, T x ∈ Submodule.span K {v 1, v 2} := by
  have main : ∀ T : Module.End K V, (LinearMap.toMatrix v v T).IsUpperTriangular →
      let M := LinearMap.toMatrix v v T
      let d := fun i => M i i
      let F := fun i => T - algebraMap K (Module.End K V) (d i)
      (T (v 1) = M 0 1 • v 0 + d 1 • v 1 ∧ T (v 1) - d 1 • v 1 = M 0 1 • v 0) ∧
      F 0 * F 1 * F 2 = 0 ∧
      ((∀ x, F 2 x ∈ Submodule.span K {v 0, v 1}) ∧
        (∀ x ∈ Submodule.span K {v 0, v 1}, F 1 x ∈ Submodule.span K {v 0}) ∧
        ∀ x ∈ Submodule.span K {v 0}, F 0 x = 0) ∧
      ((∀ x ∈ Submodule.span K {v 0}, T x ∈ Submodule.span K {v 0}) ∧
        ∀ x ∈ Submodule.span K {v 0, v 1}, T x ∈ Submodule.span K {v 0, v 1}) ∧
      ((∃ l, IsEigenvector T l (v 1)) ↔ M 0 1 = 0) ∧
      ((∃ l : K, T (v 1) = l • v 1) ↔ M 0 1 = 0) ∧
      ((∀ x ∈ Submodule.span K {v 1, v 2}, T x ∈ Submodule.span K {v 1, v 2}) ↔
        M 0 1 = 0 ∧ M 0 2 = 0) := by
    intro T hT M d F
    have col : ∀ j, T (v j) = M 0 j • v 0 + M 1 j • v 1 + M 2 j • v 2 := by
      intro j
      rw [← v.sum_repr (T (v j)), Fin.sum_univ_three]
      simp [M, LinearMap.toMatrix_apply]
    have z10 : M 1 0 = 0 := hT (by decide : (0 : Fin 3) < 1)
    have z20 : M 2 0 = 0 := hT (by decide : (0 : Fin 3) < 2)
    have z21 : M 2 1 = 0 := hT (by decide : (1 : Fin 3) < 2)
    have t0 : T (v 0) = d 0 • v 0 := by rw [col, z10, z20]; simp [d]
    have t1 : T (v 1) = M 0 1 • v 0 + d 1 • v 1 := by rw [col, z21]; simp [d]
    have t2 : T (v 2) = M 0 2 • v 0 + M 1 2 • v 1 + d 2 • v 2 := col 2
    have hF : ∀ i x, F i x = T x - d i • x := fun i x => by
      simp [F, Module.algebraMap_end_apply]
    have s0 : v 0 ∈ Submodule.span K {v 0, v 1} := Submodule.subset_span (by simp)
    have s1 : v 1 ∈ Submodule.span K {v 0, v 1} := Submodule.subset_span (by simp)
    have s00 : v 0 ∈ Submodule.span K {v 0} := Submodule.subset_span (by simp)
    have down2 : ∀ x, F 2 x ∈ Submodule.span K {v 0, v 1} := by
      intro x
      rw [← v.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [hF]
      fin_cases i
      · change T (v 0) - d 2 • v 0 ∈ _
        rw [t0]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ s0) (Submodule.smul_mem _ _ s0)
      · change T (v 1) - d 2 • v 1 ∈ _
        rw [t1]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ s0)
          (Submodule.smul_mem _ _ s1)) (Submodule.smul_mem _ _ s1)
      · change T (v 2) - d 2 • v 2 ∈ _
        rw [t2, add_sub_cancel_right]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ s0) (Submodule.smul_mem _ _ s1)
    have down1 : ∀ x ∈ Submodule.span K {v 0, v 1}, F 1 x ∈ Submodule.span K {v 0} := by
      intro x hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      refine Submodule.mem_span_singleton.2 ⟨a * (d 0 - d 1) + b * M 0 1, ?_⟩
      rw [hF, map_add, map_smul, map_smul, t0, t1]
      module
    have down0 : ∀ x ∈ Submodule.span K {v 0}, F 0 x = 0 := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [hF, map_smul, t0]
      module
    have indep : ∀ {a b c : K}, a • v 0 + b • v 1 + c • v 2 = 0 → a = 0 := by
      intro a b c h
      have := congrArg (fun x => v.repr x 0) h
      simpa [Finsupp.single_apply] using this
    have mult : (∃ l : K, T (v 1) = l • v 1) ↔ M 0 1 = 0 := by
      constructor
      · rintro ⟨l, h⟩
        rw [t1] at h
        refine indep (b := d 1 - l) (c := 0) ?_
        linear_combination (norm := module) h
      · intro h
        exact ⟨d 1, by rw [t1, h]; simp⟩
    refine ⟨⟨t1, by rw [t1, add_sub_cancel_right]⟩, ?_, ⟨down2, down1, down0⟩, ⟨?_, ?_⟩, ?_, mult, ?_⟩
    · refine LinearMap.ext fun x => ?_
      exact down0 _ (down1 _ (down2 x))
    · intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, t0]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ s00)
    · intro x hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      rw [map_add, map_smul, map_smul, t0, t1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ s0))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ s0)
          (Submodule.smul_mem _ _ s1)))
    · rw [← mult]
      exact exists_congr fun l => and_iff_right (v.ne_zero 1)
    · constructor
      · intro h
        obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 (h (v 1) (Submodule.subset_span (by simp)))
        obtain ⟨a', b', e'⟩ := Submodule.mem_span_pair.1 (h (v 2) (Submodule.subset_span (by simp)))
        rw [t1] at e
        rw [t2] at e'
        refine ⟨indep (b := d 1 - a) (c := -b) ?_, indep (b := M 1 2 - a') (c := d 2 - b') ?_⟩
        · linear_combination (norm := module) -e
        · linear_combination (norm := module) -e'
      · rintro ⟨h, h'⟩ x hx
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
        refine Submodule.mem_span_pair.2 ⟨a * d 1 + b * M 1 2, b * d 2, ?_⟩
        rw [map_add, map_smul, map_smul, t1, t2, h, h']
        module
  refine ⟨main, fun d => ?_⟩
  let N : Matrix (Fin 3) (Fin 3) K := !![d 0, 1, 0; 0, d 1, 0; 0, 0, d 2]
  have e : LinearMap.toMatrix v v (Matrix.toLin v v N) = N := LinearMap.toMatrix_toLin v v N
  have up : (LinearMap.toMatrix v v (Matrix.toLin v v N)).IsUpperTriangular := by
    rw [e]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hN : LinearMap.toMatrix v v (Matrix.toLin v v N) 0 1 ≠ 0 := by
    rw [e]; exact one_ne_zero
  obtain ⟨-, -, -, -, -, h1, h2⟩ := main _ up
  refine ⟨Matrix.toLin v v N, up, fun i => ?_, fun h => hN (h1.1 h), fun h => hN (h2.1 h).1⟩
  rw [e]
  fin_cases i <;> rfl

/-- The number `m` works for all real upper triangular `4` by `4` matrices with zeros on the
diagonal. -/
def KillsAll (m : ℕ) : Prop :=
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsUpperTriangular → (∀ i, A i i = 0) → A ^ m = 0

/-- **Zeros on the diagonal.** The smallest `m` that works for all these matrices is `4`. Each of them
sends every basis vector into the span of the earlier ones, and has exactly one eigenvalue, the number
`0`, also if complex eigenvalues are admitted. For the matrix with `A v₄ = v₃`, `A v₃ = v₂`,
`A v₂ = v₁`, `A v₁ = 0` one has `A³ v₄ = v₁ ≠ 0`. -/
theorem zeros_on_the_diagonal :
    IsLeast {m | KillsAll m} 4 ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsUpperTriangular → (∀ i, A i i = 0) →
      (∀ j, A.mulVec (Pi.single j 1) ∈
        Submodule.span ℝ ((fun i => Pi.single i (1 : ℝ)) '' {i : Fin 4 | i < j})) ∧
      {l | IsEigenvalue (Matrix.mulVecLin A) l} = {0} ∧
      {l | IsEigenvalue (Matrix.mulVecLin A) l}.ncard = 1 ∧
      {l | IsEigenvalue (Matrix.mulVecLin (A.map (algebraMap ℝ ℂ))) l} = {0}) ∧
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsUpperTriangular ∧ (∀ i, A i i = 0) ∧
      let v : Fin 4 → Fin 4 → ℝ := fun i => Pi.single i 1
      A.mulVec (v 3) = v 2 ∧ A.mulVec (v 2) = v 1 ∧ A.mulVec (v 1) = v 0 ∧ A.mulVec (v 0) = 0 ∧
        (A ^ 3).mulVec (v 3) = v 0 ∧ A ^ 3 ≠ 0 := by
  have cp : ∀ {K : Type} [Field K] (A : Matrix (Fin 4) (Fin 4) K), A.IsUpperTriangular →
      (∀ i, A i i = 0) → A.charpoly = X ^ 4 := by
    intro K _ A h h0
    rw [Matrix.charpoly_of_isUpperTriangular A h]
    simp [h0]
  have ev : ∀ {K : Type} [Field K] (A : Matrix (Fin 4) (Fin 4) K), A.IsUpperTriangular →
      (∀ i, A i i = 0) → {l | IsEigenvalue (Matrix.mulVecLin A) l} = {0} := by
    intro K _ A h h0
    ext l
    have e : (l • (1 : Matrix (Fin 4) (Fin 4) K) - A).det = l ^ 4 := by
      have := Matrix.eval_charpoly A l
      rw [cp A h h0, eval_pow, eval_X] at this
      rw [this, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
    rw [Set.mem_ofPred_eq, isEigenvalue_matrix_iff, e]
    simp
  have ex : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsUpperTriangular ∧ (∀ i, A i i = 0) ∧
      let v : Fin 4 → Fin 4 → ℝ := fun i => Pi.single i 1
      A.mulVec (v 3) = v 2 ∧ A.mulVec (v 2) = v 1 ∧ A.mulVec (v 1) = v 0 ∧ A.mulVec (v 0) = 0 ∧
        (A ^ 3).mulVec (v 3) = v 0 ∧ A ^ 3 ≠ 0 := by
    refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    · intro i; fin_cases i <;> rfl
    · intro v
      have a3 : Matrix.mulVec !![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] (v 3) = v 2 := by
        ext i; fin_cases i <;> simp [v]
      have a2 : Matrix.mulVec !![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] (v 2) = v 1 := by
        ext i; fin_cases i <;> simp [v]
      have a1 : Matrix.mulVec !![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] (v 1) = v 0 := by
        ext i; fin_cases i <;> simp [v]
      have a0 : Matrix.mulVec !![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] (v 0) = 0 := by
        ext i; fin_cases i <;> simp [v]
      have c : Matrix.mulVec (!![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] ^ 3) (v 3)
          = v 0 := by
        rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, a3, a2, a1]
      refine ⟨a3, a2, a1, a0, c, fun h => ?_⟩
      rw [h, Matrix.zero_mulVec] at c
      simpa [v] using congrFun c 0
  refine ⟨⟨?_, ?_⟩, ?_, ex⟩
  · intro A h h0
    have := Matrix.aeval_self_charpoly A
    rwa [cp A h h0, map_pow, aeval_X] at this
  · intro m hm
    by_contra hlt
    obtain ⟨A, h, h0, -, -, -, -, -, h3⟩ := ex
    refine h3 ?_
    have : 3 = m + (3 - m) := by have := not_le.1 hlt; omega
    rw [this, pow_add, hm A h h0, zero_mul]
  · intro A h h0
    refine ⟨fun j => ?_, ev A h h0, by rw [ev A h h0, Set.ncard_singleton], ev _ ?_ ?_⟩
    · have : A.mulVec (Pi.single j 1) = ∑ i, A i j • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
        ext k
        simp [Pi.single_apply]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij, rfl⟩)
      · rw [h0, zero_smul]; exact Submodule.zero_mem _
      · rw [show A i j = 0 from h hij, zero_smul]; exact Submodule.zero_mem _
    · intro i j hij
      rw [Matrix.map_apply, show A i j = 0 from h hij, map_zero]
    · intro i
      rw [Matrix.map_apply, h0, map_zero]

/-- `A` can be brought to an upper triangular form `P⁻¹ A P` with an invertible matrix `P` over the
same field. -/
def CanBeTriangular {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P ∧ (P⁻¹ * A * P).IsUpperTriangular

/-- Over every field and in every size, `A` can be brought to an upper triangular form exactly if its
characteristic polynomial is a product of factors of degree `1`. -/
theorem canBeTriangular_iff {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    CanBeTriangular A ↔ ∃ d : Fin n → K, A.charpoly = ∏ i, (X - C (d i)) := by
  constructor
  · rintro ⟨P, ⟨P, rfl⟩, h⟩
    refine ⟨fun i => ((P : Matrix (Fin n) (Fin n) K)⁻¹ * A * P) i i, ?_⟩
    rw [← Matrix.charpoly_of_isUpperTriangular _ h]
    exact (Matrix.charpoly_units_conj' P A).symm
  · rintro ⟨d, h⟩
    obtain ⟨P, hP, -⟩ := Arche.Lessons.CharPoly.Triangular.triangular A
      (h ▸ Splits.prod fun i _ => Splits.X_sub_C (d i))
    exact ⟨P, P.isUnit, by rw [← Matrix.coe_units_inv]; exact hP⟩

/-- **Which of the four real matrices can be brought to a triangle?** Exactly the second and the third.
The first part is the criterion of the explanation, for real matrices of every size. Then follow the
four answers, the four characteristic polynomials, the double root `3` of the second, the two different
real roots of `t² - 5t - 2`, and `t³ - 1 = (t - 1)(t² + t + 1)`, whose only real root is `1`, and this
one only once. -/
theorem which_can :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![4, 1; -1, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
    let E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      CanBeTriangular M ↔ ∃ d : Fin n → ℝ, M.charpoly = ∏ i, (X - C (d i))) ∧
    (¬ CanBeTriangular A ∧ CanBeTriangular B ∧ CanBeTriangular D ∧ ¬ CanBeTriangular E) ∧
    (A.charpoly = X ^ 2 + 1 ∧ B.charpoly = (X - C 3) ^ 2 ∧ D.charpoly = X ^ 2 - C 5 * X - C 2 ∧
      E.charpoly = X ^ 3 - 1) ∧
    ((5 : ℝ) ^ 2 - 4 * (-2) = 33 ∧ ∃ r s : ℝ, r ≠ s ∧ D.charpoly = (X - C r) * (X - C s)) ∧
    (∀ t : ℝ, E.charpoly.IsRoot t ↔ t = 1) ∧ E.charpoly.rootMultiplicity 1 = 1 := by
  intro A B D E
  have cA : A.charpoly = X ^ 2 + 1 := by
    have t : A.trace = 0 := by norm_num [A, Matrix.trace_fin_two]
    have d : A.det = 1 := by norm_num [A, Matrix.det_fin_two]
    rw [Matrix.charpoly_fin_two, t, d, C_0, C_1]; ring
  have cB : B.charpoly = (X - C 3) ^ 2 := by
    have t : B.trace = 3 + 3 := by norm_num [B, Matrix.trace_fin_two]
    have d : B.det = 3 * 3 := by norm_num [B, Matrix.det_fin_two]
    rw [Matrix.charpoly_fin_two, t, d, C_add, C_mul]; ring
  have cD : D.charpoly = X ^ 2 - C 5 * X - C 2 := by
    have t : D.trace = 5 := by norm_num [D, Matrix.trace_fin_two]
    have d : D.det = -2 := by norm_num [D, Matrix.det_fin_two]
    rw [Matrix.charpoly_fin_two, t, d, C_neg]; ring
  have cE : E.charpoly = X ^ 3 - 1 := by
    simp [E, Matrix.charpoly, Matrix.det_fin_three]; ring
  have rD : ∃ r s : ℝ, r ≠ s ∧ D.charpoly = (X - C r) * (X - C s) := by
    have h : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have p : 0 < √33 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨(5 + √33) / 2, (5 - √33) / 2, fun e => by linarith, ?_⟩
    have a : (5 : ℝ) = (5 + √33) / 2 + (5 - √33) / 2 := by ring
    have b : (2 : ℝ) = -((5 + √33) / 2 * ((5 - √33) / 2)) := by linear_combination -h / 4
    have a' := congrArg (C : ℝ → ℝ[X]) a
    have b' := congrArg (C : ℝ → ℝ[X]) b
    rw [C_add] at a'
    rw [C_neg, C_mul] at b'
    rw [cD]
    linear_combination -X * a' - b'
  have rE : ∀ t : ℝ, E.charpoly.IsRoot t ↔ t = 1 := by
    intro t
    rw [cE, IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    constructor
    · intro h
      have h' : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h' | h'
      · linarith
      · nlinarith [sq_nonneg (t + 1 / 2)]
    · rintro rfl; norm_num
  have mE : E.charpoly.rootMultiplicity 1 = 1 := by
    have h0 : E.charpoly ≠ 0 := E.charpoly_monic.ne_zero
    refine le_antisymm ?_ ((rootMultiplicity_pos h0).2 ((rE 1).2 rfl))
    by_contra hlt
    have := (one_lt_rootMultiplicity_iff_isRoot h0).1 (not_le.1 hlt)
    rw [cE] at this
    norm_num [IsRoot.def] at this
  refine ⟨fun n M => canBeTriangular_iff M, ⟨?_, ?_, ?_, ?_⟩, ⟨cA, cB, cD, cE⟩,
    ⟨by norm_num, rD⟩, rE, mE⟩
  · rw [canBeTriangular_iff]
    rintro ⟨d, h⟩
    rw [cA] at h
    have := congrArg (eval (d 0)) h
    simp [Fin.prod_univ_two] at this
    nlinarith [sq_nonneg (d 0)]
  · rw [canBeTriangular_iff]
    exact ⟨fun _ => 3, by rw [cB]; simp⟩
  · rw [canBeTriangular_iff]
    obtain ⟨r, s, -, h⟩ := rD
    exact ⟨![r, s], by rw [h]; simp [Fin.prod_univ_two]⟩
  · rw [canBeTriangular_iff]
    rintro ⟨d, h⟩
    have all : ∀ i, d i = 1 := fun i => (rE _).1 (by
      rw [h, IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    rw [cE] at h
    have := congrArg (eval (2 : ℝ)) h
    norm_num [all] at this

/-- **Build a triangle.** `A v₁ = 4 v₁` with `v₁ = (1, 1) ≠ 0`. With `v₂ = (1, 0)` one has
`A v₂ = (5, 1)`, and `A v₂ = a v₁ + b v₂` holds exactly for `a = 1` and `b = 4`. With `v₁, v₂` as the
columns of the invertible matrix `P`, the product `P⁻¹ A P` has the rows `(4, 1)` and `(0, 4)`. -/
theorem build_a_triangle :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![5, -1; 1, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    IsEigenvector (Matrix.mulVecLin A) 4 ![1, 1] ∧ A.mulVec ![1, 0] = ![5, 1] ∧
    (∀ a b : ℝ, A.mulVec ![1, 0] = a • ![1, 1] + b • ![1, 0] ↔ a = 1 ∧ b = 4) ∧
    IsUnit P ∧ P⁻¹ * A * P = !![4, 1; 0, 4] := by
  intro A P
  have e : A.mulVec ![1, 0] = ![5, 1] := by
    ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct]
  have hP : IsUnit P.det := by norm_num [P, Matrix.det_fin_two]
  refine ⟨⟨fun h => by simpa using congrFun h 0, ?_⟩, e, fun a b => ?_,
    (Matrix.isUnit_iff_isUnit_det P).2 hP, ?_⟩
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct]
  · rw [e]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1.symm, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> norm_num
  · have h : A * P = P * !![4, 1; 0, 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P, Matrix.mul_apply]
    rw [mul_assoc, h, Matrix.nonsing_inv_mul_cancel_left _ _ hP]

/-- **Without the roots.** In every commutative ring without zero divisors, so in the real and in the
complex numbers: two different solutions `l, m` of `t² - 3t + 1 = 0` have the sum `3`, the squares have
the sum `7` and the cubes the sum `18`; moreover `t² - 3t + 1 = (t - l)(t - m)`, and each solution
satisfies `t² = 3t - 1` and `t³ = 3t² - t`. In the real numbers there are exactly two solutions. -/
theorem without_the_roots :
    (∀ {R : Type*} [CommRing R] [IsDomain R] (l m : R), l ≠ m →
      l ^ 2 - 3 * l + 1 = 0 → m ^ 2 - 3 * m + 1 = 0 →
      (l + m = 3 ∧ l ^ 2 + m ^ 2 = 7 ∧ l ^ 3 + m ^ 3 = 18) ∧
      (∀ t : R, t ^ 2 - 3 * t + 1 = (t - l) * (t - m)) ∧
      ∀ t : R, t ^ 2 - 3 * t + 1 = 0 → t ^ 2 = 3 * t - 1 ∧ t ^ 3 = 3 * t ^ 2 - t) ∧
    ∃ l m : ℝ, l ≠ m ∧ {t : ℝ | t ^ 2 - 3 * t + 1 = 0} = {l, m} := by
  constructor
  · intro R _ _ l m hne hl hm
    have s : l + m = 3 := by
      have : (l - m) * (l + m - 3) = 0 := by linear_combination hl - hm
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
    refine ⟨⟨s, by linear_combination hl + hm + 3 * s, ?_⟩, fun t => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · linear_combination (l + 3) * hl + (m + 3) * hm + 8 * s
    · linear_combination (t - l) * s + hl
    · linear_combination ht
    · linear_combination t * ht
  · have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have p : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨(3 + √5) / 2, (3 - √5) / 2, fun e => by linarith, ?_⟩
    ext t
    have e : t ^ 2 - 3 * t + 1 = (t - (3 + √5) / 2) * (t - (3 - √5) / 2) := by
      linear_combination h / 4
    rw [Set.mem_ofPred_eq, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp

/-- `A` has a basis of eigenvectors. -/
def HasEigenbasis (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ), ∀ i, ∃ l, IsEigenvector (Matrix.mulVecLin A) l (b i)

/-- **The trace of a power.** Every real `3` by `3` matrix with the characteristic polynomial
`(t - 1)²(t - 3)` has `tr(A²) = 1² + 1² + 3² = 11`, `det A = 1 · 1 · 3` and `det(A³) = 27`. There is
such a matrix with a basis of eigenvectors, and there is one without. -/
theorem trace_of_a_power :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - 1) ^ 2 * (X - 3) →
      (A ^ 2).trace = 11 ∧ A.det = 3 ∧ (A ^ 3).det = 27) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - 1) ^ 2 * (X - 3) ∧ HasEigenbasis A) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - 1) ^ 2 * (X - 3) ∧ ¬ HasEigenbasis A := by
  have h3 : (C (3 : ℝ) : ℝ[X]) = 3 := rfl
  refine ⟨fun A h => ?_, ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 3], ?_, ?_⟩,
    ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 3], ?_, ?_⟩⟩
  · have ev : ∀ r : ℝ, (Matrix.scalar (Fin 3) r - A).det = (r - 1) ^ 2 * (r - 3) := by
      intro r
      rw [← Matrix.eval_charpoly, h]
      simp
    have e0 := ev 0
    have e1 := ev 1
    have e2 := ev (-1)
    simp [Matrix.det_fin_three] at e0 e1 e2
    have d : A.det = 3 := by rw [Matrix.det_fin_three]; linear_combination -e0
    refine ⟨?_, d, by rw [Matrix.det_pow, d]; norm_num⟩
    have t : A 0 0 + A 1 1 + A 2 2 = 5 := by linear_combination e0 - e1 / 2 - e2 / 2
    have q : A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 - A 0 1 * A 1 0 - A 0 2 * A 2 0
        - A 1 2 * A 2 1 = 7 := by linear_combination e1 / 2 - e2 / 2
    simp only [pow_two, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (A 0 0 + A 1 1 + A 2 2 + 5) * t - 2 * q
  · simp [Matrix.charpoly, Matrix.det_fin_three, h3]; left; ring
  · refine ⟨Pi.basisFun ℝ (Fin 3), fun i => ⟨(![1, 1, 3] : Fin 3 → ℝ) i, (Pi.basisFun ℝ _).ne_zero i, ?_⟩⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.charpoly, Matrix.det_fin_three, h3]; left; ring
  · rintro ⟨b, hb⟩
    have z : LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 = 0 := by
      refine b.ext fun i => ?_
      obtain ⟨l, -, h⟩ := hb i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      norm_num [-mul_eq_mul_right_iff, -right_eq_mul₀, -left_eq_mul₀] at h0 h1
      change b i 1 = 0
      have h2 : (l - 1) * b i 1 = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h2 | h2
      · linear_combination h0 + b i 0 * h2
      · exact h2
    have := LinearMap.congr_fun z (Pi.single 1 1)
    simp at this

end Arche.Drills.Items.PointLinePlane
