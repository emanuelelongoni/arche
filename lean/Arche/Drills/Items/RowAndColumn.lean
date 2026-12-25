import Arche.Lessons.Linear.NormalEigenvectors
import Arche.Lessons.Spectral.Commuting
import Arche.Lessons.Spectral.Schur

set_option autoImplicit false

namespace Arche.Drills.Items.RowAndColumn

/-!
Certificates for the drills of `library/drills/dev.lin.spectral.normal.row-and-column.yaml`.

`Op n` is the type of all operators on `ℂⁿ` with the usual inner product, and `LinearMap.adjoint T` is
the adjoint `T*`. `S * T` is the operator "first `T`, then `S`". The rows and columns `1, 2, 3` of the
drills are `0, 1, 2` here.
-/

open Matrix Module ComplexConjugate

/-- The operators on `ℂⁿ` with the usual inner product. -/
abbrev Op (n : ℕ) := Module.End ℂ (EuclideanSpace ℂ (Fin n))

/-- `T` commutes with its adjoint: `T*T = TT*`. -/
def Normal {n : ℕ} (T : Op n) : Prop := LinearMap.adjoint T * T = T * LinearMap.adjoint T

/-- The operator `v ↦ Mv` of a complex matrix. -/
noncomputable abbrev op {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Op n := Matrix.toEuclideanLin M

/-- The matrix of an operator in an orthonormal basis. -/
noncomputable def mat {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (T : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Matrix (Fin n) (Fin n) 𝕜 :=
  LinearMap.toMatrix b.toBasis b.toBasis T

theorem mat_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (T : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin n))) (i j : Fin n) :
    mat b T i j = inner 𝕜 (b i) (T (b j)) := by
  rw [mat, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]

theorem op_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) : op (M * N) = op M * op N :=
  Matrix.toLpLin_mul_same _ M N

/-- The operator of a matrix commutes with its adjoint exactly if `M*M = MM*`. -/
theorem normal_op {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Normal (op M) ↔ Mᴴ * M = M * Mᴴ := by
  unfold Normal
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change op Mᴴ * op M = op M * op Mᴴ ↔ _
  rw [← op_mul, ← op_mul]
  exact Matrix.toEuclideanLin.injective.eq_iff

/-- On an orthonormal basis of eigenvectors the adjoint has the conjugate eigenvalues. -/
theorem adjoint_on_basis {n : ℕ} {T : Op n}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) {r : Fin n → ℂ}
    (h : ∀ j, T (b j) = r j • b j) (i : Fin n) :
    LinearMap.adjoint T (b i) = conj (r i) • b i := by
  apply b.repr.injective
  ext j
  simp only [OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right, h, inner_smul_left,
    inner_smul_right]
  by_cases e : j = i
  · subst j; rfl
  · simp [b.orthonormal.2 e]

/-- An operator on `ℂⁿ` has an orthonormal basis of eigenvectors exactly if it commutes with its
adjoint. -/
theorem basis_iff_normal {n : ℕ} (T : Op n) :
    (∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ j, ∃ μ : ℂ, T (b j) = μ • b j) ↔
      Normal T := by
  constructor
  · rintro ⟨b, h⟩
    choose r hr using h
    refine b.toBasis.ext fun i => ?_
    simp only [b.coe_toBasis, _root_.mul_apply_eq_comp, hr, adjoint_on_basis b hr, map_smul,
      smul_smul, mul_comm]
  · intro h
    obtain ⟨b, hb⟩ := (Lessons.Spectral.Commuting.normalCommuting (fun _ : Unit => T)
      (fun _ => ⟨h⟩) (fun _ _ => Commute.refl _)).2
    exact ⟨b.reindex (finCongr finrank_euclideanSpace_fin), fun j => by
      simpa using hb _ ()⟩

/-! ### Triangles with right angles -/

/-- Drill `entries-of-the-triangle`. The matrix sends `(1, 1)` to `(3, 3)` and `(-1, 1)` to
`(-5, -1) = -3(1, 1) + 2(-1, 1)`. There is an orthonormal basis of `ℝ²` with the two vectors of the
drill, and in it the matrix of the map is `(a, b; 0, c)` exactly if `a = 3`, `b = -3` and `c = 2`. The
last part is the note: a common factor other than `0` of the basis vectors does not change the
coefficients. -/
theorem entries_of_the_triangle :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![4, -1; 2, 1]
    (A *ᵥ ![1, 1] = ![3, 3] ∧ A *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧ A *ᵥ ![-1, 1] = ![-5, -1] ∧
      (![-5, -1] : Fin 2 → ℝ) = (-3 : ℝ) • ![1, 1] + (2 : ℝ) • ![-1, 1]) ∧
    (∃ e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      e 0 = (1 / √2 : ℝ) • !₂[1, 1] ∧ e 1 = (1 / √2 : ℝ) • !₂[-1, 1]) ∧
    (∀ e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      e 0 = (1 / √2 : ℝ) • !₂[1, 1] → e 1 = (1 / √2 : ℝ) • !₂[-1, 1] →
      ∀ a b c : ℝ, mat e (Matrix.toEuclideanLin A) = !![a, b; 0, c] ↔ a = 3 ∧ b = -3 ∧ c = 2) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V) (v w : V) (t p q : ℝ), t ≠ 0 →
      (T (t • w) = p • (t • v) + q • (t • w) ↔ T w = p • v + q • w) := by
  intro A
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun e e0 e1 a b c => ?_, fun V _ _ T v w t p q ht => ?_⟩
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num
  · let f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![(1 / √2 : ℝ) • !₂[1, 1], (1 / √2 : ℝ) • !₂[-1, 1]]
    have ho : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;> simp [f, Fin.sum_univ_two] <;> field_simp <;> norm_num
    have sp := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    exact ⟨OrthonormalBasis.mk ho sp.ge, by simp [f], by simp [f]⟩
  · have t0 : Matrix.toEuclideanLin A (e 0) = (3 : ℝ) • e 0 := by
      rw [e0]; ext i
      fin_cases i <;> simp [A, Matrix.toLpLin_apply] <;>
        ring
    have t1 : Matrix.toEuclideanLin A (e 1) = (-3 : ℝ) • e 0 + (2 : ℝ) • e 1 := by
      rw [e0, e1]; ext i
      fin_cases i <;> simp [A, Matrix.toLpLin_apply] <;>
        ring
    have hm : mat e (Matrix.toEuclideanLin A) = !![3, -3; 0, 2] := by
      ext i j
      rw [mat_apply]
      fin_cases i <;> fin_cases j <;> simp [t0, t1, inner_add_right, inner_smul_right, e.inner_eq_ite]
    rw [hm]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h11 := congrFun (congrFun h 1) 1
      simp at h00 h01 h11
      exact ⟨h00.symm, h01.symm, h11.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  · rw [map_smul, smul_comm p t, smul_comm q t, ← smul_add]
    exact (smul_right_injective V ht).eq_iff

/-- If the matrix of `T` in an orthonormal basis is upper triangular, `T` maps the span of the first
`k` vectors into itself, and this span has the dimension `k`. -/
theorem flag {n : ℕ} {T : Op n} (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (h : ∀ i j, j < i → mat b T i j = 0) {k : ℕ} (hk : k ≤ n) :
    let U := Submodule.span ℂ (b '' {i | (i : ℕ) < k})
    finrank ℂ U = k ∧ ∀ u ∈ U, T u ∈ U := by
  intro U
  constructor
  · have e : b '' {i | (i : ℕ) < k} = Set.range (b ∘ Fin.castLE hk) := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.castLE hk i, i.2, rfl⟩
    have := finrank_span_eq_card (R := ℂ)
      (b.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk))
    rw [← e, Fintype.card_fin] at this
    exact this
  · intro u hu
    refine (Submodule.span_le (p := U.comap T)).2 ?_ hu
    rintro _ ⟨j, hj, rfl⟩
    change T (b j) ∈ U
    rw [← b.sum_repr (T (b j))]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have := h i j (Fin.lt_def.2 (lt_of_lt_of_le hj (not_lt.1 hi)))
      rw [mat_apply] at this
      rw [b.repr_apply_apply, this, zero_smul]
      exact Submodule.zero_mem _

/-- Drill `what-every-operator-has`. Every operator on `ℂⁿ` has an orthonormal basis in which its
matrix is upper triangular, one in which it is lower triangular, and for each `k` from `0` to `n` a
subspace of dimension `k` that it maps into itself. The steps are certified too: the opposite order of
a basis of the first kind gives the second, and the span of its first `k` vectors the third. For every
`n ≥ 2` there is an operator with `Te₁ = 0`, `Te₂ = e₁` and `Teᵢ = 0` for all other `i`, and it has a
diagonal matrix in no basis at all, orthonormal or not. -/
theorem what_every_operator_has :
    (∀ (n : ℕ) (T : Op n),
      (∃ b, ∀ i j, j < i → mat b T i j = 0) ∧ (∃ b, ∀ i j, i < j → mat b T i j = 0) ∧
      (∀ k ≤ n, ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin n)), finrank ℂ U = k ∧ ∀ u ∈ U, T u ∈ U) ∧
      ∀ b, (∀ i j, j < i → mat b T i j = 0) →
        (∀ i j, i < j → mat (b.reindex Fin.revPerm) T i j = 0) ∧
        ∀ k ≤ n, let U := Submodule.span ℂ (b '' {i | (i : ℕ) < k})
          finrank ℂ U = k ∧ ∀ u ∈ U, T u ∈ U) ∧
    ∀ n : ℕ, ∃ T : Op (n + 2),
      (T (EuclideanSpace.single 0 1) = 0 ∧ T (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 ∧
        ∀ i, i ≠ 0 → i ≠ 1 → T (EuclideanSpace.single i 1) = 0) ∧
      (¬ ∃ b : Basis (Fin (n + 2)) ℂ (EuclideanSpace ℂ (Fin (n + 2))),
        (LinearMap.toMatrix b b T).IsDiag) ∧
      (¬ ∃ b : OrthonormalBasis (Fin (n + 2)) ℂ (EuclideanSpace ℂ (Fin (n + 2))),
        (mat b T).IsDiag) := by
  have rev : ∀ (n : ℕ) (T : Op n) (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))),
      (∀ i j, j < i → mat b T i j = 0) →
      ∀ i j, i < j → mat (b.reindex Fin.revPerm) T i j = 0 := by
    intro n T b h i j hij
    have := h i.rev j.rev (Fin.rev_lt_rev.2 hij)
    rw [mat_apply] at this ⊢
    simpa using this
  constructor
  · intro n T
    obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ i j, j < i → mat b T i j = 0 := by
      obtain ⟨b, hb⟩ := Lessons.Spectral.Schur.schur T
      refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), fun i j hij => ?_⟩
      have := hb (Fin.cast finrank_euclideanSpace_fin.symm i)
        (Fin.cast finrank_euclideanSpace_fin.symm j) hij
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply] at this
      rw [mat_apply]
      simpa using this
    exact ⟨⟨b, hb⟩, ⟨_, rev n T b hb⟩, fun k hk => ⟨_, flag b hb hk⟩,
      fun c hc => ⟨rev n T c hc, fun k hk => flag c hc hk⟩⟩
  · intro n
    let T : Op (n + 2) := op (Matrix.single 0 1 1)
    have ht : ∀ i, T (EuclideanSpace.single i 1) = if i = 1 then EuclideanSpace.single 0 1 else 0 := by
      intro i
      ext j
      by_cases hi : i = 1 <;>
        simp [T, Matrix.toLpLin_apply, Matrix.single_apply, hi, eq_comm]
    have sq : T * T = 0 := by
      change op _ * op _ = 0
      rw [← op_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by simp)]
      exact map_zero _
    have h1 : T (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by simp [ht]
    have no : ¬ ∃ b : Basis (Fin (n + 2)) ℂ (EuclideanSpace ℂ (Fin (n + 2))),
        (LinearMap.toMatrix b b T).IsDiag := by
      rintro ⟨b, hb⟩
      have hT : T = 0 := by
        apply (LinearMap.toMatrix b b).injective
        have hq := congrArg (LinearMap.toMatrix b b) sq
        rw [LinearMap.toMatrix_mul, map_zero] at hq
        rw [map_zero]
        rw [← hb.diagonal_diag] at hq ⊢
        rw [Matrix.diagonal_mul_diagonal] at hq
        ext i j
        by_cases hij : i = j
        · subst hij
          have := congrFun (congrFun hq i) i
          simpa using this
        · simp [hij]
      rw [hT] at h1
      have := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) h1
      simp at this
    exact ⟨T, ⟨by simp [ht], h1, fun i _ hi => by simp [ht, hi]⟩, no,
      fun ⟨b, hb⟩ => no ⟨b.toBasis, hb⟩⟩

/-! ### Rows and columns -/

/-- Drill `missing-in-the-column`. For a real matrix of size three with `AᵀA = AAᵀ`, the first row
`(2, 2, 1)` and the first column `(2, 1, c)`, `c > 0`, the number `c` is `2`. The first entry of `AᵀA`
is the sum of the squares of the first column, that of `AAᵀ` the one of the first row. Such a matrix
exists. -/
theorem missing_in_the_column :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = A * Aᵀ → A 0 = ![2, 2, 1] → A 1 0 = 1 → 0 < A 2 0 →
      A 2 0 = 2) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, (Aᵀ * A) 0 0 = A 0 0 ^ 2 + A 1 0 ^ 2 + A 2 0 ^ 2 ∧
      (A * Aᵀ) 0 0 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = A * Aᵀ ∧ A 0 = ![2, 2, 1] ∧ A 1 0 = 1 ∧ A 2 0 = 2 := by
  have key : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (Aᵀ * A) 0 0 = A 0 0 ^ 2 + A 1 0 ^ 2 + A 2 0 ^ 2 ∧
      (A * Aᵀ) 0 0 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 := by
    intro A
    constructor <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  refine ⟨fun A h h0 h1 h2 => ?_, key, !![2, 2, 1; 1, -2, 2; 2, -1, -2], ?_, rfl, rfl, rfl⟩
  · have e := congrFun (congrFun h 0) 0
    rw [(key A).1, (key A).2, h0, h1] at e
    simp at e
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- Every number `z`, as the operator `v ↦ zv`, commutes with its adjoint. -/
theorem normal_smul_one {n : ℕ} (z : ℂ) : Normal (z • (1 : Op n)) := by
  have h : LinearMap.adjoint (z • (1 : Op n)) = conj z • (1 : Op n) := by
    rw [← LinearMap.star_eq_adjoint, star_smul, star_one]; rfl
  rw [Normal, h]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_comm]

/-- Drill `what-equal-lengths-give`. Let `T*T = TT*` on `ℂⁿ`. Then `‖Tv‖ = ‖T*v‖`, and the first, the
second and the fourth statement hold for every `v` and `λ`. `T - λ` has the adjoint `T* - λ̄` and
commutes with it. For the operator `T = i` on `ℂⁿ` with `n ≥ 1` the third statement fails for every
`v ≠ 0`, and `T* ≠ T`. -/
theorem what_equal_lengths_give :
    (∀ (n : ℕ) (T : Op n), Normal T →
      (∀ v, ‖T v‖ = ‖LinearMap.adjoint T v‖) ∧
      (∀ v, T v = 0 → LinearMap.adjoint T v = 0) ∧
      (∀ v (l : ℂ), T v = l • v → LinearMap.adjoint T v = conj l • v) ∧
      (∀ v, T (T v) = 0 → T v = 0) ∧
      ∀ l : ℂ, LinearMap.adjoint (T - l • (1 : Op n)) = LinearMap.adjoint T - conj l • (1 : Op n) ∧
        Normal (T - l • (1 : Op n))) ∧
    ∀ n : ℕ, let T : Op (n + 1) := Complex.I • 1
      Normal T ∧ (∀ v, v ≠ 0 → T v = Complex.I • v ∧ LinearMap.adjoint T v ≠ Complex.I • v) ∧
      (∃ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0) ∧ LinearMap.adjoint T ≠ T := by
  have shift : ∀ (n : ℕ) (T : Op n) (l : ℂ),
      LinearMap.adjoint (T - l • (1 : Op n)) = LinearMap.adjoint T - conj l • (1 : Op n) := by
    intro n T l
    simp only [← LinearMap.star_eq_adjoint, star_sub, star_smul, star_one]
    rfl
  constructor
  · intro n T h
    have e := Lessons.Linear.NormalEigenvectors.equalNorms T h
    have c := Lessons.Linear.NormalEigenvectors.conjugate T h
    have zero : ∀ v, T v = 0 → LinearMap.adjoint T v = 0 := fun v hv => by
      rw [← norm_eq_zero, ← e.2.1 v, hv, norm_zero]
    refine ⟨e.2.1, zero, fun v l => (c.1 l v).1, fun v hv => ?_, fun l => ⟨shift n T l, ?_⟩⟩
    · rw [← inner_self_eq_zero (𝕜 := ℂ), ← LinearMap.adjoint_inner_left, zero _ hv, inner_zero_left]
    · unfold Normal at h ⊢
      rw [shift]
      simp only [sub_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul, mul_comm l]
      abel
  · intro n T
    have ha : LinearMap.adjoint T = (-Complex.I) • (1 : Op (n + 1)) := by
      have := shift (n + 1) 0 (-Complex.I)
      simpa [T] using this
    have hv : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0 →
        T v = Complex.I • v ∧ LinearMap.adjoint T v ≠ Complex.I • v := by
      refine fun v hv => ⟨rfl, fun h => ?_⟩
      rw [ha] at h
      have h' : ((-Complex.I) - Complex.I) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h
      rcases smul_eq_zero.1 h' with h' | h'
      · have := congrArg Complex.im h'
        norm_num at this
      · exact hv h'
    have ex : ∃ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0 := exists_ne 0
    refine ⟨normal_smul_one _, hv, ex, fun h => ?_⟩
    obtain ⟨v, h0⟩ := ex
    exact (hv v h0).2 (by rw [h]; rfl)

/-! ### Decide without an eigenvector -/

/-- Drill `which-have-perpendicular-eigenvectors`. A complex matrix of any size has an orthonormal
basis of eigenvectors exactly if `A*A = AA*`. The first, the third and the last matrix have one, the
second and the fourth have none. The products are `10`, `5` and `1` times the unit matrix. In the
second matrix the squares of the first row have the sum `1`, those of the first column `4`. In the
fourth each row is as long as its column, but the first entry of the second row is `i` in `A*A` and
`-i` in `AA*`. -/
theorem which_have_perpendicular_eigenvectors :
    let I := Complex.I
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![3, 1; -1, 3]
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 2, 0]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![2, I; I, 2]
    let M₃ : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; I, 2]
    let M₄ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let Good := fun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) =>
      ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ j, ∃ μ : ℂ, op M (b j) = μ • b j
    (Good M₀ ∧ ¬ Good M₁ ∧ Good M₂ ∧ ¬ Good M₃ ∧ Good M₄) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Good M ↔ Mᴴ * M = M * Mᴴ) ∧
    (M₀ᴴ * M₀ = (10 : ℂ) • 1 ∧ M₀ * M₀ᴴ = (10 : ℂ) • 1) ∧
    (M₂ᴴ * M₂ = (5 : ℂ) • 1 ∧ M₂ * M₂ᴴ = (5 : ℂ) • 1) ∧
    (M₄ᴴ * M₄ = 1 ∧ M₄ * M₄ᴴ = 1) ∧
    (∑ j, ‖M₁ 0 j‖ ^ 2 = 1 ∧ ∑ i, ‖M₁ i 0‖ ^ 2 = 2 ^ 2) ∧
    (∀ k, ∑ j, ‖M₃ k j‖ ^ 2 = ∑ i, ‖M₃ i k‖ ^ 2) ∧
    (M₃ᴴ * M₃) 1 0 = I ∧ (M₃ * M₃ᴴ) 1 0 = -I := by
  intro I M₀ M₁ M₂ M₃ M₄ Good
  have hI : I * I = -1 := Complex.I_mul_I
  have good : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Good M ↔ Mᴴ * M = M * Mᴴ :=
    fun n M => (basis_iff_normal (op M)).trans (normal_op M)
  have p0 : M₀ᴴ * M₀ = (10 : ℂ) • 1 ∧ M₀ * M₀ᴴ = (10 : ℂ) • 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [M₀, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  have p2 : M₂ᴴ * M₂ = (5 : ℂ) • 1 ∧ M₂ * M₂ᴴ = (5 : ℂ) • 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [M₂, I, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> ring
  have p4 : M₄ᴴ * M₄ = 1 ∧ M₄ * M₄ᴴ = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [M₄, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
  have a3 : (M₃ᴴ * M₃) 1 0 = I := by
    norm_num [M₃, I, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; ring
  have b3 : (M₃ * M₃ᴴ) 1 0 = -I := by
    norm_num [M₃, I, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; ring
  refine ⟨⟨(good _ _).2 (p0.1.trans p0.2.symm), fun h => ?_, (good _ _).2 (p2.1.trans p2.2.symm),
    fun h => ?_, (good _ _).2 (p4.1.trans p4.2.symm)⟩, good, p0, p2, p4, ⟨?_, ?_⟩, fun k => ?_, a3, b3⟩
  · have := congrFun (congrFun ((good _ _).1 h) 0) 0
    norm_num [M₁, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at this
  · have := congrFun (congrFun ((good _ _).1 h) 1) 0
    rw [a3, b3] at this
    have := congrArg Complex.im this
    norm_num [I] at this
  · norm_num [M₁, Fin.sum_univ_two]
  · norm_num [M₁, Fin.sum_univ_two]
  · fin_cases k <;> norm_num [M₃, I, Fin.sum_univ_two]

/-- Drill `complete-the-matrix`. For real `c`, `d` the matrix with the rows `(1, 3)` and `(c, d)`
satisfies `AᵀA = AAᵀ` and is not symmetric exactly if `c = -3` and `d = 1`. The equation `AᵀA = AAᵀ`
says `c² = 9` and `3 + cd = c + 3d` (the last entry then agrees as well), and `A` is symmetric exactly
if `c = 3`. -/
theorem complete_the_matrix (c d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; c, d]
    (Aᵀ * A = A * Aᵀ ∧ Aᵀ ≠ A ↔ c = -3 ∧ d = 1) ∧
    (Aᵀ * A = A * Aᵀ ↔ c ^ 2 = 9 ∧ 3 + c * d = c + 3 * d) ∧ (Aᵀ = A ↔ c = 3) := by
  intro A
  have sym : Aᵀ = A ↔ c = 3 := by
    constructor
    · intro h; simpa [A] using congrFun (congrFun h 0) 1
    · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have nor : Aᵀ * A = A * Aᵀ ↔ c ^ 2 = 9 ∧ 3 + c * d = c + 3 * d := by
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 0) 1
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  refine ⟨?_, nor, sym⟩
  rw [nor, ne_eq, sym]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have h3 : c = -3 := by
      have : (c - 3) * (c + 3) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith) h2
      · linarith
    subst h3
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-! ### Common eigenvectors -/

/-- Drill `commuting-with-a-reflection`. For real `x`, `y`, `z` the matrix `B` with the rows `(5, x)`
and `(y, z)` commutes with the matrix `C` with the rows `(1, 2)` and `(2, 1)` and sends `(1, 1)` to
`(8, 8)` exactly if `x = 3`, `y = 3` and `z = 5`, and then `(1, -1)` has the eigenvalue `2` and no
other. `C` has the eigenvectors `(1, 1)` and `(1, -1)` with the eigenvalues `3` and `-1`, and every `B`
that commutes with `C` has them too. The last part is the note, with the hypothesis that it needs: if
the eigenvectors of `M` for `μ` are only the multiples of `v`, then `v` stays on its line under every
matrix that commutes with `M`. -/
theorem commuting_with_a_reflection :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    (∀ x y z : ℝ, let B : Matrix (Fin 2) (Fin 2) ℝ := !![5, x; y, z]
      (B * C = C * B ∧ B *ᵥ ![1, 1] = ![8, 8] ↔ x = 3 ∧ y = 3 ∧ z = 5) ∧
      (B * C = C * B → B *ᵥ ![1, 1] = ![8, 8] →
        z = 5 ∧ ∀ μ : ℝ, B *ᵥ ![1, -1] = μ • ![1, -1] ↔ μ = 2)) ∧
    (C *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧ C *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1]) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B * C = C * B →
      (∃ μ : ℝ, B *ᵥ ![1, 1] = μ • ![1, 1]) ∧ ∃ μ : ℝ, B *ᵥ ![1, -1] = μ • ![1, -1]) ∧
    ∀ (n : ℕ) (M B : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ), B * M = M * B →
      M *ᵥ v = μ • v → (∀ w, M *ᵥ w = μ • w → ∃ t : ℝ, w = t • v) → ∃ t : ℝ, B *ᵥ v = t • v := by
  intro C
  have com : ∀ p x y z : ℝ, !![p, x; y, z] * C = C * !![p, x; y, z] ↔ x = y ∧ z = p := by
    intro p x y z
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 0) 1
      simp [C, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have main : ∀ x y z : ℝ, (!![5, x; y, z] * C = C * !![5, x; y, z] ∧
      !![5, x; y, z] *ᵥ ![1, 1] = ![8, 8]) ↔ x = 3 ∧ y = 3 ∧ z = 5 := by
    intro x y z
    rw [com]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      have h2 := congrFun h 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
      exact ⟨by linarith, by linarith, h1⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun x y z => ⟨main x y z, fun h h' => ?_⟩, ⟨?_, ?_⟩, fun B h => ?_,
    fun n M B μ v h hv hw => hw _ ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := (main x y z).1 ⟨h, h'⟩
    refine ⟨rfl, fun μ => ⟨fun e => ?_, ?_⟩⟩
    · have := congrFun e 0
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      exact this.symm
    · rintro rfl
      ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Matrix.eta_fin_two B] at h ⊢
    obtain ⟨h0, h1⟩ := (com _ _ _ _).1 h
    refine ⟨⟨B 0 0 + B 0 1, ?_⟩, ⟨B 0 0 - B 0 1, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- Drill `two-that-commute`. Let `S` and `T` be operators on `ℂⁿ` that commute with their adjoints
and with each other. Then `S + T` and `ST` commute with their adjoints, `ST* = T*S`, and there is an
orthonormal basis of vectors that are eigenvectors of `S`, `T`, `S*`, `T*`, `S + T` and `ST`. For
every `n ≥ 2` there are such `S` and `T` with `S = 1` and `T` with the eigenvalues `0` and `1`; there
some eigenvector of `S` is not one of `T`, and the eigenvalues are not the same. -/
theorem two_that_commute :
    (∀ (n : ℕ) (S T : Op n), Normal S → Normal T → S * T = T * S →
      Normal (S + T) ∧ Normal (S * T) ∧ S * LinearMap.adjoint T = LinearMap.adjoint T * S ∧
      ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ j, ∃ s t : ℂ,
        S (b j) = s • b j ∧ T (b j) = t • b j ∧ LinearMap.adjoint S (b j) = conj s • b j ∧
        LinearMap.adjoint T (b j) = conj t • b j ∧ (S + T) (b j) = (s + t) • b j ∧
        (S * T) (b j) = (s * t) • b j) ∧
    ∀ n : ℕ, ∃ S T : Op (n + 2), Normal S ∧ Normal T ∧ S * T = T * S ∧ S = 1 ∧
      Module.End.HasEigenvalue T 0 ∧ Module.End.HasEigenvalue T 1 ∧
      (∃ v, v ≠ 0 ∧ S v = (1 : ℂ) • v ∧ ¬ ∃ μ : ℂ, T v = μ • v) ∧
      ¬ ∀ μ : ℂ, Module.End.HasEigenvalue S μ ↔ Module.End.HasEigenvalue T μ := by
  constructor
  · intro n S T hS hT h
    have key := Lessons.Spectral.Commuting.normalCommuting (fun i : Bool => if i then S else T)
      (fun i => by cases i; exacts [⟨hT⟩, ⟨hS⟩])
      (fun i j => by
        cases i <;> cases j
        exacts [Commute.refl _, h.symm, h, Commute.refl _])
    obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ j, (∃ s : ℂ, S (b j) = s • b j) ∧ ∃ t : ℂ, T (b j) = t • b j := by
      obtain ⟨b, hb⟩ := key.2
      exact ⟨b.reindex (finCongr finrank_euclideanSpace_fin), fun j =>
        ⟨by simpa using hb _ true, by simpa using hb _ false⟩⟩
    choose s hs using fun j => (hb j).1
    choose t ht using fun j => (hb j).2
    have ha : ∀ j, (S + T) (b j) = (s j + t j) • b j := fun j => by
      rw [LinearMap.add_apply, hs, ht, add_smul]
    have hm : ∀ j, (S * T) (b j) = (s j * t j) • b j := fun j => by
      rw [_root_.mul_apply_eq_comp, ht, map_smul, hs, smul_smul, mul_comm]
    exact ⟨(basis_iff_normal _).1 ⟨b, fun j => ⟨_, ha j⟩⟩, (basis_iff_normal _).1 ⟨b, fun j => ⟨_, hm j⟩⟩,
      key.1 true false, b, fun j => ⟨s j, t j, hs j, ht j, adjoint_on_basis b hs j,
        adjoint_on_basis b ht j, ha j, hm j⟩⟩
  · intro n
    let D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.diagonal fun i => if i = 0 then 0 else 1
    have hD : ∀ (v : EuclideanSpace ℂ (Fin (n + 2))) i, op D v i = (if i = 0 then 0 else 1) * v i :=
      fun v i => by simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have e0 : Module.End.HasEigenvalue (op D) 0 := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single 0 1)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, by simp⟩
      ext i; rw [hD]; by_cases hi : i = 0 <;> simp [hi]
    have e1 : Module.End.HasEigenvalue (op D) 1 := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single 1 1)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, by simp⟩
      ext i; rw [hD]; by_cases hi : i = 0 <;> simp [hi]
    refine ⟨1, op D, ?_, ?_, by rw [one_mul, mul_one], rfl, e0, e1,
      ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun h => ?_, by simp, ?_⟩, fun h => ?_⟩
    · simpa using normal_smul_one (n := n + 2) 1
    · rw [normal_op, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    · have := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) h
      simp at this
    · rintro ⟨μ, h⟩
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 1) h
      simp only [hD] at h0 h1
      simp at h0 h1
      rw [← h0] at h1
      exact one_ne_zero h1
    · obtain ⟨v, hv⟩ := ((h 0).2 e0).exists_hasEigenvector
      exact hv.2 (by simpa using hv.apply_eq_smul)

end Arche.Drills.Items.RowAndColumn
