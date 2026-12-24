import Arche.Lessons.First.L2Invariant.Basics

/-! A matrix is upper triangular exactly when the spans of the first vectors are invariant. -/

namespace Arche.Lessons.First.L2Invariant.Flag
open Module Polynomial Basics
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- `W_k`, the span of the first `k` vectors `v_1, …, v_k`. In Lean `v_1` has the index `0`. -/
noncomputable def W (v : Basis (Fin n) K V) (k : ℕ) : Submodule K V :=
  Submodule.span K (v '' {i | i.val < k})

/-- The matrix of `T` has no entries below the diagonal. -/
def Upper (T : V →ₗ[K] V) (v : Basis (Fin n) K V) : Prop :=
  ∀ i j : Fin n, j < i → LinearMap.toMatrix v v T i j = 0

/-- The diagonal entries. -/
noncomputable def diag (T : V →ₗ[K] V) (v : Basis (Fin n) K V) (i : Fin n) : K :=
  LinearMap.toMatrix v v T i i

lemma mem_W (v : Basis (Fin n) K V) {i : Fin n} {k : ℕ} (h : i.val < k) : v i ∈ W v k :=
  Submodule.subset_span ⟨i, h, rfl⟩

lemma W_mono (v : Basis (Fin n) K V) {k l : ℕ} (h : k ≤ l) : W v k ≤ W v l :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

lemma mem_W_iff (v : Basis (Fin n) K V) (k : ℕ) (x : V) :
    x ∈ W v k ↔ ∀ i : Fin n, k ≤ i.val → v.repr x i = 0 := by
  rw [W, v.mem_span_image]
  constructor
  · intro h i hi
    by_contra h0
    exact absurd (h (Finsupp.mem_support_iff.mpr h0)) (not_lt.mpr hi)
  · intro h i hi
    by_contra h0
    exact Finsupp.mem_support_iff.mp hi (h i (not_lt.mp h0))

/-- The column of `T v_j` has no entries below the diagonal exactly when `T v_j` lies in `W_j`. -/
lemma column_iff (T : V →ₗ[K] V) (v : Basis (Fin n) K V) (j : Fin n) :
    (∀ i, j < i → LinearMap.toMatrix v v T i j = 0) ↔ T (v j) ∈ W v (j.val + 1) := by
  rw [mem_W_iff]
  simp only [LinearMap.toMatrix_apply]
  exact Iff.rfl

/-- Step 1. -/
lemma triangular_iff (T : V →ₗ[K] V) (v : Basis (Fin n) K V) :
    Upper T v ↔ ∀ k ≤ n, Invariant T (W v k) := by
  constructor
  · intro h k _
    have : W v k ≤ (W v k).comap T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact W_mono v (Nat.succ_le_of_lt hj) ((column_iff T v j).mp fun i => h i j)
    exact this
  · intro h i j
    exact (column_iff T v j).mpr (h (j.val + 1) j.isLt _ (mem_W v (Nat.lt_succ_self _))) i

/-- Step 2. The operator `T - d_k` maps `W_k` into `W_{k-1}`. -/
lemma one_step (T : V →ₗ[K] V) (v : Basis (Fin n) K V) (h : Upper T v) (j : Fin n) :
    ∀ x ∈ W v (j.val + 1), shift T (diag T v j) x ∈ W v j.val := by
  have : W v (j.val + 1) ≤ (W v j.val).comap (shift T (diag T v j)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · -- `v_i` lies in the invariant subspace `W_{k-1}`
      exact Submodule.sub_mem _ ((triangular_iff T v).mp h _ j.isLt.le _ (mem_W v hlt))
        (Submodule.smul_mem _ _ (mem_W v hlt))
    · obtain rfl := Fin.ext heq
      change shift T (diag T v i) (v i) ∈ W v i.val
      rw [mem_W_iff]
      intro r hr
      rw [shift_apply, map_sub, map_smul, sub_apply, smul_apply, v.repr_self]
      rcases hr.eq_or_lt with e | lt
      · obtain rfl := Fin.ext e
        simp [diag, LinearMap.toMatrix_apply]
      · have z := h r i lt
        rw [LinearMap.toMatrix_apply] at z
        have ne : i ≠ r := fun e => by subst e; exact lt_irrefl _ lt
        rw [z, Finsupp.single_eq_of_ne ne.symm, smul_zero, sub_zero]
  exact this

/-- Step 3. The last factor is applied first, and each factor goes one step down. -/
lemma factors_zero (T : V →ₗ[K] V) (v : Basis (Fin n) K V) (h : Upper T v) :
    (List.ofFn fun i => (shift T (diag T v i) : End K V)).prod = 0 := by
  have down (k : ℕ) (hk : k ≤ n) : ∀ x ∈ W v k,
      (List.ofFn fun i : Fin k =>
        (shift T (diag T v (Fin.castLE hk i)) : End K V)).prod x ∈ W v 0 := by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        mul_apply_eq_comp]
      exact ih (by omega) _ (one_step T v h ⟨k, hk⟩ x hx)
  have zero : W v 0 = ⊥ := by simp [W]
  have all : W v n = ⊤ := by
    rw [← v.span_eq, W]; congr 1; ext x; simp
  ext x
  have := down n le_rfl x (all ▸ Submodule.mem_top)
  rw [zero, Submodule.mem_bot] at this
  exact this

lemma first_eq_W (v : Basis (Fin (n + 1)) K V) : first n 1 v = W v n := by
  unfold first W
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩

/-- Step 4. Induction: the restriction to `W_{n-1}` is triangular, and on the line `V / W_{n-1}`
the operator is multiplication by `d_n`. -/
lemma charpoly_eq {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (T : V →ₗ[K] V) (v : Basis (Fin n) K V) (h : Upper T v) :
    T.charpoly = ∏ i, (X - C (diag T v i)) := by
  induction n generalizing V with
  | zero => rw [← LinearMap.charpoly_toMatrix T v, Matrix.charpoly, Matrix.det_isEmpty]; simp
  | succ n ih =>
    have inv : Invariant T (first n 1 v) :=
      first_eq_W v ▸ (triangular_iff T v).mp h n (Nat.le_succ n)
    have entry (i j : Fin n) : LinearMap.toMatrix (inside v) (inside v) (T.restrict inv) i j =
        LinearMap.toMatrix v v T i.castSucc j.castSucc := by
      rw [matrix_inside]; rfl
    have up : Upper (T.restrict inv) (inside v) := fun i j lt => by
      rw [entry]; exact h _ _ (Fin.castSucc_lt_castSucc_iff.mpr lt)
    have line : ((first n 1 v).mapQ (first n 1 v) T inv).charpoly =
        X - C (diag T v (Fin.last n)) := by
      rw [← LinearMap.charpoly_toMatrix _ (outside v), matrix_outside, Matrix.charpoly,
        Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
      rfl
    rw [charpoly_mul T v inv, ih _ (inside v) up, line, Fin.prod_univ_castSucc]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [diag, entry]; rfl

/-- lin.invariant.flag.proof: (a) triangular means that every `W_k` is invariant; (b) each factor
`T - d_k` maps `W_k` into `W_{k-1}`, and the product of the factors is `0`; (c) the characteristic
polynomial and the eigenvalues. -/
theorem flag [FiniteDimensional K V] (T : V →ₗ[K] V) (v : Basis (Fin n) K V) :
    (Upper T v ↔ ∀ k ≤ n, Invariant T (W v k)) ∧
    (Upper T v →
      ((∀ i : Fin n, ∀ x ∈ W v (i.val + 1), shift T (diag T v i) x ∈ W v i.val) ∧
        (List.ofFn fun i => (shift T (diag T v i) : End K V)).prod = 0) ∧
      T.charpoly = ∏ i, (X - C (diag T v i)) ∧
      ∀ l : K, Eigenvalue T l ↔ ∃ i, l = diag T v i) := by
  refine ⟨triangular_iff T v, fun h => ⟨⟨one_step T v h, factors_zero T v h⟩, charpoly_eq T v h,
    fun l => ?_⟩⟩
  rw [eigenvalue_iff_root, charpoly_eq T v h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end Arche.Lessons.First.L2Invariant.Flag
