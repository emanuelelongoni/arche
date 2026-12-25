import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Eigenvalues as roots of the characteristic polynomial, invariant subspaces as blocks of zeros,
and two false claims about them. -/

namespace Arche.Lessons.First.L2Invariant.Basics
open Module Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `l` is an eigenvalue of `T`: some `v ≠ 0` satisfies `T v = l v`. -/
def Eigenvalue (T : V →ₗ[K] V) (l : K) : Prop := ∃ v : V, v ≠ 0 ∧ T v = l • v

/-- The operator `T - l`. -/
def shift (T : V →ₗ[K] V) (l : K) : V →ₗ[K] V := T - l • LinearMap.id

@[simp] lemma shift_apply (T : V →ₗ[K] V) (l : K) (v : V) : shift T l v = T v - l • v := rfl

/-- `U` is invariant under `T`. -/
abbrev Invariant (T : V →ₗ[K] V) (U : Submodule K V) : Prop := ∀ u ∈ U, T u ∈ U

section Roots

/-- Step 1 of roots: a change of the basis conjugates the matrix, and the determinant of
`tI - A` stays. -/
lemma same_charpoly {n : ℕ} (T : V →ₗ[K] V) (b b' : Basis (Fin n) K V) :
    (LinearMap.toMatrix b' b' T).charpoly = (LinearMap.toMatrix b b T).charpoly := by
  let A := LinearMap.toMatrix b b T
  let P := b.toMatrix b'
  let Q := b'.toMatrix b
  have hQP : Q * P = 1 := b'.toMatrix_mul_toMatrix_flip b
  have hA : LinearMap.toMatrix b' b' T = Q * A * P :=
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b T).symm
  let q := Q.map (C : K →+* K[X])
  let p := P.map (C : K →+* K[X])
  have hqp : q * p = 1 := by
    simp only [q, p]
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have conj : (Q * A * P).charmatrix = q * A.charmatrix * p := by
    have hX : q * Matrix.scalar (Fin n) (X : K[X]) * p = Matrix.scalar (Fin n) X := by
      rw [← (Matrix.scalar_commute (X : K[X]) (fun r => mul_comm _ r) q).eq, mul_assoc, hqp,
        mul_one]
    simp only [Matrix.charmatrix, RingHom.mapMatrix_apply]
    rw [mul_sub, sub_mul, hX, Matrix.map_mul, Matrix.map_mul]
  rw [hA, Matrix.charpoly, conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    hqp, Matrix.det_one, one_mul]
  rfl

/-- In every dimension: an eigenvalue is a number for which `T - l` is not injective. -/
lemma eigenvalue_iff (T : V →ₗ[K] V) (l : K) :
    Eigenvalue T l ↔ ¬ Function.Injective (shift T l) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  push Not
  exact ⟨fun ⟨v, h0, h⟩ => ⟨v, by simp [h], h0⟩,
    fun ⟨v, h, h0⟩ => ⟨v, h0, sub_eq_zero.mp (LinearMap.mem_ker.mp h)⟩⟩

variable [FiniteDimensional K V]

/-- Step 2 of roots, the last equivalence: the matrix of `T - l` and its determinant. -/
lemma not_injective_iff {n : ℕ} (T : V →ₗ[K] V) (b : Basis (Fin n) K V) (l : K) :
    ¬ Function.Injective (shift T l) ↔ (LinearMap.toMatrix b b T).charpoly.eval l = 0 := by
  let A := LinearMap.toMatrix b b T
  have hA : LinearMap.toMatrix b b (shift T l) = A - Matrix.scalar (Fin n) l := by
    rw [shift, map_sub, map_smul, LinearMap.toMatrix_id, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal]
  have inv : Function.Injective (shift T l) ↔ IsUnit (A - Matrix.scalar (Fin n) l) := by
    rw [← hA, LinearMap.isUnit_toMatrix_iff, End.isUnit_iff]
    exact ⟨fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h => h.1⟩
  have value : A.charpoly.eval l = (-1) ^ n * (A - Matrix.scalar (Fin n) l).det := by
    rw [Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg, Fintype.card_fin]
  rw [inv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, value]
  simp

/-- lin.invariant.roots.proof: (a) the characteristic polynomial of the matrix does not depend on
the basis, and `T.charpoly` is its name; (b) the four conditions; (c) at most `n` eigenvalues. -/
theorem roots (n : ℕ) (hn : finrank K V = n) (T : V →ₗ[K] V) :
    ((∀ b b' : Basis (Fin n) K V,
        (LinearMap.toMatrix b b T).charpoly = (LinearMap.toMatrix b' b' T).charpoly) ∧
      ∀ b : Basis (Fin n) K V, (LinearMap.toMatrix b b T).charpoly = T.charpoly) ∧
    (∀ l : K, (Eigenvalue T l ↔ ¬ Function.Injective (shift T l)) ∧
      (Eigenvalue T l ↔ ¬ Function.Surjective (shift T l)) ∧
      (Eigenvalue T l ↔ T.charpoly.eval l = 0)) ∧
    {l | Eigenvalue T l}.Finite ∧ {l | Eigenvalue T l}.ncard ≤ n := by
  classical
  let b := finBasisOfFinrankEq K V hn
  have name (b : Basis (Fin n) K V) : (LinearMap.toMatrix b b T).charpoly = T.charpoly :=
    LinearMap.charpoly_toMatrix T b
  have four (l : K) : Eigenvalue T l ↔ T.charpoly.eval l = 0 := by
    rw [eigenvalue_iff, not_injective_iff T b, name]
  refine ⟨⟨fun b b' => same_charpoly T b' b, name⟩, fun l => ⟨eigenvalue_iff T l, ?_, four l⟩, ?_⟩
  · rw [eigenvalue_iff, LinearMap.injective_iff_surjective]
  -- Step 3
  have monic : T.charpoly.Monic := name b ▸ Matrix.charpoly_monic _
  have deg : T.charpoly.natDegree = n := by
    rw [← name b, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have set : {l | Eigenvalue T l} = (T.charpoly.roots.toFinset : Set K) := by
    ext l
    simp [four, monic.ne_zero, IsRoot.def]
  rw [set, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg.le)⟩

/-- Part (b) for later use. -/
lemma eigenvalue_iff_root (T : V →ₗ[K] V) (l : K) : Eigenvalue T l ↔ T.charpoly.eval l = 0 :=
  ((roots _ rfl T).2.1 l).2.2

end Roots

section Blocks
variable {k m : ℕ}

/-- The span of the first `k` of the `k + m` vectors of a basis. -/
noncomputable def first (k m : ℕ) (b : Basis (Fin (k + m)) K V) : Submodule K V :=
  Submodule.span K (Set.range fun i : Fin k => b (Fin.castAdd m i))

/-- The matrix of `T` in the basis `b`, its rows and columns cut after the number `k`. -/
noncomputable def cut (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) K :=
  (LinearMap.toMatrix b b T).submatrix finSumFinEquiv finSumFinEquiv

lemma mem_first (b : Basis (Fin (k + m)) K V) (i : Fin k) : b (Fin.castAdd m i) ∈ first k m b :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The column of `T b_j`, cut after the row `k`. -/
lemma column (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) (j : Fin k ⊕ Fin m) :
    T (b (finSumFinEquiv j)) = ∑ i, cut T b (Sum.inl i) j • b (Fin.castAdd m i) +
      ∑ i, cut T b (Sum.inr i) j • b (Fin.natAdd k i) := by
  conv_lhs => rw [← b.sum_repr (T (b (finSumFinEquiv j))), Fin.sum_univ_add]
  simp [cut, LinearMap.toMatrix_apply]

/-- A vector lies in the span of the first vectors when its later coordinates are `0`. -/
lemma mem_first_iff (b : Basis (Fin (k + m)) K V) (v : V) :
    v ∈ first k m b ↔ ∀ i : Fin m, b.repr v (Fin.natAdd k i) = 0 := by
  constructor
  · intro hv i
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have : Fin.castAdd m j ≠ Fin.natAdd k i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [this]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro h
    rw [← b.sum_repr v, Fin.sum_univ_add]
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_first b i)

/-- Step 1 of blocks: invariance means a block of zeros. -/
lemma zeros (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) :
    Invariant T (first k m b) ↔ ∀ i j, cut T b (Sum.inr i) (Sum.inl j) = 0 := by
  have entry (j : Fin k) : T (b (Fin.castAdd m j)) ∈ first k m b ↔
      ∀ i, cut T b (Sum.inr i) (Sum.inl j) = 0 := by
    rw [mem_first_iff]
    simp [cut, LinearMap.toMatrix_apply]
  constructor
  · exact fun h i j => (entry j).mp (h _ (mem_first b j)) i
  · intro h
    have : first k m b ≤ (first k m b).comap T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact (entry j).mpr fun i => h i j
    exact this

/-- A matrix is read off from the images of the basis vectors. -/
lemma matrix_of_columns {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module K W]
    (c : Basis ι K W) (S : W →ₗ[K] W) (A : Matrix ι ι K)
    (h : ∀ j, S (c j) = ∑ i, A i j • c i) : LinearMap.toMatrix c c S = A := by
  ext i j
  rw [LinearMap.toMatrix_apply, h, c.repr_sum_self]

/-- The first vectors are a basis of their span. -/
noncomputable def inside (b : Basis (Fin (k + m)) K V) : Basis (Fin k) K (first k m b) :=
  Basis.span (b.linearIndependent.comp _ (Fin.castAdd_injective k m))

lemma inside_apply (b : Basis (Fin (k + m)) K V) (i : Fin k) :
    (inside b i : V) = b (Fin.castAdd m i) :=
  Basis.coe_span_apply _ i

/-- The classes of the later vectors are a basis of the quotient. -/
noncomputable def outside (b : Basis (Fin (k + m)) K V) : Basis (Fin m) K (V ⧸ first k m b) :=
  Basis.mk (v := fun i => (first k m b).mkQ (b (Fin.natAdd k i)))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have mem : ∑ j, g j • b (Fin.natAdd k j) ∈ first k m b := by
        rw [← Submodule.ker_mkQ (first k m b), LinearMap.mem_ker, map_sum]
        simpa using hg
      have := (mem_first_iff b _).mp mem i
      simpa [Finsupp.single_apply] using this)
    (by
      rintro x -
      obtain ⟨v, rfl⟩ := (first k m b).mkQ_surjective x
      rw [← b.sum_repr v, Fin.sum_univ_add, map_add, map_sum, map_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
        (Submodule.sum_mem _ fun i _ => ?_)
      · have gone : (first k m b).mkQ (b (Fin.castAdd m i)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (mem_first b i)
        rw [map_smul, gone, smul_zero]
        exact Submodule.zero_mem _
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma outside_apply (b : Basis (Fin (k + m)) K V) (i : Fin m) :
    outside b i = (first k m b).mkQ (b (Fin.natAdd k i)) :=
  Basis.mk_apply _ _ i

/-- Step 2 of blocks, inside. -/
lemma matrix_inside (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V)
    (h : Invariant T (first k m b)) :
    LinearMap.toMatrix (inside b) (inside b) (T.restrict h) = (cut T b).toBlocks₁₁ := by
  refine matrix_of_columns _ _ _ fun j => Subtype.ext ?_
  have c := column T b (Sum.inl j)
  simp only [(zeros T b).mp h, zero_smul, Finset.sum_const_zero, add_zero] at c
  rw [finSumFinEquiv_apply_left] at c
  rw [LinearMap.coe_restrict_apply, inside_apply, c, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, inside_apply]; rfl

/-- Step 2 of blocks, on the quotient. -/
lemma matrix_outside (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V)
    (h : Invariant T (first k m b)) :
    LinearMap.toMatrix (outside b) (outside b) ((first k m b).mapQ (first k m b) T h) =
      (cut T b).toBlocks₂₂ := by
  refine matrix_of_columns _ _ _ fun j => ?_
  have c := congrArg (first k m b).mkQ (column T b (Sum.inr j))
  have gone (i : Fin k) : (first k m b).mkQ (b (Fin.castAdd m i)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (mem_first b i)
  simp only [map_add, map_sum, map_smul, gone, smul_zero, Finset.sum_const_zero, zero_add] at c
  simp only [outside_apply]
  exact c

/-- The matrix of `T` has the block form of the statement. -/
lemma cut_eq (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) (h : Invariant T (first k m b)) :
    cut T b = Matrix.fromBlocks (cut T b).toBlocks₁₁ (cut T b).toBlocks₁₂ 0
      (cut T b).toBlocks₂₂ := by
  have z : (cut T b).toBlocks₂₁ = 0 := by ext i j; exact (zeros T b).mp h i j
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (cut T b), z]

variable [FiniteDimensional K V]

/-- Step 3 of blocks: `tI` minus the matrix has blocks as well. -/
lemma charpoly_mul (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) (h : Invariant T (first k m b)) :
    T.charpoly = (T.restrict h).charpoly * ((first k m b).mapQ (first k m b) T h).charpoly := by
  have whole : T.charpoly = (cut T b).charpoly := by
    rw [← LinearMap.charpoly_toMatrix T b]
    exact (Matrix.charpoly_reindex finSumFinEquiv.symm _).symm
  rw [whole, ← LinearMap.charpoly_toMatrix (T.restrict h) (inside b), matrix_inside,
    ← LinearMap.charpoly_toMatrix (Submodule.mapQ _ _ T h) (outside b), matrix_outside,
    cut_eq T b h]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, Matrix.map_zero _ (map_zero _), neg_zero,
    Matrix.det_fromBlocks_zero₂₁]
  rfl

/-- Every subspace is the span of the first vectors of some basis. -/
lemma adapted (U : Submodule K V) :
    ∃ (k m : ℕ) (b : Basis (Fin (k + m)) K V), U = first k m b := by
  let c := (finBasis K U).sumQuot (finBasis K (V ⧸ U))
  refine ⟨_, _, c.reindex finSumFinEquiv, ?_⟩
  have e (i) : c.reindex finSumFinEquiv (Fin.castAdd _ i) = (finBasis K U i : V) := by
    rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Basis.sumQuot_inl]
  unfold first
  simp only [e]
  rw [show Set.range (fun i => (finBasis K U i : V)) = U.subtype '' Set.range (finBasis K U) by
    rw [← Set.range_comp]; rfl, Submodule.span_image, Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- lin.invariant.blocks.proof, for a basis of `n = k + m` vectors. The conjunction lists part (a)
with the two diagonal blocks, part (b) with determinant and trace, part (c), and the last remark. -/
theorem blocks (T : V →ₗ[K] V) (b : Basis (Fin (k + m)) K V) :
    -- (a)
    (Invariant T (first k m b) ↔ ∃ A C D, cut T b = Matrix.fromBlocks A C 0 D) ∧
    (∀ h : Invariant T (first k m b), ∀ A C D, cut T b = Matrix.fromBlocks A C 0 D →
      ∃ (bU : Basis (Fin k) K (first k m b)) (bQ : Basis (Fin m) K (V ⧸ first k m b)),
        (∀ i, (bU i : V) = b (Fin.castAdd m i)) ∧
        (∀ i, bQ i = (first k m b).mkQ (b (Fin.natAdd k i))) ∧
        LinearMap.toMatrix bU bU (T.restrict h) = A ∧
        LinearMap.toMatrix bQ bQ ((first k m b).mapQ (first k m b) T h) = D) ∧
    -- (b)
    (∀ h : Invariant T (first k m b),
      T.charpoly = (T.restrict h).charpoly * ((first k m b).mapQ (first k m b) T h).charpoly ∧
      LinearMap.det T =
        LinearMap.det (T.restrict h) * LinearMap.det ((first k m b).mapQ (first k m b) T h) ∧
      LinearMap.trace K V T = LinearMap.trace K _ (T.restrict h) +
        LinearMap.trace K _ ((first k m b).mapQ (first k m b) T h) ∧
      -- (c)
      ∀ l : K, Eigenvalue T l ↔
        Eigenvalue (T.restrict h) l ∨ Eigenvalue ((first k m b).mapQ (first k m b) T h) l) ∧
    ∀ U : Submodule K V, ∃ (k m : ℕ) (b : Basis (Fin (k + m)) K V), U = first k m b := by
  refine ⟨⟨fun h => ⟨_, _, _, cut_eq T b h⟩, fun ⟨A, C, D, e⟩ => ?_⟩, fun h A C D e => ?_,
    fun h => ⟨charpoly_mul T b h, ?_, ?_, fun l => ?_⟩, adapted⟩
  · exact (zeros T b).mpr fun i j => by rw [e]; rfl
  · refine ⟨inside b, outside b, inside_apply b, outside_apply b, ?_, ?_⟩
    · rw [matrix_inside, e, Matrix.toBlocks_fromBlocks₁₁]
    · rw [matrix_outside, e, Matrix.toBlocks_fromBlocks₂₂]
  · rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix (inside b), matrix_inside,
      ← LinearMap.det_toMatrix (outside b), matrix_outside,
      ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    change (cut T b).det = _
    conv_lhs => rw [cut_eq T b h, Matrix.det_fromBlocks_zero₂₁]
  · rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.trace_eq_matrix_trace K (inside b),
      matrix_inside, LinearMap.trace_eq_matrix_trace K (outside b), matrix_outside]
    simp [Matrix.trace, Fin.sum_univ_add, cut, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  · rw [eigenvalue_iff_root, eigenvalue_iff_root, eigenvalue_iff_root, charpoly_mul T b h, eval_mul,
      mul_eq_zero]

end Blocks

section FalseSurjective

/-- lin.invariant.false-surjective.witness: multiplication by `t` on `K[t]` with `l = 0`, and what
is true in every dimension and in finite dimension. -/
theorem false_surjective (K : Type*) [Field K] :
    (let T : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X;
      (∀ f, T f = X * f) ∧ (∀ f, T f ≠ 1) ∧ ¬ Function.Surjective T ∧
      ¬ Function.Bijective (shift T 0) ∧ (∀ f, T f = 0 → f = 0) ∧ ¬ Eigenvalue T 0) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (l : K),
      (Eigenvalue T l ↔ ¬ Function.Injective (shift T l)) ∧
      (FiniteDimensional K V → (Function.Injective (shift T l) → Function.Surjective (shift T l)) ∧
        (¬ Function.Bijective (shift T l) → Eigenvalue T l))) := by
  refine ⟨?_, fun V _ _ T l => ⟨eigenvalue_iff T l, fun _ => ⟨?_, fun h => ?_⟩⟩⟩
  · intro T
    have one (f : K[X]) : T f ≠ 1 := by
      intro h
      have := congrArg (fun p : K[X] => p.coeff 0) h
      simp [T] at this
    have kernel (f : K[X]) (h : T f = 0) : f = 0 :=
      (mul_eq_zero.mp (h : X * f = 0)).resolve_left X_ne_zero
    have sur : ¬ Function.Surjective T := fun h => (h 1).elim one
    refine ⟨fun _ => rfl, one, sur, fun h => sur ?_, kernel, ?_⟩
    · have : shift T 0 = T := by ext1; simp [shift]
      exact this ▸ h.2
    · rintro ⟨f, h0, h⟩
      exact h0 (kernel f (by rw [h, zero_smul]))
  · exact LinearMap.injective_iff_surjective.mp
  · rw [eigenvalue_iff]
    exact fun i => h ⟨i, LinearMap.injective_iff_surjective.mp i⟩

end FalseSurjective

section FalseComplement

/-- The map `(x, y) ↦ (x + y, y)`. -/
def shear (K : Type*) [Field K] : K × K →ₗ[K] K × K where
  toFun p := (p.1 + p.2, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring

/-- The line of all `(x, 0)`. -/
def horizontal (K : Type*) [Field K] : Submodule K (K × K) := LinearMap.ker (LinearMap.snd K K K)

lemma mem_horizontal {K : Type*} [Field K] (p : K × K) : p ∈ horizontal K ↔ p.2 = 0 := Iff.rfl

/-- A complement of the horizontal line is a line spanned by some `w = (x, y)` with `y ≠ 0`. -/
lemma complement_line {K : Type*} [Field K] (W : Submodule K (K × K))
    (h : IsCompl (horizontal K) W) : ∃ w : K × K, w.2 ≠ 0 ∧ W = Submodule.span K {w} := by
  obtain ⟨u, hu, w, hw, sum⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top ▸ Submodule.mem_top : ((0, 1) : K × K) ∈ horizontal K ⊔ W)
  have w2 : w.2 = 1 := by
    have := congrArg Prod.snd sum
    simpa [(mem_horizontal u).mp hu] using this
  refine ⟨w, by simp [w2], le_antisymm (fun z hz => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)⟩
  have both : z - z.2 • w ∈ horizontal K ⊓ W :=
    ⟨(mem_horizontal _).mpr (by simp [w2]), W.sub_mem hz (W.smul_mem _ hw)⟩
  rw [h.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at both
  exact Submodule.mem_span_singleton.mpr ⟨z.2, both.symm⟩

/-- What is true: with a basis of eigenvectors every invariant subspace has an invariant
complement. The eigenvectors in `U` span `U`, and a basis of `U` chosen from them is completed by
eigenvectors of `T`. -/
lemma invariant_complement [FiniteDimensional K V] {ι : Type*} (T : V →ₗ[K] V) (b : Basis ι K V)
    (hb : ∀ i, ∃ l : K, T (b i) = l • b i) (U : Submodule K V) (hU : Invariant T U) :
    ∃ W, Invariant T W ∧ IsCompl U W := by
  let E : Set V := {v | ∃ l : K, T v = l • v}
  have spanE : Submodule.span K E = ⊤ :=
    top_le_iff.mp (b.span_eq ▸ Submodule.span_mono (Set.range_subset_iff.mpr hb))
  have eigenspaces : ⨆ l, End.eigenspace (T : End K V) l = ⊤ := by
    rw [← top_le_iff, ← spanE, Submodule.span_le]
    rintro v ⟨l, hl⟩
    exact Submodule.mem_iSup_of_mem l (End.mem_eigenspace_iff.mpr hl)
  -- `U` is spanned by eigenvectors: the restriction is diagonalisable.
  have spanU : Submodule.span K (E ∩ U) = U := by
    refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) ?_
    have := Submodule.inf_iSup_genEigenspace (f := (T : End K V)) (p := U) hU 1
    have hsup : U ⊓ ⨆ l, End.eigenspace (T : End K V) l =
        ⨆ l, U ⊓ End.eigenspace (T : End K V) l := this
    rw [eigenspaces, inf_top_eq] at hsup
    conv_lhs => rw [hsup]
    refine iSup_le fun l v hv => Submodule.subset_span ⟨⟨l, ?_⟩, hv.1⟩
    exact End.mem_eigenspace_iff.mp hv.2
  obtain ⟨s, hsE, -, hs, ls⟩ := exists_linearIndepOn_extension (K := K) (v := (id : V → V))
    (linearIndepOn_empty K id) (Set.empty_subset (E ∩ U))
  obtain ⟨t, htE, hst, ht, lt⟩ := exists_linearIndepOn_extension (K := K) (v := (id : V → V))
    ls (hsE.trans Set.inter_subset_left)
  simp only [Set.image_id] at hs ht
  have sU : Submodule.span K s = U :=
    le_antisymm (Submodule.span_le.mpr fun x hx => (hsE hx).2)
      (spanU ▸ Submodule.span_le.mpr hs)
  have tV : Submodule.span K t = ⊤ := top_le_iff.mp (spanE ▸ Submodule.span_le.mpr ht)
  refine ⟨Submodule.span K (t \ s), ?_, ?_, ?_⟩
  · have : Submodule.span K (t \ s) ≤ (Submodule.span K (t \ s)).comap T := by
      refine Submodule.span_le.mpr fun x hx => ?_
      obtain ⟨l, hl⟩ := htE hx.1
      change T x ∈ Submodule.span K (t \ s)
      rw [hl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    exact this
  · rw [← sU]
    have := (linearIndepOn_id_union_iff (R := K) (s := s) (t := t \ s) Set.disjoint_sdiff_right).mp
      (by rwa [Set.union_sdiff_cancel hst])
    exact this.2.2
  · rw [codisjoint_iff, ← sU, ← Submodule.span_union, Set.union_sdiff_cancel hst, tV]

/-- lin.invariant.false-complement.witness, with the true statement about bases of eigenvectors. -/
theorem false_complement (K : Type*) [Field K] :
    ((∀ x y : K, shear K (x, y) = (x + y, y)) ∧ (∀ p, p ∈ horizontal K ↔ ∃ x : K, p = (x, 0)) ∧
      Invariant (shear K) (horizontal K) ∧
      ∀ W, IsCompl (horizontal K) W →
        (∃ w : K × K, w.2 ≠ 0 ∧ W = Submodule.span K {w}) ∧ ¬ Invariant (shear K) W) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ι : Type*)
      (T : V →ₗ[K] V) (b : Basis ι K V), (∀ i, ∃ l : K, T (b i) = l • b i) →
      ∀ U, Invariant T U → ∃ W, Invariant T W ∧ IsCompl U W := by
  refine ⟨⟨fun _ _ => rfl, fun p => ?_, fun p hp => hp, fun W h => ?_⟩,
    fun V _ _ _ ι T b hb U hU => invariant_complement T b hb U hU⟩
  · rw [mem_horizontal]
    exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · obtain ⟨w, w2, rfl⟩ := complement_line W h
    refine ⟨⟨w, w2, rfl⟩, fun inv => w2 ?_⟩
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp (inv w (Submodule.mem_span_singleton_self w))
    have second : l * w.2 = w.2 := congrArg Prod.snd hl
    have first : l * w.1 = w.1 + w.2 := congrArg Prod.fst hl
    have one : l = 1 := mul_right_cancel₀ w2 (second.trans (one_mul _).symm)
    rw [one, one_mul] at first
    exact left_eq_add.mp first

end FalseComplement

end Arche.Lessons.First.L2Invariant.Basics
