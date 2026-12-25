import Arche.Lessons.TowerBasis
import Arche.Lessons.CharPoly.Companion
import Mathlib.Tactic

/-! An element of a finite extension as a matrix over the small field. Over `K(a)` the space
falls apart into equal blocks, and on each block multiplication by `a` is a companion matrix. -/

noncomputable section
namespace Arche.Lessons.First.W7Extensions.Multiplication

open Polynomial Module Matrix IntermediateField

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]

/-- The matrix `M_a` of the map `x ↦ a x` in the basis `b`. -/
def mat (b : Basis ι K L) (a : L) : Matrix ι ι K :=
  LinearMap.toMatrix b b (LinearMap.mulLeft K a)

/-- Step 1. The matrices add and multiply like the elements, and only `0` has the matrix `0`. -/
theorem step1 (b : Basis ι K L) :
    (∀ x y, mat b (x + y) = mat b x + mat b y) ∧ (∀ x y, mat b (x * y) = mat b x * mat b y) ∧
    (∀ c : K, mat b (algebraMap K L c) = c • (1 : Matrix ι ι K)) ∧ ∀ x, mat b x = 0 → x = 0 := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun c => ?_, fun x hx => ?_⟩
  · have : LinearMap.mulLeft K (x + y) = LinearMap.mulLeft K x + LinearMap.mulLeft K y :=
      LinearMap.ext fun z => add_mul x y z
    rw [mat, this, map_add]; rfl
  · have : LinearMap.mulLeft K (x * y) = LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y :=
      LinearMap.ext fun z => mul_assoc x y z
    rw [mat, this, LinearMap.toMatrix_comp b b b]; rfl
  · have : LinearMap.mulLeft K (algebraMap K L c) = c • LinearMap.id :=
      LinearMap.ext fun z => (Algebra.smul_def c z).symm
    rw [mat, this, map_smul, LinearMap.toMatrix_id]
  · have zero : LinearMap.mulLeft K x = 0 := (LinearMap.toMatrix b b).map_eq_zero_iff.mp hx
    simpa using congrArg (fun f : L →ₗ[K] L => f 1) zero

/-- The map `a ↦ M_a` as a homomorphism of algebras. -/
def hom (b : Basis ι K L) : L →ₐ[K] Matrix ι ι K :=
  AlgHom.ofLinearMap
    { toFun := mat b
      map_add' := (step1 b).1
      map_smul' := fun c x => by
        rw [Algebra.smul_def, (step1 b).2.1, (step1 b).2.2.1, smul_mul_assoc, one_mul]; rfl }
    (by simpa using (step1 b).2.2.1 1) (step1 b).2.1

theorem hom_injective (b : Basis ι K L) : Function.Injective (hom b) :=
  (injective_iff_map_eq_zero _).mpr (step1 b).2.2.2

/-- Step 2, first half. `f(M_a) = M_{f(a)}`, so `f(M_a) = 0` exactly if `f(a) = 0`. -/
theorem step2 (b : Basis ι K L) (a : L) (f : K[X]) :
    aeval (mat b a) f = mat b (aeval a f) ∧ (aeval (mat b a) f = 0 ↔ aeval a f = 0) := by
  have h : aeval (mat b a) f = mat b (aeval a f) := aeval_algHom_apply (hom b) a f
  refine ⟨h, ?_⟩
  rw [h]
  exact ⟨(step1 b).2.2.2 _, fun h0 => by rw [h0]; exact map_zero (hom b)⟩

/-- Step 2, second half. Both minimal polynomials are the monic polynomial of least degree
in the same set. -/
theorem same_minpoly (b : Basis ι K L) (a : L) : minpoly K (mat b a) = minpoly K a := by
  have : FiniteDimensional K L := b.finiteDimensional_of_finite
  have ia : IsIntegral K a := IsIntegral.of_finite K a
  refine (minpoly.unique K (mat b a) (minpoly.monic ia)
    ((step2 b a _).2.mpr (minpoly.aeval K a)) fun q mq hq => ?_).symm
  exact minpoly.min K a mq ((step2 b a q).2.mp hq)

/-- The determinant of `t I` minus a matrix of equal diagonal blocks is the product of the
determinants of the blocks. -/
theorem charpoly_blocks {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (A : Matrix J J K) :
    (blockDiagonal fun _ : I => A).charpoly = A.charpoly ^ Fintype.card I := by
  have e : (blockDiagonal fun _ : I => A).charmatrix = blockDiagonal fun _ : I => A.charmatrix := by
    apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    by_cases hk : k = l <;> by_cases hi : i = j <;>
      simp [blockDiagonal_apply, hk, hi]
  rw [charpoly, e, det_blockDiagonal, Finset.prod_const, Finset.card_univ]; rfl

/-- The matrices of one map in two bases have the same characteristic polynomial, by the
theorem on `A B` and `B A`. -/
theorem charpoly_basis (b b' : Basis ι K L) (a : L) :
    (mat b a).charpoly = (mat b' a).charpoly := by
  let S := b.toMatrix b'
  let T := b'.toMatrix b
  have h : mat b a = S * (mat b' a * T) := by
    rw [← Matrix.mul_assoc]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b' _).symm
  have inv : T * S = 1 := by simp [T, S, Basis.toMatrix_mul_toMatrix]
  rw [h, charpoly_mul_comm, Matrix.mul_assoc, inv, Matrix.mul_one]

section Blocks
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The basis of the products `a ^ i * b_j` of `L` over `K`, from the powers of `a` and a
basis of `L` over `K(a)`. -/
def products {a : L} (p : Basis (Fin (n + 1)) K K⟮a⟯) (q : Basis I K⟮a⟯ L) :
    Basis (Fin (n + 1) × I) K L :=
  (TowerBasis.key q p).reindex (Equiv.prodComm _ _)

/-- In this basis the matrix consists of equal diagonal blocks, each the companion matrix
of the minimal polynomial `m`. -/
theorem blocks {a : L} (ia : IsIntegral K a) (hd : (minpoly K a).natDegree = n + 1)
    (p : Basis (Fin (n + 1)) K K⟮a⟯) (hp : ∀ i, (p i : L) = a ^ i.val) (q : Basis I K⟮a⟯ L) :
    mat (products p q) a =
      blockDiagonal fun _ : I => CharPoly.Companion.shift n (minpoly K a) := by
  have value (i : Fin (n + 1)) (j : I) : products p q (i, j) = a ^ i.val * q j := by
    simp only [products, Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, TowerBasis.key_apply]
    rw [IntermediateField.smul_def, hp, smul_eq_mul]
  -- the columns of the block matrix are the images of the basis
  have image (i : Fin (n + 1)) (j : I) : a * products p q (i, j) =
      ∑ k, CharPoly.Companion.shift n (minpoly K a) k i • products p q (k, j) := by
    simp only [value]
    rw [← mul_assoc, ← pow_succ']
    induction i using Fin.lastCases with
    | cast i =>
      rw [Finset.sum_eq_single i.succ]
      · simp [CharPoly.Companion.shift]
      · intro k _ hk
        simp [CharPoly.Companion.shift, hk]
      · simp
    | last =>
      have root := minpoly.aeval K a
      have lead : (minpoly K a).coeff (n + 1) = 1 := by
        rw [← hd]; exact minpoly.monic ia
      rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, lead, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun k => (minpoly K a).coeff k • a ^ k)] at root
      rw [Fin.val_last, eq_neg_of_add_eq_zero_right root, neg_mul, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp [CharPoly.Companion.shift]
  apply Matrix.ext
  rintro ⟨k, l⟩ ⟨i, j⟩
  rw [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, image, map_sum, sum_apply]
  simp only [map_smul, smul_apply, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
    smul_eq_mul, blockDiagonal_apply]
  by_cases h : l = j
  · simp [h]
  · simp [h]

end Blocks

/-- Step 3. The characteristic polynomial of `M_a` is `m ^ r` with `n = d r`. -/
theorem step3 (b : Basis ι K L) (a : L) :
    ∃ r, finrank K L = (minpoly K a).natDegree * r ∧ (mat b a).charpoly = minpoly K a ^ r := by
  have : FiniteDimensional K L := b.finiteDimensional_of_finite
  have ia : IsIntegral K a := IsIntegral.of_finite K a
  obtain ⟨n, hd⟩ : ∃ n, (minpoly K a).natDegree = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos ia).ne'
  let q := finBasis K⟮a⟯ L
  let p : Basis (Fin (n + 1)) K K⟮a⟯ := (adjoin.powerBasis ia).basis.reindex (finCongr hd)
  have hp (i) : (p i : L) = a ^ i.val := by
    simp [p, PowerBasis.coe_basis, adjoin.powerBasis_gen]
    rfl
  let B := products p q
  let e : Fin (n + 1) × Fin (finrank K⟮a⟯ L) ≃ ι := B.indexEquiv b
  have moved : mat (B.reindex e) a = Matrix.reindex e e (mat B a) := by
    apply Matrix.ext
    intro i j
    simp only [mat, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  refine ⟨finrank K⟮a⟯ L, ?_, ?_⟩
  · rw [finrank_eq_card_basis B, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd]
  · rw [charpoly_basis b (B.reindex e), moved, charpoly_reindex, blocks ia hd p hp q,
      charpoly_blocks, (CharPoly.Companion.companion _ (minpoly.monic ia) hd).1, Fintype.card_fin]

/-- fld.extensions.multiplication.proof -/
theorem multiplication (b : Basis ι K L) :
    -- (a)
    ((∀ x y, mat b (x + y) = mat b x + mat b y) ∧ (∀ x y, mat b (x * y) = mat b x * mat b y) ∧
      (∀ c : K, mat b (algebraMap K L c) = c • (1 : Matrix ι ι K)) ∧ (∀ x, mat b x = 0 → x = 0) ∧
      ∃ (S : Subring (Matrix ι ι K)) (e : L ≃+* S), ∀ x, (e x : Matrix ι ι K) = mat b x) ∧
    -- (b)
    (∀ a, minpoly K (mat b a) = minpoly K a) ∧
    -- (c)
    ∀ a, (minpoly K a).natDegree ∣ finrank K L ∧
      (mat b a).charpoly = minpoly K a ^ (finrank K L / (minpoly K a).natDegree) := by
  obtain ⟨h1, h2, h3, h4⟩ := step1 b
  refine ⟨⟨h1, h2, h3, h4, (hom b).toRingHom.range,
    RingEquiv.ofBijective (hom b).toRingHom.rangeRestrict
      ⟨fun x y h => hom_injective b (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩,
    fun _ => rfl⟩, same_minpoly b, fun a => ?_⟩
  have : FiniteDimensional K L := b.finiteDimensional_of_finite
  obtain ⟨r, hr, hc⟩ := step3 b a
  refine ⟨⟨r, hr⟩, ?_⟩
  rw [hc, hr, Nat.mul_div_cancel_left _ (minpoly.natDegree_pos (IsIntegral.of_finite K a))]

/-- The example of the statement: the matrix of `p + q i` in the basis `1, i`, and its
characteristic polynomial. -/
theorem complex (p q : ℝ) :
    mat Complex.basisOneI (p + q * Complex.I) = !![p, -q; q, p] ∧
    (mat Complex.basisOneI (p + q * Complex.I)).charpoly = X ^ 2 - C (2 * p) * X + C (p ^ 2 + q ^ 2) ∧
    (q ≠ 0 → minpoly ℝ (p + q * Complex.I : ℂ) = X ^ 2 - C (2 * p) * X + C (p ^ 2 + q ^ 2)) ∧
    (q = 0 → minpoly ℝ (p + q * Complex.I : ℂ) = X - C p ∧
      X ^ 2 - C (2 * p) * X + C (p ^ 2 + q ^ 2) = (X - C p) ^ 2) := by
  have hm : mat Complex.basisOneI (p + q * Complex.I) = !![p, -q; q, p] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mat, LinearMap.toMatrix_apply]
  have hc : (mat Complex.basisOneI (p + q * Complex.I)).charpoly =
      X ^ 2 - C (2 * p) * X + C (p ^ 2 + q ^ 2) := by
    rw [hm, charpoly_fin_two, trace_fin_two_of, det_fin_two_of]
    congr 2 <;> ring_nf
  refine ⟨hm, hc, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨dvd, h⟩ := (multiplication Complex.basisOneI).2.2 (p + q * Complex.I)
    rw [Complex.finrank_real_complex] at dvd h
    have two : (minpoly ℝ (p + q * Complex.I : ℂ)).natDegree = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h1 | h2
      · obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.mp h1
        exact absurd (by simpa using (congrArg Complex.im hx).symm) hq
      · exact h2
    rw [two, Nat.div_self two_pos, pow_one, hc] at h
    exact h.symm
  · subst hq
    refine ⟨by simpa using minpoly.eq_X_sub_C ℂ p, ?_⟩
    simp only [map_mul, map_add, map_pow, map_zero, C_ofNat]
    ring

end Arche.Lessons.First.W7Extensions.Multiplication
