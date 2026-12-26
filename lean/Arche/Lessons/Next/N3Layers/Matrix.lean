import Arche.Lessons.Next.N3Layers.SharedLinear
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Separable means diagonal in a larger field

Certifies `fld.layers.matrix.proof`, with the example in the statement. The matrix of the
multiplication by `a` on `K(a)` for the basis `b` is `Algebra.leftMulMatrix b (AdjoinSimple.gen K a)`.
-/

namespace Arche.Lessons.Next.N3Layers.Matrix

open Polynomial IntermediateField _root_.Matrix

universe u v w

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section MinimalPolynomial

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L}

/-- The matrix `g(A)` belongs to the multiplication by `g(a)`, so `g(A) = 0` exactly if
`g(a) = 0`. -/
theorem same_equations (b : Module.Basis ι K K⟮a⟯) (g : K[X]) :
    aeval (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)) g =
        Algebra.leftMulMatrix b (aeval (AdjoinSimple.gen K a) g) ∧
      (aeval (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)) g = 0 ↔ aeval a g = 0) := by
  have h := aeval_algHom_apply (Algebra.leftMulMatrix b) (AdjoinSimple.gen K a) g
  refine ⟨h, ?_⟩
  rw [h, map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b),
    ← map_eq_zero_iff (algebraMap K⟮a⟯ L) (algebraMap K⟮a⟯ L).injective, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

/-- The matrices `1, A, …, A^(n-1)` are linearly independent over `K`. -/
theorem independent (b : Module.Basis ι K K⟮a⟯) :
    LinearIndependent K fun i : Fin (minpoly K a).natDegree =>
      Algebra.leftMulMatrix b (AdjoinSimple.gen K a) ^ (i : ℕ) := by
  have h := linearIndependent_pow (K := K) (AdjoinSimple.gen K a)
  rw [minpoly_gen] at h
  have := h.map' (Algebra.leftMulMatrix b).toLinearMap
    (LinearMap.ker_eq_bot.mpr (Algebra.leftMulMatrix_injective b))
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, map_pow] using this

variable {Ω : Type w} [Field Ω] [Algebra K Ω]

omit [DecidableEq ι] in
/-- Matrices with entries in `K` that are independent over `K` are independent over `Ω`. -/
theorem independent_above {n : ℕ} {M : Fin n → Matrix ι ι K} (h : LinearIndependent K M) :
    LinearIndependent Ω fun i => (M i).map (algebraMap K Ω) := by
  -- write a matrix as a vector of its entries
  have h1 : LinearIndependent K fun i => fun p : ι × ι => M i p.1 p.2 :=
    h.map' (LinearEquiv.curry K K ι ι).symm.toLinearMap (LinearEquiv.ker _)
  have h2 := (linearIndependent_algebraMap_comp_iff (S := Ω)).mpr h1
  exact h2.map' (LinearEquiv.curry Ω Ω ι ι).toLinearMap (LinearEquiv.ker _)

/-- Step 1. Over every extension `Ω` of `K` the minimal polynomial of `A` is `f`. -/
theorem step1 (ha : IsIntegral K a) (b : Module.Basis ι K K⟮a⟯) :
    (minpoly K a).map (algebraMap K Ω) =
      minpoly Ω ((Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω)) := by
  set A := Algebra.leftMulMatrix b (AdjoinSimple.gen K a) with hA
  let φ : Matrix ι ι K →ₐ[K] Matrix ι ι Ω := (Algebra.ofId K Ω).mapMatrix
  have hφ (M : Matrix ι ι K) : φ M = M.map (algebraMap K Ω) := rfl
  refine minpoly.unique' _ _ ((minpoly.monic ha).map _) ?_ fun q hq => ?_
  · -- `f(A) = 0`
    rw [aeval_map_algebraMap, ← hφ, aeval_algHom_apply,
      ((same_equations b (minpoly K a)).2.mpr (minpoly.aeval K a)), map_zero]
  · -- no polynomial of smaller degree vanishes at `A`
    refine or_iff_not_imp_right.mpr fun h0 => ?_
    rw [not_not] at h0
    have hind := Fintype.linearIndependent_iff.mp (independent_above (Ω := Ω) (independent b))
      (fun i => q.coeff i)
    rw [degree_map, degree_eq_natDegree (minpoly.ne_zero ha)] at hq
    have hq' : q.natDegree < (minpoly K a).natDegree ∨ q = 0 := by
      by_cases h : q = 0
      · exact Or.inr h
      · exact Or.inl (by rwa [degree_eq_natDegree h, Nat.cast_lt] at hq)
    rcases hq' with hq' | hq'
    swap
    · exact hq'
    have sum0 : ∑ i : Fin (minpoly K a).natDegree, q.coeff i • (A ^ (i : ℕ)).map (algebraMap K Ω)
        = 0 := by
      rw [← h0, aeval_eq_sum_range' hq', Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hφ, ← hφ, map_pow]
    have co := hind sum0
    ext i
    rw [coeff_zero]
    by_cases hi : i < (minpoly K a).natDegree
    · exact co ⟨i, hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

end MinimalPolynomial

section Diagonal

/-! The cited statement `lin.operator.diagonalisable`, for matrices. -/

variable {Ω : Type w} [Field Ω]

/-- If `P⁻¹BP` is diagonal, a product of different factors `X - c` vanishes at `B`. -/
theorem vanishes [DecidableEq Ω] {B P : Matrix ι ι Ω} (hP : IsUnit P) {d : ι → Ω}
    (h : P⁻¹ * B * P = diagonal d) :
    aeval B (∏ c ∈ Finset.univ.image d, (X - C c)) = 0 := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have comm : B * P = P * diagonal d := by
    rw [← h, ← mul_assoc, ← mul_assoc, mul_nonsing_inv P hdet, one_mul]
  have all (q : Polynomial Ω) : aeval B q * P = P * aeval (diagonal d) q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      have hn : B ^ n * P = P * diagonal d ^ n :=
        ((show SemiconjBy P (diagonal d) B from comm.symm).pow_right n).symm
      rw [aeval_monomial, aeval_monomial, mul_assoc, hn, ← mul_assoc, ← mul_assoc,
        Algebra.commutes]
  have diag : aeval (diagonal d) (∏ c ∈ Finset.univ.image d, (X - C c)) = 0 := by
    have := aeval_algHom_apply (diagonalAlgHom (n := ι) (α := Ω) Ω) d
      (∏ c ∈ Finset.univ.image d, (X - C c))
    refine this.trans ?_
    have z : aeval d (∏ c ∈ Finset.univ.image d, (X - C c)) = 0 := by
      ext i
      rw [aeval_pi_apply]
      change aeval (d i) _ = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
    rw [z, map_zero]
  have h0 := all (∏ c ∈ Finset.univ.image d, (X - C c))
  rw [diag, mul_zero] at h0
  rw [← mul_one (aeval B _), ← mul_nonsing_inv P hdet, ← mul_assoc, h0, zero_mul]

/-- If a product of different factors `X - c` vanishes at `B`, interpolation writes each vector as a
sum of eigenvectors. So there is a basis of eigenvectors, and `P⁻¹BP` is diagonal. -/
theorem diagonal_of_vanishes {B : Matrix ι ι Ω} {s : Finset Ω}
    (h : aeval B (∏ c ∈ s, (X - C c)) = 0) :
    ∃ P : Matrix ι ι Ω, IsUnit P ∧ ∃ d : ι → Ω, P⁻¹ * B * P = diagonal d := by
  classical
  let E : Set (ι → Ω) := {x | ∃ c : Ω, B *ᵥ x = c • x}
  have spans : ⊤ ≤ Submodule.span Ω E := by
    intro x _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · -- the empty product: `1 = 0`
      rw [Finset.prod_empty, map_one] at h
      have : x = 0 := by rw [← one_mulVec x, h, zero_mulVec]
      rw [this]
      exact zero_mem _
    have one : ∑ c ∈ s, aeval B (Lagrange.basis s id c) = 1 := by
      rw [← map_sum, Lagrange.sum_basis Function.injective_id.injOn hs, map_one]
    rw [← one_mulVec x, ← one, sum_mulVec]
    refine Submodule.sum_mem _ fun c hc => Submodule.subset_span ⟨c, ?_⟩
    -- `(X - c) L_c` is a multiple of the product
    have hd : ∏ c ∈ s, (X - C c) ∣ (X - C c) * Lagrange.basis s id c := by
      refine Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy => pairwise_coprime_X_sub_C Function.injective_id hxy) fun e he => ?_
      rw [dvd_iff_isRoot, IsRoot, eval_mul]
      by_cases hec : e = c
      · rw [hec, eval_sub, eval_X, eval_C, sub_self, zero_mul]
      · rw [show eval e (Lagrange.basis s id c) = 0 from
          Lagrange.eval_basis_of_ne (v := id) (Ne.symm hec) he, mul_zero]
    obtain ⟨r, hr⟩ := hd
    have h0 : (B - algebraMap Ω _ c) * aeval B (Lagrange.basis s id c) = 0 := by
      have := congrArg (aeval B) hr
      rwa [map_mul, map_mul, h, zero_mul, map_sub, aeval_X, aeval_C] at this
    rw [sub_mul, sub_eq_zero, ← Algebra.smul_def] at h0
    rw [mulVec_mulVec, h0, smul_mulVec]
  let e₀ := Module.Basis.ofSpan spans
  let e : Module.Basis ι Ω (ι → Ω) := e₀.reindex (e₀.indexEquiv (Pi.basisFun Ω ι))
  have eig (i : ι) : ∃ c : Ω, B *ᵥ e i = c • e i := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset spans ⟨_, rfl⟩
  choose d hd using eig
  let P : Matrix ι ι Ω := (Pi.basisFun Ω ι).toMatrix e
  have hP : IsUnit P := by
    have := (Pi.basisFun Ω ι).invertibleToMatrix e
    exact isUnit_of_invertible P
  have entry (i j : ι) : P i j = e j i := by simp [P, Module.Basis.toMatrix_apply]
  refine ⟨P, hP, d, ?_⟩
  have comm : B * P = P * diagonal d := by
    ext i j
    rw [mul_diagonal, _root_.Matrix.mul_apply]
    simp only [entry]
    rw [mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← hd j]
    rfl
  rw [mul_assoc, comm, ← mul_assoc, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP), one_mul]

end Diagonal

section Main

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L}

/-- Step 2, first half: if `A` is diagonal over some extension `Ω`, then `f` divides a product of
different factors `X - c` over `Ω`. So `f` has no multiple root there, and it is separable. -/
theorem separable_of_diagonal (ha : IsIntegral K a) (b : Module.Basis ι K K⟮a⟯) (Ω : Type w)
    [Field Ω] [Algebra K Ω] (h : ∃ P : Matrix ι ι Ω, IsUnit P ∧ ∃ d : ι → Ω,
      P⁻¹ * (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω) * P =
        diagonal d) : IsSeparable K a := by
  classical
  obtain ⟨P, hP, d, hd⟩ := h
  have hdvd := minpoly.dvd Ω _ (vanishes hP hd)
  rw [← step1 ha b] at hdvd
  have hs : (∏ c ∈ Finset.univ.image d, (X - C c)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun x _ y _ hxy => hxy
  exact (separable_map (algebraMap K Ω)).mp (hs.of_dvd hdvd)

/-- Step 2, second half: if `a` is separable, `A` is diagonal over a splitting field of `f`. -/
theorem diagonal_of_separable (ha : IsIntegral K a) (b : Module.Basis ι K K⟮a⟯)
    (h : IsSeparable K a) (Ω : Type w) [Field Ω] [Algebra K Ω]
    (hΩ : ((minpoly K a).map (algebraMap K Ω)).Splits) :
    ∃ P : Matrix ι ι Ω, IsUnit P ∧ ∃ d : ι → Ω,
      P⁻¹ * (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω) * P =
        diagonal d := by
  classical
  have hsep : ((minpoly K a).map (algebraMap K Ω)).Separable := Separable.map h
  -- `f` is a product of different factors
  have hprod : (minpoly K a).map (algebraMap K Ω) =
      ∏ c ∈ ((minpoly K a).map (algebraMap K Ω)).roots.toFinset, (X - C c) := by
    conv_lhs => rw [hΩ.eq_prod_roots_of_monic ((minpoly.monic ha).map _)]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  refine diagonal_of_vanishes (s := ((minpoly K a).map (algebraMap K Ω)).roots.toFinset) ?_
  rw [← hprod, step1 ha b]
  exact minpoly.aeval _ _

/-- The example: over `𝔽₂(t)` let `a² = t`. In the basis `1, a` of `K(a)` the multiplication by `a`
has the matrix with the rows `(0, t)` and `(1, 0)`. -/
theorem example_basis {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {c : K}
    (hi : Irreducible (X ^ 2 - C c)) {a : L} (h2 : a ^ 2 = algebraMap K L c) :
    IsIntegral K a ∧ minpoly K a = X ^ 2 - C c ∧ ∃ b : Module.Basis (Fin 2) K K⟮a⟯,
      Algebra.leftMulMatrix b (AdjoinSimple.gen K a) = !![0, c; 1, 0] := by
  have hroot : aeval a (X ^ 2 - C c) = 0 := by simp [h2]
  have hm : (X ^ 2 - C c).Monic := monic_X_pow_sub_C c two_ne_zero
  have ha : IsIntegral K a := ⟨_, hm, hroot⟩
  have hmin : minpoly K a = X ^ 2 - C c :=
    (minpoly.eq_of_irreducible_of_monic hi hroot hm).symm
  have hdeg : (minpoly K (AdjoinSimple.gen K a)).natDegree = 2 := by
    rw [minpoly_gen, hmin, natDegree_X_pow_sub_C]
  have hfin : Module.finrank K K⟮a⟯ = 2 := by
    rw [adjoin.finrank ha, hmin, natDegree_X_pow_sub_C]
  have hind : LinearIndependent K ![1, AdjoinSimple.gen K a] := by
    have h := (linearIndependent_pow (K := K) (AdjoinSimple.gen K a)).comp (Fin.cast hdeg.symm)
      (Fin.cast_injective _)
    convert h using 1
    ext i
    fin_cases i <;> simp
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by rw [hfin, Fintype.card_fin])
  have b0 : b 0 = 1 := by simp [b]
  have b1 : b 1 = AdjoinSimple.gen K a := by simp [b]
  have h0 : AdjoinSimple.gen K a * b 0 = b 1 := by rw [b0, b1, mul_one]
  have h1 : AdjoinSimple.gen K a * b 1 = c • b 0 := by
    rw [b0, b1]
    apply (algebraMap K⟮a⟯ L).injective
    rw [map_mul, AdjoinSimple.algebraMap_gen, ← pow_two, h2, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨ha, hmin, b, ?_⟩
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change b.repr (AdjoinSimple.gen K a * b 0) i = _
    rw [h0, b.repr_self]
    fin_cases i <;> simp
  · change b.repr (AdjoinSimple.gen K a * b 1) i = _
    rw [h1, map_smul, b.repr_self]
    fin_cases i <;> simp

open SharedLinear in
/-- `fld.layers.matrix.proof`. Let `a` be algebraic over `K` and let `A` be the matrix of the
multiplication by `a` on `K(a)` for a basis `b`. First, over every extension `Ω` of `K` the minimal
polynomial of `A` is the minimal polynomial of `a` over `K`. Second, `a` is separable over `K` if
and only if there are an extension `Ω` and an invertible matrix `P` over `Ω` such that `P⁻¹AP` is
diagonal; for the direction from the matrix to `a` the field `Ω` may lie in any universe.
Third, the example: over `𝔽₂(t)` the polynomial `X² - t` is irreducible and the characteristic
polynomial of the matrix with the rows `(0, t)` and `(1, 0)`. This is the matrix of the
multiplication by a root of `X² - t` for a basis, there is such a root in some extension, and
the matrix is diagonal over no larger field. -/
theorem matrix :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} {L : Type v} [Field K] [Field L]
      [Algebra K L] {a : L}, IsAlgebraic K a → ∀ b : Module.Basis ι K K⟮a⟯,
      (∀ (Ω : Type w) [Field Ω] [Algebra K Ω],
        minpoly Ω ((Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω)) =
          (minpoly K a).map (algebraMap K Ω)) ∧
      (IsSeparable K a ↔ ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (P : Matrix ι ι Ω),
        IsUnit P ∧ ∃ d : ι → Ω,
          P⁻¹ * (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω) * P =
            diagonal d) ∧
      ((∃ (Ω : Type w) (_ : Field Ω) (_ : Algebra K Ω) (P : Matrix ι ι Ω),
        IsUnit P ∧ ∃ d : ι → Ω,
          P⁻¹ * (Algebra.leftMulMatrix b (AdjoinSimple.gen K a)).map (algebraMap K Ω) * P =
            diagonal d) → IsSeparable K a)) ∧
    (Irreducible (X ^ 2 - C t : (RatFunc (ZMod 2))[X]) ∧
      (!![0, t; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))).charpoly = X ^ 2 - C t ∧
      (∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc (ZMod 2)) L) (a : L),
        aeval a (X ^ 2 - C t : (RatFunc (ZMod 2))[X]) = 0) ∧
      (∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod 2)) L] (a : L),
        aeval a (X ^ 2 - C t : (RatFunc (ZMod 2))[X]) = 0 →
        ∃ b : Module.Basis (Fin 2) (RatFunc (ZMod 2)) (RatFunc (ZMod 2))⟮a⟯,
          Algebra.leftMulMatrix b (AdjoinSimple.gen (RatFunc (ZMod 2)) a) = !![0, t; 1, 0]) ∧
      ¬ ∃ (Ω : Type w) (_ : Field Ω) (_ : Algebra (RatFunc (ZMod 2)) Ω)
        (P : Matrix (Fin 2) (Fin 2) Ω), IsUnit P ∧ ∃ d : Fin 2 → Ω,
          P⁻¹ * (!![0, t; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))).map
            (algebraMap (RatFunc (ZMod 2)) Ω) * P = diagonal d) := by
  constructor
  · intro ι _ _ K L _ _ _ a ha b
    refine ⟨fun Ω _ _ => (step1 ha.isIntegral b).symm, ⟨fun h => ?_, ?_⟩, ?_⟩
    · -- a splitting field of `f`
      exact ⟨(minpoly K a).SplittingField, inferInstance, inferInstance,
        diagonal_of_separable ha.isIntegral b h _ (SplittingField.splits _)⟩
    · rintro ⟨Ω, _, _, h⟩
      exact separable_of_diagonal ha.isIntegral b Ω h
    · rintro ⟨Ω, _, _, h⟩
      exact separable_of_diagonal ha.isIntegral b Ω h
  have hi : Irreducible (X ^ 2 - C t : (RatFunc (ZMod 2))[X]) := irreducible_pow_sub (by norm_num)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2))) t) (n := 2) (by norm_num)
  refine ⟨hi, ?_, ⟨AlgebraicClosure (RatFunc (ZMod 2)), inferInstance, inferInstance, r, ?_⟩,
    fun L _ _ a ha => ?_, ?_⟩
  · rw [charpoly_fin_two]
    simp [trace_fin_two, det_fin_two, sub_eq_add_neg]
  · simp [hr]
  · exact (example_basis hi (by simpa [sub_eq_zero] using ha)).2.2
  · rintro ⟨Ω, _, _, h⟩
    obtain ⟨hint, hmin, b, hb⟩ := example_basis hi hr
    rw [← hb] at h
    have hs : (X ^ 2 - C t : (RatFunc (ZMod 2))[X]).Separable :=
      hmin ▸ separable_of_diagonal hint b Ω h
    -- but the derivative of `X² - t` is `0`
    refine (separable_iff_derivative_ne_zero hi).mp hs ?_
    have two : (2 : RatFunc (ZMod 2)) = 0 := by
      have : CharP (RatFunc (ZMod 2)) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
      exact_mod_cast CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
    rw [derivative_sub, derivative_X_pow, derivative_C]
    simp [two]

end Main

end Arche.Lessons.Next.N3Layers.Matrix
