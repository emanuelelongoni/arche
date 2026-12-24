import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic

/-!
# The trace form of a simple extension

Steps 1 and 2 of `ring.differentials.unramified.proof` and the determinant of step 4. Here
`f` is monic over the domain `A`, irreducible and separable over the field of fractions `K`,
`L = K(θ)` with `f(θ) = 0`, and `B = A[θ]`.
-/

namespace Arche.Lessons.Differentials.UnramifiedTrace
open Polynomial IntermediateField Module Matrix

/-! ### Two lemmas on polynomials and matrices -/

/-- Lagrange's formula, compared at the coefficient of `x ^ (n - 1)`. -/
lemma lagrange {E : Type*} [Field E] {n : ℕ} (v : Fin n → E) (hv : Function.Injective v)
    (i : ℕ) (hi : i < n) :
    ∑ j, v j ^ i / (derivative (Lagrange.nodal Finset.univ v)).eval (v j) =
      if i = n - 1 then 1 else 0 := by
  classical
  let N (j : Fin n) : E[X] := Lagrange.nodal (Finset.univ.erase j) v
  have hN (j : Fin n) : (derivative (Lagrange.nodal Finset.univ v)).eval (v j) = (N j).eval (v j) :=
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j)
  have hne (j : Fin n) : (N j).eval (v j) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun k hk h => (Finset.ne_of_mem_erase hk) (hv h.symm)
  have hcard (j : Fin n) : (Finset.univ.erase j).card = n - 1 := by simp
  -- both sides have degree less than `n` and the same value at each root
  have key : ∑ j, C (v j ^ i / (N j).eval (v j)) * N j = X ^ i := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) (v := v)
      hv.injOn ?_ ?_ ?_
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (by rw [bot_lt_iff_ne_bot]; simp)]
      intro j _
      refine lt_of_le_of_lt (b := (N j).degree)
        (by rw [← smul_eq_C_mul]; exact degree_smul_le _ _) ?_
      rw [Lagrange.degree_nodal, hcard]
      have := j.pos
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : n - 1 < n)
    · rw [degree_X_pow]; simpa using hi
    · intro k _
      rw [eval_finsetSum, Finset.sum_eq_single k]
      · rw [eval_mul, eval_C, div_mul_cancel₀ _ (hne k)]; simp
      · intro j _ hjk
        rw [eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
          mul_zero]
      · simp
  have hc := congrArg (fun p : E[X] => p.coeff (n - 1)) key
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
  have h1 (j : Fin n) : (N j).coeff (n - 1) = 1 := by
    have := (Lagrange.nodal_monic (s := Finset.univ.erase j) (v := v)).coeff_natDegree
    rwa [Lagrange.natDegree_nodal, hcard] at this
  simp only [h1, mul_one] at hc
  simp only [hN]
  rw [hc]
  simp only [eq_comm]

/-- A matrix with `0` before and `1` on the diagonal from the right corner. The determinant is
expanded along the first row. -/
lemma det_corner {R : Type*} [CommRing R] : ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) R),
    (∀ i j : Fin n, (i : ℕ) + j < n - 1 → T i j = 0) →
    (∀ i j : Fin n, (i : ℕ) + j = n - 1 → T i j = 1) → T.det = (-1) ^ (n * (n - 1) / 2)
  | 0, T, _, _ => by simp
  | n + 1, T, h0, h1 => by
    rw [det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
    · rw [h1 0 (Fin.last n) (by simp), det_corner n _ ?_ ?_]
      · have hn : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
          rw [Nat.triangle_succ, add_comm]
        rw [hn, pow_add]; simp
      · intro i j hij
        refine h0 _ _ ?_
        simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]; omega
      · intro i j hij
        refine h1 _ _ ?_
        have := i.pos
        simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]; omega
    · intro j _ hj
      have : (j : ℕ) < n := by
        have := j.2
        have : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
        omega
      rw [h0 0 j (by simpa using this)]; ring
    · simp

/-! ### The setting -/

variable {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- The data of the statement. -/
structure Setting (K : Type*) [Field K] [Algebra A K] [Algebra K L] (f : A[X]) (θ : L) : Prop where
  monic : f.Monic
  irreducible : Irreducible (f.map (algebraMap A K))
  separable : (f.map (algebraMap A K)).Separable
  root : aeval θ f = 0
  top : K⟮θ⟯ = ⊤

namespace Setting
variable {f : A[X]} {θ : L} (S : Setting K f θ)
include S

omit [IsDomain A] [IsFractionRing A K] in
lemma root_K : aeval θ (f.map (algebraMap A K)) = 0 := by
  rw [aeval_map_algebraMap]; exact S.root

omit [IsDomain A] [IsFractionRing A K] in
lemma minpoly_eq : minpoly K θ = f.map (algebraMap A K) :=
  (minpoly.eq_of_irreducible_of_monic S.irreducible S.root_K (S.monic.map _)).symm

omit [IsDomain A] [IsFractionRing A K] in
lemma integral : IsIntegral K θ := ⟨_, S.monic.map _, S.root_K⟩

omit [IsDomain A] [IsFractionRing A K] [IsScalarTower A K L] in
lemma pos : 0 < f.natDegree := by
  have := S.irreducible.natDegree_pos
  rwa [S.monic.natDegree_map] at this

omit [IsDomain A] [IsFractionRing A K] in
/-- `f'(θ) ≠ 0`. -/
lemma deriv_ne : aeval θ (derivative f) ≠ 0 := by
  have := S.separable.aeval_derivative_ne_zero S.root_K
  rwa [derivative_map, aeval_map_algebraMap] at this

omit [IsDomain A] [IsFractionRing A K] in
/-- The powers `1, θ, …, θ ^ (n - 1)` are a basis of `L` over `K`, and `θ` can be sent to each
root of `f`. -/
lemma exists_powerBasis : ∃ pb : PowerBasis K L, pb.gen = θ ∧ pb.dim = f.natDegree := by
  let pb := (adjoin.powerBasis S.integral).map ((IntermediateField.equivOfEq S.top).trans topEquiv)
  refine ⟨pb, ?_, ?_⟩
  · simp [pb]
  · simp [pb, S.minpoly_eq, S.monic.natDegree_map]

omit [IsDomain A] [IsFractionRing A K] in
lemma exists_basis : ∃ b : Basis (Fin f.natDegree) K L, ∀ i, b i = θ ^ (i : ℕ) := by
  obtain ⟨pb, hg, hd⟩ := S.exists_powerBasis
  exact ⟨pb.basis.reindex (finCongr hd), fun i => by simp [hg]⟩

omit [IsDomain A] [IsFractionRing A K] in
lemma exists_hom {E : Type*} [Field E] [Algebra K E] {t : E}
    (ht : aeval t (f.map (algebraMap A K)) = 0) : ∃ σ : L →ₐ[K] E, σ θ = t := by
  obtain ⟨pb, hg, -⟩ := S.exists_powerBasis
  refine ⟨pb.lift t (by rw [hg, S.minpoly_eq]; exact ht), ?_⟩
  exact (congrArg _ hg.symm).trans (pb.lift_gen _ _)

omit [IsDomain A] [IsFractionRing A K] in
/-- The Vandermonde matrix of the roots diagonalises the multiplication by each `y`: the trace
of `y` is the sum of its images. -/
lemma trace_eq_sum {E : Type*} [Field E] [Algebra K E] (v : Fin f.natDegree → E)
    (hv : Function.Injective v) (σ : Fin f.natDegree → L →ₐ[K] E) (hσ : ∀ j, σ j θ = v j) (y : L) :
    algebraMap K E (Algebra.trace K L y) = ∑ j, σ j y := by
  obtain ⟨b, hb⟩ := S.exists_basis
  let M : Matrix (Fin f.natDegree) (Fin f.natDegree) E :=
    (Algebra.leftMulMatrix b y).map (algebraMap K E)
  let V := vandermonde v
  have hV : IsUnit V.det := (det_vandermonde_ne_zero_iff.mpr hv).isUnit
  have eq : V * M = diagonal (fun j => σ j y) * V := by
    ext j k
    rw [diagonal_mul, Matrix.mul_apply]
    have h1 : y * θ ^ (k : ℕ) = ∑ i, b.repr (y * b k) i • θ ^ (i : ℕ) := by
      conv_lhs => rw [← hb k, ← b.sum_repr (y * b k)]
      simp only [hb]
    have h2 := congrArg (σ j) h1
    rw [map_mul, map_pow, hσ, map_sum] at h2
    simp only [V, vandermonde_apply]
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_pow, hσ, Algebra.smul_def, mul_comm]
    simp [M, Algebra.leftMulMatrix_eq_repr_mul]
  have hM : M = V⁻¹ * (diagonal (fun j => σ j y) * V) := by
    rw [← eq, ← Matrix.mul_assoc, nonsing_inv_mul _ hV, Matrix.one_mul]
  have htr : algebraMap K E (Algebra.trace K L y) = M.trace := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, map_sum]; rfl
  rw [htr, hM, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.mul_one,
    trace_diagonal]

omit [IsDomain A] [IsFractionRing A K] in
/-- Step 1. -/
theorem step1 (i : ℕ) (hi : i < f.natDegree) :
    Algebra.trace K L (θ ^ i / aeval θ (derivative f)) = if i = f.natDegree - 1 then 1 else 0 := by
  classical
  let g := f.map (algebraMap A K)
  let E := g.SplittingField
  let P : E[X] := g.map (algebraMap K E)
  have hP : P.Splits := SplittingField.splits g
  have hPm : P.Monic := (S.monic.map _).map _
  have hPd : P.natDegree = f.natDegree := by
    rw [(S.monic.map _).natDegree_map, S.monic.natDegree_map]
  have hnd : P.roots.Nodup := nodup_roots S.separable.map
  have hc : P.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hPd, hP.natDegree_eq_card_roots]
  let e := (Finset.equivFinOfCardEq hc).symm
  let v : Fin f.natDegree → E := fun j => e j
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hnod : P = Lagrange.nodal Finset.univ v := by
    rw [Lagrange.nodal_eq, e.prod_comp fun a : P.roots.toFinset => (X - C (a : E)),
      Finset.prod_coe_sort P.roots.toFinset fun a => (X - C a)]
    conv_lhs => rw [hP.eq_prod_roots_of_monic hPm]
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp ha), pow_one]
  have hroot (j) : aeval (v j) g = 0 := by
    have := (mem_roots hPm.ne_zero).mp (Multiset.mem_toFinset.mp (e j).2)
    rwa [IsRoot, eval_map_algebraMap] at this
  choose σ hσ using fun j => S.exists_hom (hroot j)
  refine (algebraMap K E).injective ?_
  rw [S.trace_eq_sum v hv σ hσ, apply_ite (algebraMap K E), map_one, map_zero,
    ← lagrange v hv i hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_div₀, map_pow, hσ, ← hnod]
  congr 1
  rw [← aeval_map_algebraMap K θ, ← aeval_algHom_apply, hσ, derivative_map, eval_map_algebraMap,
    derivative_map]

/-! ### Step 2 -/

omit [IsDomain A] [IsFractionRing A K] [IsScalarTower A K L] in
/-- The elements of `B = A[θ]` are the combinations of `1, …, θ ^ (n - 1)`. -/
lemma mem_iff (z : L) : z ∈ Algebra.adjoin A {θ} ↔
    ∃ c : Fin f.natDegree → A, z = ∑ i, algebraMap A L (c i) * θ ^ (i : ℕ) := by
  constructor
  · intro hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨g, rfl⟩ := hz
    change ∃ c : Fin f.natDegree → A, aeval θ g = _
    have h1 : aeval θ g = aeval θ (g %ₘ f) := by
      conv_lhs => rw [← modByMonic_add_div g f]
      rw [map_add, map_mul, S.root, zero_mul, add_zero]
    have hd : (g %ₘ f).natDegree < f.natDegree :=
      natDegree_modByMonic_lt _ S.monic fun h => by simpa [h] using S.pos
    refine ⟨fun i => (g %ₘ f).coeff i, ?_⟩
    rw [h1, aeval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range
      (fun i => (g %ₘ f).coeff i • θ ^ i)]
    simp only [Algebra.smul_def]
  · rintro ⟨c, rfl⟩
    exact sum_mem fun i _ => mul_mem (algebraMap_mem _ _)
      (pow_mem (Algebra.subset_adjoin rfl) _)

omit [IsDomain A] [IsFractionRing A K] in
/-- For `b ∈ B` the trace of `b / f'(θ)` lies in `A`. -/
lemma trace_div_mem {b : L} (hb : b ∈ Algebra.adjoin A {θ}) :
    ∃ a : A, algebraMap A K a = Algebra.trace K L (b / aeval θ (derivative f)) := by
  obtain ⟨c, rfl⟩ := S.mem_iff b |>.mp hb
  refine ⟨∑ i, c i * if (i : ℕ) = f.natDegree - 1 then 1 else 0, ?_⟩
  rw [Finset.sum_div, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def, map_smul,
    S.step1 _ i.2, smul_eq_mul, map_mul]
  split_ifs <;> simp

omit [IsFractionRing A K] [IsDomain A] in
/-- The matrix `T` has entries in `A`, and its determinant is `(-1) ^ (n (n - 1) / 2)`. -/
lemma exists_T [FaithfulSMul A K] : ∃ T : Matrix (Fin f.natDegree) (Fin f.natDegree) A,
    (∀ i j, algebraMap A K (T i j) =
      Algebra.trace K L (θ ^ ((i : ℕ) + j) / aeval θ (derivative f))) ∧
    T.det = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) := by
  have hmem (m : ℕ) : θ ^ m ∈ Algebra.adjoin A {θ} := pow_mem (Algebra.subset_adjoin rfl) _
  choose T hT using fun i j : Fin f.natDegree => S.trace_div_mem (hmem ((i : ℕ) + j))
  have inj := FaithfulSMul.algebraMap_injective A K
  refine ⟨T, hT, det_corner _ T (fun i j h => inj ?_) (fun i j h => inj ?_)⟩
  · rw [hT, S.step1 _ (by omega), ite_eq_right (by omega), map_zero]
  · rw [hT, S.step1 _ (by have := i.pos; omega), ite_eq_left h, map_one]

omit [IsDomain A] in
/-- Step 2, the dual of the trace form. -/
theorem dual_iff (z : L) :
    (∀ b ∈ Algebra.adjoin A {θ}, ∃ a : A, algebraMap A K a = Algebra.trace K L (z * b)) ↔
      ∃ b ∈ Algebra.adjoin A {θ}, z = 1 / aeval θ (derivative f) * b := by
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr
    (IsFractionRing.injective A K)
  constructor
  · intro h
    obtain ⟨T, hT, hdet⟩ := S.exists_T
    obtain ⟨b, hb⟩ := S.exists_basis
    -- the coordinates `y` of `f'(θ) z`
    let y := b.repr (aeval θ (derivative f) * z)
    have hz : z = 1 / aeval θ (derivative f) * ∑ j, algebraMap K L (y j) * θ ^ (j : ℕ) := by
      have : ∑ j, algebraMap K L (y j) * θ ^ (j : ℕ) = aeval θ (derivative f) * z := by
        rw [← b.sum_repr (aeval θ (derivative f) * z)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hb, Algebra.smul_def]
      rw [this]; field_simp [S.deriv_ne]
    choose c hc using fun i : Fin f.natDegree =>
      h (θ ^ (i : ℕ)) (pow_mem (Algebra.subset_adjoin rfl) _)
    have hTy : (T.map (algebraMap A K)) *ᵥ y = algebraMap A K ∘ c := by
      ext i
      change ∑ j, (T.map (algebraMap A K)) i j * y j = _
      rw [Function.comp_apply, hc, hz, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.map_apply, hT, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, pow_add]
      congr 1; ring
    have hu : IsUnit T.det := by rw [hdet]; exact (isUnit_one.neg).pow _
    have hy : algebraMap A K ∘ (T⁻¹ *ᵥ c) = y := by
      have h1 : (T⁻¹.map (algebraMap A K)) * (T.map (algebraMap A K)) = 1 := by
        rw [← Matrix.map_mul, nonsing_inv_mul _ hu]; simp
      rw [← Matrix.one_mulVec y, ← h1, ← Matrix.mulVec_mulVec, hTy]
      ext i; simp [RingHom.map_mulVec]
    refine ⟨_, (S.mem_iff _).mpr ⟨T⁻¹ *ᵥ c, rfl⟩, ?_⟩
    conv_lhs => rw [hz, ← hy]
    simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply]
  · rintro ⟨b, hb, rfl⟩ b' hb'
    obtain ⟨a, ha⟩ := S.trace_div_mem (mul_mem hb hb')
    exact ⟨a, by rw [ha]; congr 1; ring⟩

omit [IsDomain A] in
/-- Step 2, the different. -/
theorem different_iff (z : L) :
    (∀ y : L, (∀ b ∈ Algebra.adjoin A {θ}, ∃ a : A, algebraMap A K a = Algebra.trace K L (y * b)) →
      z * y ∈ Algebra.adjoin A {θ}) ↔
      ∃ b ∈ Algebra.adjoin A {θ}, z = aeval θ (derivative f) * b := by
  have hd := S.deriv_ne
  constructor
  · intro h
    refine ⟨_, h (1 / aeval θ (derivative f) * 1) ((S.dual_iff _).mpr ⟨1, one_mem _, rfl⟩), ?_⟩
    field_simp
  · rintro ⟨b, hb, rfl⟩ y hy
    obtain ⟨b', hb', rfl⟩ := (S.dual_iff y).mp hy
    have : aeval θ (derivative f) * b * (1 / aeval θ (derivative f) * b') = b * b' := by
      field_simp
    rw [this]; exact mul_mem hb hb'

omit [IsDomain A] in
/-- Step 4, the determinant: `(tr θ ^ (i + j)) = G T`, and `det G = N(f'(θ))`. -/
theorem discriminant :
    (Matrix.of fun i j : Fin f.natDegree => Algebra.trace K L (θ ^ ((i : ℕ) + j))).det =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        Algebra.norm K (aeval θ (derivative f)) := by
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr
    (IsFractionRing.injective A K)
  obtain ⟨T, hT, hdet⟩ := S.exists_T
  obtain ⟨b, hb⟩ := S.exists_basis
  let G := (Algebra.leftMulMatrix b (aeval θ (derivative f)))ᵀ
  have hG (i : Fin f.natDegree) :
      aeval θ (derivative f) * θ ^ (i : ℕ) = ∑ k, G i k • θ ^ (k : ℕ) := by
    conv_lhs => rw [← hb i, ← b.sum_repr (aeval θ (derivative f) * b i)]
    simp [G, Algebra.leftMulMatrix_eq_repr_mul, hb]
  have eq : (Matrix.of fun i j : Fin f.natDegree => Algebra.trace K L (θ ^ ((i : ℕ) + j))) =
      G * T.map (algebraMap A K) := by
    ext i j
    have h1 : θ ^ ((i : ℕ) + j) =
        ∑ k, G i k • (θ ^ ((k : ℕ) + j) / aeval θ (derivative f)) := by
      have : θ ^ ((i : ℕ) + j) = aeval θ (derivative f) * θ ^ (i : ℕ) *
          (θ ^ (j : ℕ) / aeval θ (derivative f)) := by
        rw [pow_add]; field_simp [S.deriv_ne]
      rw [this, hG, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc]; congr 1; ring
    rw [Matrix.of_apply, h1, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Matrix.map_apply, hT, smul_eq_mul]
  have hd : (T.map (algebraMap A K)).det = algebraMap A K T.det := (RingHom.map_det _ _).symm
  rw [eq, det_mul, det_transpose, ← Algebra.norm_eq_matrix_det, hd, hdet, mul_comm]
  simp

end Setting
end Arche.Lessons.Differentials.UnramifiedTrace
