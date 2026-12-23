import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! The model of ana.quantum.state that the files of this folder share.

A space of finite dimension with an orthonormal basis indexed by `ι` is `ι → ℂ`, with the inner product
`star v ⬝ᵥ w`, linear in `w`. Operators are matrices. The tensor product of `ι → ℂ` and `κ → ℂ` is
`ι × κ → ℂ`, and `S ⊗ T` is the Kronecker product `S ⊗ₖ T`. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace Arche.Lessons.Quantum.Shared

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- Operators on `ι → ℂ`. -/
abbrev Op (ι : Type*) := Matrix ι ι ℂ

/-- Unit vectors. -/
def IsUnitVec (v : ι → ℂ) : Prop := star v ⬝ᵥ v = 1

/-- Orthonormal families. -/
def Orthonormal [DecidableEq J] (e : J → ι → ℂ) : Prop :=
  ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0

/-- The operator `v v* : w ↦ ⟨v, w⟩ v`. -/
def ketbra (v : ι → ℂ) : Op ι := vecMulVec v (star v)

/-- A state: positive with trace 1. -/
structure IsState (ρ : Op ι) : Prop where
  pos : ρ.PosSemidef
  tr : ρ.trace = 1

/-- A measurement with the outcomes `J`. -/
structure IsMeasurement [DecidableEq ι] (E : J → Op ι) : Prop where
  pos : ∀ j, (E j).PosSemidef
  sum : ∑ j, E j = 1

/-- `tr (ρ A)`: the mean of an observable `A`, and the probability of an outcome with the operator `A`. -/
def mean (ρ A : Op ι) : ℂ := (ρ * A).trace

omit [Fintype ι] in
theorem ketbra_apply (v : ι → ℂ) (i j : ι) : ketbra v i j = v i * star (v j) := rfl

theorem ketbra_mulVec (v w : ι → ℂ) : ketbra v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [mulVec, dotProduct, ketbra_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem trace_ketbra (v : ι → ℂ) : (ketbra v).trace = star v ⬝ᵥ v := by
  rw [ketbra, trace_vecMulVec, dotProduct_comm]

theorem ketbra_state {v : ι → ℂ} (h : IsUnitVec v) : IsState (ketbra v) :=
  ⟨posSemidef_vecMulVec_self_star v, (trace_ketbra v).trans h⟩

/-- The mean of `A` in the pure state `v` is `⟨v, A v⟩`. -/
theorem mean_ketbra (v : ι → ℂ) (A : Op ι) : mean (ketbra v) A = star v ⬝ᵥ (A *ᵥ v) := by
  rw [mean, trace_mul_comm, ketbra, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [Fintype κ] in
/-- Conjugation of a rank one operator. -/
theorem conj_ketbra (A : Matrix κ ι ℂ) (v : ι → ℂ) : A * ketbra v * Aᴴ = ketbra (A *ᵥ v) := by
  rw [ketbra, mul_vecMulVec, vecMulVec_mul, ketbra, star_mulVec]

theorem dot_smul_smul (a b : ℂ) (v w : ι → ℂ) :
    star (a • v) ⬝ᵥ (b • w) = star a * b * (star v ⬝ᵥ w) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- A real number `tr (ρ P) ≥ 0` for `ρ, P ≥ 0`. -/
theorem mean_nonneg {ρ P : Op ι} (hρ : ρ.PosSemidef) (hP : P.PosSemidef) : 0 ≤ mean ρ P := by
  classical
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ
  rw [mean, Finset.sum_mul, trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have := mean_ketbra (v i) P
  rw [mean, ketbra] at this
  rw [this]
  exact hP.dotProduct_mulVec_nonneg _

/-- The matrix with the columns `e j`. -/
def columns (e : J → ι → ℂ) : Matrix ι J ℂ := of fun i j => e j i

omit [Fintype J] in
theorem columns_gram [DecidableEq J] {e : J → ι → ℂ} (h : Orthonormal e) :
    (columns e)ᴴ * columns e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← h i j]
  rfl

/-- As many orthonormal vectors as the dimension form a basis. -/
theorem columns_complete [DecidableEq J] [DecidableEq ι] {e : J → ι → ℂ} (h : Orthonormal e)
    (card : Fintype.card J = Fintype.card ι) : columns e * (columns e)ᴴ = 1 :=
  (mul_eq_one_comm_of_card_eq _ _ _ card.symm).mpr (columns_gram h)

/-- The measurement in an orthonormal basis. -/
theorem basis_measurement [DecidableEq J] [DecidableEq ι] {e : J → ι → ℂ} (h : Orthonormal e)
    (card : Fintype.card J = Fintype.card ι) : IsMeasurement fun j => ketbra (e j) := by
  refine ⟨fun j => posSemidef_vecMulVec_self_star _, ?_⟩
  rw [← columns_complete h card]
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

/-- The expansion of a vector in an orthonormal basis. -/
theorem expand [DecidableEq J] {e : J → ι → ℂ} (h : Orthonormal e)
    (card : Fintype.card J = Fintype.card ι) (x : ι → ℂ) : x = ∑ j, (star (e j) ⬝ᵥ x) • e j := by
  classical
  have := congrArg (· *ᵥ x) (columns_complete h card)
  simp only [one_mulVec, ← mulVec_mulVec] at this
  conv_lhs => rw [← this]
  ext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Inner products in orthonormal coordinates. -/
theorem dot_sum [DecidableEq J] {f : J → ι → ℂ} (h : Orthonormal f)
    (a b : J → ℂ) : star (∑ i, a i • f i) ⬝ᵥ (∑ i, b i • f i) = ∑ i, star (a i) * b i := by
  rw [star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [dot_smul_smul, h, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [dot_smul_smul, h, ite_eq_right hj.symm, mul_zero]
  · simp

/-- The spectral theorem as a sum of rank one projections. -/
theorem spectral_sum [DecidableEq ι] {A : Op ι} (hA : A.IsHermitian) :
    ∃ u : ι → ι → ℂ, Orthonormal u ∧ A = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) • ketbra (u i) := by
  let W : Op ι := hA.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨fun j i => W i j, fun i j => ?_, ?_⟩
  · rw [← Matrix.one_apply, ← hW, Matrix.mul_apply]
    rfl
  · have e := hA.spectral_theorem
    conv_lhs => rw [e]
    ext i j
    rw [Unitary.conjStarAlgAut_apply, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, Matrix.smul_apply, ketbra_apply, smul_eq_mul]
    change W i k * _ * star (W j k) = _
    simp only [Function.comp]
    exact (by ring : W i k * ((hA.eigenvalues k : ℝ) : ℂ) * star (W j k) =
      ((hA.eigenvalues k : ℝ) : ℂ) * (W i k * star (W j k)))

/-! ### Two parts -/

/-- `v ⊗ w`. -/
def tmul (v : ι → ℂ) (w : κ → ℂ) : ι × κ → ℂ := fun p => v p.1 * w p.2

theorem dot_tmul (v v' : ι → ℂ) (w w' : κ → ℂ) :
    star (tmul v w) ⬝ᵥ tmul v' w' = (star v ⬝ᵥ v') * (star w ⬝ᵥ w') := by
  simp only [dotProduct, tmul, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply, star_mul']
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem kronecker_mulVec_tmul (S : Op ι) (T : Op κ) (v : ι → ℂ) (w : κ → ℂ) :
    (S ⊗ₖ T) *ᵥ tmul v w = tmul (S *ᵥ v) (T *ᵥ w) := by
  ext p
  simp only [mulVec, dotProduct, tmul, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `tr₂ T`, in coordinates. -/
def ptr2 (T : Op (ι × κ)) : Op ι := of fun i i' => ∑ k, T (i, k) (i', k)

/-- `tr₁ T`, in coordinates. -/
def ptr1 (T : Op (ι × κ)) : Op κ := of fun k k' => ∑ i, T (i, k) (i, k')

omit [Fintype ι] in
/-- `S ↦ tr (S ·)` is injective. -/
theorem trace_form_injective [Fintype ι] {S S' : Op ι}
    (h : ∀ E : Op ι, (S * E).trace = (S' * E).trace) : S = S' := by
  classical
  ext i j
  simpa [trace_mul_single] using h (single j i 1)

theorem trace_sum_diag (T : Op ι) : T.trace = ∑ i, T i i := rfl

theorem ptr2_trace [DecidableEq κ] (T : Op (ι × κ)) (E : Op ι) :
    (ptr2 T * E).trace = (T * (E ⊗ₖ (1 : Op κ))).trace := by
  have entry (i : ι) (k : κ) : (T * (E ⊗ₖ (1 : Op κ))) (i, k) (i, k) =
      ∑ i', T (i, k) (i', k) * E i' i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i' _ => by simp [Matrix.one_apply]
  simp only [trace_sum_diag, Fintype.sum_prod_type, entry, Matrix.mul_apply, ptr2,
    Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ptr1_trace [DecidableEq ι] (T : Op (ι × κ)) (E : Op κ) :
    (ptr1 T * E).trace = (T * ((1 : Op ι) ⊗ₖ E)).trace := by
  have entry (i : ι) (k : κ) : (T * ((1 : Op ι) ⊗ₖ E)) (i, k) (i, k) =
      ∑ k', T (i, k) (i, k') * E k' k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ => by simp [Matrix.one_apply]
  simp only [trace_sum_diag, Fintype.sum_prod_type, entry, Matrix.mul_apply, ptr1,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- The defining property of `tr₂` determines it: existence and uniqueness. -/
theorem ptr2_iff [DecidableEq κ] (T : Op (ι × κ)) (S : Op ι) :
    (∀ E : Op ι, (S * E).trace = (T * (E ⊗ₖ (1 : Op κ))).trace) ↔ S = ptr2 T :=
  ⟨fun h => trace_form_injective fun E => (h E).trans (ptr2_trace T E).symm,
    fun h E => h ▸ ptr2_trace T E⟩

theorem ptr1_iff [DecidableEq ι] (T : Op (ι × κ)) (S : Op κ) :
    (∀ E : Op κ, (S * E).trace = (T * ((1 : Op ι) ⊗ₖ E)).trace) ↔ S = ptr1 T :=
  ⟨fun h => trace_form_injective fun E => (h E).trans (ptr1_trace T E).symm,
    fun h E => h ▸ ptr1_trace T E⟩

/-- The coordinates of the pair `i, k` in a sum that is diagonal on one side. -/
theorem ptr2_ketbra_sum [DecidableEq J] (c : J → ℝ) (u : J → ι → ℂ) (v : J → κ → ℂ)
    (hv : Orthonormal v) :
    ptr2 (ketbra (∑ i, (c i : ℂ) • tmul (u i) (v i))) =
      ∑ i, ((c i ^ 2 : ℝ) : ℂ) • ketbra (u i) := by
  classical
  symm
  rw [← ptr2_iff]
  intro E
  have hE := mean_ketbra (∑ i, (c i : ℂ) • tmul (u i) (v i)) (E ⊗ₖ (1 : Op κ))
  rw [mean] at hE
  rw [hE, mulVec_sum, star_sum, sum_dotProduct, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [mulVec_smul, kronecker_mulVec_tmul, one_mulVec, dot_smul_smul, dot_tmul, hv, ite_eq_left rfl,
      smul_mul, trace_smul]
    have := mean_ketbra (u i) E
    rw [mean] at this
    rw [this]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · intro l _ hl
    rw [mulVec_smul, kronecker_mulVec_tmul, one_mulVec, dot_smul_smul, dot_tmul, hv,
      ite_eq_right hl.symm, mul_zero, mul_zero]
  · simp

theorem ptr1_ketbra_sum [DecidableEq J] (c : J → ℝ) (u : J → ι → ℂ) (v : J → κ → ℂ)
    (hu : Orthonormal u) :
    ptr1 (ketbra (∑ i, (c i : ℂ) • tmul (u i) (v i))) =
      ∑ i, ((c i ^ 2 : ℝ) : ℂ) • ketbra (v i) := by
  classical
  symm
  rw [← ptr1_iff]
  intro E
  have hE := mean_ketbra (∑ i, (c i : ℂ) • tmul (u i) (v i)) ((1 : Op ι) ⊗ₖ E)
  rw [mean] at hE
  rw [hE, mulVec_sum, star_sum, sum_dotProduct, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [mulVec_smul, kronecker_mulVec_tmul, one_mulVec, dot_smul_smul, dot_tmul, hu, ite_eq_left rfl,
      smul_mul, trace_smul]
    have := mean_ketbra (v i) E
    rw [mean] at this
    rw [this]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · intro l _ hl
    rw [mulVec_smul, kronecker_mulVec_tmul, one_mulVec, dot_smul_smul, dot_tmul, hu,
      ite_eq_right hl.symm, zero_mul, mul_zero]
  · simp

omit [Fintype ι] in
/-- A multiple of `e_a ⊗ e_a + e_b ⊗ e_b` is not a product: compare two products of coordinates. -/
theorem not_product [DecidableEq ι] {a b : ι} (hab : a ≠ b) {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ v w : ι → ℂ, c • (tmul (Pi.single a 1) (Pi.single a 1) +
      tmul (Pi.single b 1) (Pi.single b 1)) = tmul v w := by
  rintro ⟨v, w, h⟩
  have aa := congrFun h (a, a)
  have bb := congrFun h (b, b)
  have ab := congrFun h (a, b)
  have ba := congrFun h (b, a)
  simp only [tmul, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
    Pi.single_eq_of_ne hab.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at aa bb ab ba
  have key : (v a * w a) * (v b * w b) = (v a * w b) * (v b * w a) := by ring
  rw [← aa, ← bb, ← ab, ← ba] at key
  exact mul_ne_zero hc hc (by simpa using key)

/-- The component `⟨b, x⟩` of `x ∈ H₁ ⊗ H₂` along `b ∈ H₁`, a vector of `H₂`. -/
def comp (b : ι → ℂ) (x : ι × κ → ℂ) : κ → ℂ := fun k => ∑ i, star (b i) * x (i, k)

omit [Fintype κ] in
/-- A vector of `H₁ ⊗ H₂` in an orthonormal basis of `H₁`. -/
theorem expand_first [DecidableEq J] {e : J → ι → ℂ} (h : Orthonormal e)
    (card : Fintype.card J = Fintype.card ι) (x : ι × κ → ℂ) :
    x = ∑ j, tmul (e j) (comp (e j) x) := by
  ext ⟨i, k⟩
  have := congrFun (expand h card fun i => x (i, k)) i
  rw [Finset.sum_apply] at this ⊢
  exact this.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem project_first [DecidableEq κ] (b : ι → ℂ) (x : ι × κ → ℂ) :
    (ketbra b ⊗ₖ (1 : Op κ)) *ᵥ x = tmul b (comp b x) := by
  ext ⟨i, k⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ketbra_apply, tmul, comp,
    Finset.mul_sum, mul_assoc]

/-- The state after a measurement whose outcome has the projection `P`: `P ρ P` divided by its trace. -/
def after (ρ P : Op ι) : Op ι := (mean ρ P)⁻¹ • (P * ρ * P)

omit [Fintype κ] in
theorem ptr1_ketbra_tmul (v : ι → ℂ) (w : κ → ℂ) :
    ptr1 (ketbra (tmul v w)) = (star v ⬝ᵥ v) • ketbra w := by
  ext k k'
  simp only [ptr1, Matrix.of_apply, ketbra_apply, tmul, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype κ] in
theorem ptr1_smul (c : ℂ) (T : Op (ι × κ)) : ptr1 (c • T) = c • ptr1 T := by
  ext k k'
  simp [ptr1, Finset.mul_sum]

omit [Fintype κ] in
theorem ptr1_sum {S : Type*} (s : Finset S) (T : S → Op (ι × κ)) :
    ptr1 (∑ i ∈ s, T i) = ∑ i ∈ s, ptr1 (T i) := by
  ext k k'
  simp only [ptr1, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype ι] in
theorem ketbra_herm (v : ι → ℂ) : (ketbra v)ᴴ = ketbra v :=
  (posSemidef_vecMulVec_self_star v).1

/-! ### Observables with the outcomes 1 and -1 -/

/-- An observable whose outcomes, that is its eigenvalues, are exactly `1` and `-1`. -/
def TwoValued [DecidableEq ι] (A : Op ι) : Prop := A.IsHermitian ∧ spectrum ℂ A = {1, -1}

/-- The outcomes are `1` and `-1` exactly if the square is `1` and the operator is not `1` or `-1`. -/
theorem twoValued_iff [DecidableEq ι] (A : Op ι) :
    TwoValued A ↔ A.IsHermitian ∧ A * A = 1 ∧ A ≠ 1 ∧ A ≠ -1 := by
  constructor
  · rintro ⟨hA, hs⟩
    have ne (c d : ℂ) (hc : c ∈ spectrum ℂ A) (hcd : c ≠ d) : A ≠ algebraMap ℂ (Op ι) d := by
      intro h
      rw [h, spectrum.mem_iff, ← map_sub] at hc
      exact hc ((IsUnit.mk0 _ (sub_ne_zero.mpr hcd)).map _)
    have one : (1 : ℂ) ≠ -1 := by norm_num
    refine ⟨hA, ?_, ?_, ?_⟩
    · have sq (i : ι) : hA.eigenvalues i * hA.eigenvalues i = 1 := by
        have hi : ((hA.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ A := by
          have := hA.eigenvalues_mem_spectrum_real i
          exact (spectrum.algebraMap_mem_iff ℂ).mpr this
        rw [hs] at hi
        rcases hi with h | h
        · have : hA.eigenvalues i = 1 := by exact_mod_cast h
          rw [this, one_mul]
        · have : hA.eigenvalues i = -1 := by
            apply Complex.ofReal_injective
            rw [Set.mem_singleton_iff.mp h]
            simp
          rw [this]
          norm_num
      have e := hA.spectral_theorem
      rw [e, ← map_mul, diagonal_mul_diagonal]
      have : (fun i => (RCLike.ofReal ∘ hA.eigenvalues) i * (RCLike.ofReal ∘ hA.eigenvalues) i)
          = (1 : ι → ℂ) := by
        funext i
        simp only [Function.comp, Pi.one_apply]
        rw [← RCLike.ofReal_mul, sq, RCLike.ofReal_one]
      rw [this]
      exact (congrArg _ diagonal_one).trans (map_one _)
    · simpa using ne (-1) 1 (by rw [hs]; simp) one.symm
    · simpa using ne 1 (-1) (by rw [hs]; simp) one
  · rintro ⟨hA, sq, h1, h2⟩
    refine ⟨hA, Set.Subset.antisymm ?_ ?_⟩
    · intro c hc
      by_contra hn
      have hn' : (c - 1) * (c + 1) ≠ 0 := by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
        exact mul_ne_zero (sub_ne_zero.mpr hn.1) (fun h => hn.2 (eq_neg_of_add_eq_zero_left h))
      have prod : (algebraMap ℂ (Op ι) c - A) * (algebraMap ℂ (Op ι) c + A) =
          algebraMap ℂ (Op ι) ((c - 1) * (c + 1)) := by
        rw [sub_mul, mul_add, mul_add, sq, Algebra.commutes c A, ← map_mul,
          show (c - 1) * (c + 1) = c * c - 1 by ring, map_sub, map_one]
        abel
      apply hc
      have u : IsUnit (algebraMap ℂ (Op ι) ((c - 1) * (c + 1))) := (IsUnit.mk0 _ hn').map _
      rw [← prod] at u
      exact isUnit_of_mul_isUnit_left u
    · rintro c (rfl | rfl)
      · intro u
        rw [spectrum.mem_resolventSet_iff, map_one] at u
        apply h2
        have z : (1 - A) * (1 + A) = 0 := by
          rw [sub_mul, mul_add, mul_add, sq]
          simp [add_comm]
        have := u.mul_right_eq_zero.mp z
        exact eq_neg_of_add_eq_zero_right this
      · intro u
        rw [spectrum.mem_resolventSet_iff, map_neg, map_one] at u
        apply h1
        have z : (-1 - A) * (1 - A) = 0 := by
          rw [sub_mul, mul_sub, mul_sub, sq]
          simp only [mul_one, neg_mul, one_mul]
          abel
        have := u.mul_right_eq_zero.mp z
        exact (sub_eq_zero.mp this).symm

/-- The projection `(1 + s A) / 2` to the eigenspace of the outcome `s = ±1`. -/
def outcome [DecidableEq ι] (A : Op ι) (s : ℤˣ) : Op ι := (1 / 2 : ℂ) • (1 + ((s : ℤ) : ℂ) • A)

/-- `outcome A` is the measurement of the observable `A = ∑ s P_s`. -/
theorem outcome_spec [DecidableEq ι] {A : Op ι} (h : TwoValued A) :
    IsMeasurement (outcome A) ∧
    (∀ s, A * outcome A s = ((s : ℤ) : ℂ) • outcome A s) ∧
    (∀ s, outcome A s * outcome A s = outcome A s) ∧
    A = ∑ s : ℤˣ, ((s : ℤ) : ℂ) • outcome A s := by
  obtain ⟨hA, sq, -, -⟩ := (twoValued_iff A).mp h
  have eig (s : ℤˣ) : A * outcome A s = ((s : ℤ) : ℂ) • outcome A s := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp only [outcome, mul_smul_comm, mul_add, mul_one, sq, smul_add, Units.val_one,
        Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul, smul_neg, mul_neg, neg_neg]
    · abel
    · abel
  have idem (s : ℤˣ) : outcome A s * outcome A s = outcome A s := by
    have ss : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    conv_lhs => rw [outcome.eq_def A s]
    rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc]
    change (1 / 2 : ℂ) • (outcome A s + ((s : ℤ) : ℂ) • (A * outcome A s)) = _
    rw [eig, smul_smul, ss, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  have herm (s : ℤˣ) : (outcome A s)ᴴ = outcome A s := by
    rw [outcome, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, hA.eq]
    simp
  refine ⟨⟨fun s => ?_, ?_⟩, eig, idem, ?_⟩
  · have := posSemidef_conjTranspose_mul_self (outcome A s)
    rwa [herm, idem] at this
  · rw [Fintype.sum_eq_add (1 : ℤˣ) (-1) (by decide) (by
      intro s hs
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hs)]
    simp only [outcome, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    rw [← smul_add, show (1 + A) + (1 + -A) = (2 : ℂ) • (1 : Op ι) by rw [two_smul]; abel, smul_smul]
    norm_num
  · rw [Fintype.sum_eq_add (1 : ℤˣ) (-1) (by decide) (by
      intro s hs
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hs)]
    simp only [outcome, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    rw [← smul_neg, ← smul_add, show (1 + A) + -(1 + -A) = (2 : ℂ) • A by rw [two_smul]; abel,
      smul_smul]
    norm_num

/-- `tr (ρ (A ⊗ B))` is the mean of the product of the outcomes, when `A` is measured on the first
part and `B` on the second. -/
theorem mean_product [DecidableEq ι] [DecidableEq κ] {A : Op ι} {B : Op κ} (hA : TwoValued A)
    (hB : TwoValued B) (ρ : Op (ι × κ)) :
    mean ρ (A ⊗ₖ B) = ∑ s : ℤˣ, ∑ t : ℤˣ,
      (((s : ℤ) : ℂ) * ((t : ℤ) : ℂ)) * mean ρ (outcome A s ⊗ₖ outcome B t) := by
  conv_lhs => rw [(outcome_spec hA).2.2.2, (outcome_spec hB).2.2.2]
  have e : (∑ s : ℤˣ, ((s : ℤ) : ℂ) • outcome A s) ⊗ₖ (∑ t : ℤˣ, ((t : ℤ) : ℂ) • outcome B t) =
      ∑ s : ℤˣ, ∑ t : ℤˣ, (((s : ℤ) : ℂ) * ((t : ℤ) : ℂ)) • (outcome A s ⊗ₖ outcome B t) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, mean, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, trace_smul, smul_eq_mul, mean]

/-! ### Qubits -/

def X : Op (Fin 2) := !![0, 1; 1, 0]
def Y : Op (Fin 2) := !![0, -Complex.I; Complex.I, 0]
def Z : Op (Fin 2) := !![1, 0; 0, -1]

/-- `√2` as a complex number. -/
abbrev rt : ℂ := ((√2 : ℝ) : ℂ)

theorem rt_mul : rt * rt = 2 := by
  rw [rt, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem rt_ne : rt ≠ 0 := by
  intro h
  have := rt_mul
  rw [h] at this
  norm_num at this

theorem rt_star : star rt = rt := Complex.conj_ofReal _

/-- The Bell state `Φ = (e₀ ⊗ e₀ + e₁ ⊗ e₁) / √2`. -/
def bell : Fin 2 × Fin 2 → ℂ :=
  rt⁻¹ • (tmul (Pi.single 0 1) (Pi.single 0 1) + tmul (Pi.single 1 1) (Pi.single 1 1))

theorem bell_apply (i j : Fin 2) : bell (i, j) = if i = j then rt⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bell, tmul]

theorem bell_unit : IsUnitVec bell := by
  have h : rt⁻¹ * rt⁻¹ + rt⁻¹ * rt⁻¹ = 1 := by
    rw [← mul_inv, rt_mul]
    norm_num
  rw [← two_mul] at h
  have hs : (starRingEnd ℂ) rt⁻¹ = rt⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  simpa [IsUnitVec, dotProduct, Fintype.sum_prod_type, bell_apply, hs] using h

end Arche.Lessons.Quantum.Shared
