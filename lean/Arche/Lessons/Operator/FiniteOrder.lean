import Mathlib
import Arche.Lessons.Operator.Diagonal
noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.FiniteOrder
open Diagonal


variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {m : ℕ} (T : End ℂ W) {z : ℂ}

lemma factorization (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    ∃ s : Finset ℂ, #s = m ∧ X^m - 1 = factors s := by
  classical
  let s := (range m).image fun k => z^k
  have card : #s = m := (card_image_of_injOn (fun i hi j hj =>
    hz.pow_inj (mem_range.mp hi) (mem_range.mp hj))).trans (card_range m)
  refine ⟨s,card,?_⟩
  rw [← map_one (C : ℂ →+* ℂ[X])]
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _root_.id s)
    (monic_X_pow_sub_C 1 hm.ne')
  · apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ ne => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, ← pow_mul, mul_comm k m, pow_mul z m, hz.pow_eq_one]
  rw [natDegree_X_pow_sub_C, natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C _)]
  simp [card]

lemma roots (ht : T^m = 1) (a : ℂ) (x : W) (hx : x ≠ 0) (he : T x = a • x) :
    a^m = 1 := by
  apply smul_left_injective ℂ hx
  change a^m • x = (1 : ℂ) • x
  rw [← eigenPow T he, ht, one_apply_eq_self, one_smul]

/-- lin.operator.finite-order.proof-by-the-minimal-polynomial -/
theorem byPolynomial [FiniteDimensional ℂ W] (hm : 0 < m) (ht : T^m = 1) :
    Diag T ∧ ∀ a : ℂ, ∀ x : W, x ≠ 0 → T x = a • x → a^m = 1 := by
  obtain ⟨s,_,hs⟩ := factorization hm (Complex.isPrimitiveRoot_exp m hm.ne')
  exact ⟨(byKernels T).2.1 s (by rw [← hs]; simp [ht]), roots T ht⟩

def term (z : ℂ) (k j : ℕ) := ((z^k)⁻¹)^j • T^j

def average (z : ℂ) (m k : ℕ) :=
  (m : ℂ)⁻¹ • ∑ j ∈ range m, term T z k j

lemma rotate (hm : 0 < m) (ht : T^m = 1) (hz : IsPrimitiveRoot z m) (k : ℕ) :
    T * average T z m k = z^k • average T z m k := by
  have period : term T z k m = term T z k 0 := by
    simp [term, ht, inv_pow, ← pow_mul, mul_comm k m, pow_mul z m, hz.pow_eq_one]
  have shift : ∑ j ∈ range m, term T z k (j+1) = ∑ j ∈ range m, term T z k j := by
    apply add_right_cancel (b := term T z k 0)
    rw [← sum_range_succ', sum_range_succ, period]
  have step (j : ℕ) : T * term T z k j = z^k • term T z k (j+1) := by
    unfold term
    rw [mul_smul_comm, pow_succ' ((z^k)⁻¹), pow_succ' T, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (hz.ne_zero hm.ne')), one_mul]
  unfold average
  rw [mul_smul_comm, Finset.mul_sum, smul_comm (z^k)]
  simp_rw [step]
  rw [← Finset.smul_sum, shift]

lemma coefficient (hz : IsPrimitiveRoot z m) (j : ℕ) (hj : j ∈ range m) (hne : j ≠ 0) :
    ∑ k ∈ range m, ((z^k)⁻¹)^j = 0 := by
  have eq (k : ℕ) : ((z^k)⁻¹)^j = ((z^j)⁻¹)^k := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [eq]
  have ne : (z^j)⁻¹ ≠ 1 := inv_ne_one.mpr (hz.pow_ne_one_of_pos_of_lt hne (mem_range.mp hj))
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [geom_sum_mul, inv_pow, ← pow_mul, mul_comm j m, pow_mul, hz.pow_eq_one]
  simp

lemma total (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    ∑ k ∈ range m, average T z m k = 1 := by
  unfold average term
  rw [← Finset.smul_sum, sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ne]
  intro j hj hne
  rw [coefficient hz j hj hne, zero_smul]

/-- lin.operator.finite-order.proof-by-averaging -/
theorem byAveraging [FiniteDimensional ℂ W] (hm : 0 < m) (ht : T^m = 1) :
    Diag T ∧ ∀ a : ℂ, ∀ x : W, x ≠ 0 → T x = a • x → a^m = 1 := by
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨extractBasis ?_, roots T ht⟩
  apply top_unique
  intro x _
  have hx := DFunLike.congr_fun (total T hm hz) x
  rw [LinearMap.sum_apply, one_apply_eq_self] at hx
  rw [← hx]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.subset_span (show ∃ a : ℂ, _ from
    ⟨_,DFunLike.congr_fun (rotate T hm ht hz k) x⟩)
