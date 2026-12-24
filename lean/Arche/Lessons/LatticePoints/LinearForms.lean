import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.LinearForms

/-- geo.lattice.linear-forms.proof. Apply compact Minkowski to the image lattice. -/
theorem forms {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.det ≠ 0) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hp : |A.det| ≤ ∏ i, c i) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |(A *ᵥ fun j => (x j : ℝ)) i| ≤ c i := by
  let e := A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha))
  let b := (Pi.basisFun ℝ (Fin n)).map e
  have col (i j) : b j i = A i j := by
    rw [Basis.map_apply, Pi.basisFun_apply]
    change (A *ᵥ Pi.single j (1 : ℝ)) i = _
    rw [mulVec_single_one]; rfl
  have mat : of ⇑b = Aᵀ := by ext i j; exact col j i
  let L := Submodule.span ℤ (range b)
  have : Countable L.toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  have : DiscreteTopology L.toAddSubgroup := by
    change DiscreteTopology (Submodule.span ℤ (range b))
    infer_instance
  have vol := ZSpan.volume_fundamentalDomain b
  rw [mat, det_transpose] at vol
  let C := Icc (-c) c
  have sym : ∀ y ∈ C, -y ∈ C := by
    intro y hy
    exact ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
  have big : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) ≤
      volume C := by
    rw [vol, Real.volume_Icc_pi, show finrank ℝ (Fin n → ℝ) = n by simp]
    simp_rw [Pi.neg_apply, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc i).le), mul_comm]
    norm_num
    gcongr
  obtain ⟨y, hn, hy⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) sym (convex_Icc _ _) isCompact_Icc big
  have mem : y.val ∈ L := y.property
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
  have eq : (A *ᵥ fun j => (x j : ℝ)) = y.val := by
    rw [← hx]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  refine ⟨x, ?_, fun i => ?_⟩
  · intro h
    apply hn
    apply Subtype.ext
    rw [← eq, h]
    simp
    exact mulVec_zero _
  · rw [eq, abs_le]
    exact ⟨hy.1 i, hy.2 i⟩
end Arche.Lessons.LatticePoints.LinearForms
