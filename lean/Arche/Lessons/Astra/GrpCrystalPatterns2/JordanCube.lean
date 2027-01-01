import Arche.Lessons.Astra.GrpCrystalPatterns2.Shared
import Arche.Lessons.LatticePoints.MinkowskiCompact

/-! Compact Minkowski applied at the exact covolume radius. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.JordanCube

open MeasureTheory Module Matrix Set Shared
open scoped ENNReal
noncomputable section

variable {n : ℕ}

/-- The nonzero lattice vector in the closed cube has integral coordinates
in the basis of columns of A. -/
private theorem cube [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) (he : r ^ n = |A.det|) :
    ∃ z : ZVec n, z ≠ 0 ∧ ∀ i, |(A *ᵥ embedZ z) i| ≤ r := by
  let e := A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha))
  let b := (Pi.basisFun ℝ (Fin n)).map e
  have col (i j) : b j i = A i j := by
    rw [Basis.map_apply, Pi.basisFun_apply]
    change (A *ᵥ Pi.single j (1 : ℝ)) i = _
    rw [mulVec_single_one]
    rfl
  have mat : Matrix.of ⇑b = Aᵀ := by ext i j; exact col j i
  let c : Vec n := fun _ => r
  let C := Icc (-c) c
  have sym : ∀ y ∈ C, -y ∈ C := by
    intro y hy
    exact ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
  have vol := ZSpan.volume_fundamentalDomain b
  rw [mat, det_transpose] at vol
  have big : volume (ZSpan.fundamentalDomain b) * 2 ^ n ≤ volume C := by
    rw [vol, Real.volume_Icc_pi]
    simp only [c, Pi.neg_apply, sub_neg_eq_add, ← two_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, ← ENNReal.ofReal_pow hr, he]
    norm_num [mul_comm]
  obtain ⟨y, hy, hn, hc⟩ :=
    Arche.Lessons.LatticePoints.MinkowskiCompact.cert b isCompact_Icc
      (convex_Icc _ _) sym big
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have eq : A *ᵥ embedZ z = y := by
    rw [← hz]
    ext i
    simp [embedZ, mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  refine ⟨z, ?_, fun i => ?_⟩
  · intro h
    apply hn
    rw [← eq, h, show embedZ (0 : ZVec n) = 0 by ext; simp [embedZ], mulVec_zero]
  · rw [eq, abs_le]
    exact ⟨hc.1 i, hc.2 i⟩

/-- Step 2. Written multiplicatively, the estimate is
1 ≤ n^(n/2) |det A|. No strict enlargement of the cube is needed. -/
theorem covolume (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    (hl : ∀ z : ZVec n, z ≠ 0 → 1 ≤ ∑ i, ((A *ᵥ embedZ z) i) ^ 2) :
    1 ≤ (n : ℝ) ^ ((n : ℝ) / 2) * |A.det| := by
  let : NeZero n := ⟨by omega⟩
  have hn' : 0 < (n : ℝ) := by positivity
  let r := |A.det| ^ (n : ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r ^ n = |A.det| := by
    unfold r
    rw [← Real.rpow_mul_natCast (abs_nonneg _), inv_mul_cancel₀ hn'.ne',
      Real.rpow_one]
  obtain ⟨z, hz, hz'⟩ := cube A ha r hr he
  have len : 1 ≤ (n : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ i, ((A *ᵥ embedZ z) i) ^ 2 := hl z hz
      _ ≤ ∑ _ : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ =>
        sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact hz' i)
      _ = (n : ℝ) * r ^ 2 := by simp
  have rt := Real.sqrt_le_sqrt len
  rw [Real.sqrt_one, Real.sqrt_mul hn'.le, Real.sqrt_sq hr] at rt
  have h := one_le_pow₀ (n := n) rt
  rw [mul_pow, he, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn'.le,
    show (1 : ℝ) / 2 * n = (n : ℝ) / 2 by ring] at h
  exact h

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.JordanCube
