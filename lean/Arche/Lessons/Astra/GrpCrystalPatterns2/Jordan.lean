import Arche.Lessons.Astra.GrpCrystalPatterns2.JordanCube
import Arche.Lessons.Astra.GrpCrystalPatterns2.JordanLayers

/-! Cramer's rule and the simultaneous bound for an integral conjugate. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Jordan

open Module Matrix Shared RoundBase
open scoped Classical
noncomputable section

variable {n : ℕ}

private theorem leibniz (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ n) : |M.det| ≤ (n.factorial : ℝ) * (n : ℝ) ^ n := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (n : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      have sign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, sign, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin n, (n : ℝ) := Finset.prod_le_prod₀
          (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- Cramer's numerator is a determinant with one column replaced. -/
private theorem cramer_bound (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : 1 ≤ (n : ℝ) ^ ((n : ℝ) / 2) * |A.det|) (hA : ∀ i j, |A i j| ≤ n)
    (x : Vec n) (hx : ∀ i, |(A *ᵥ x) i| ≤ n) (i : Fin n) : |x i| ≤ entryBound n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : (A.updateCol i (A *ᵥ x)).det = A.det * x i := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have bound := leibniz (A.updateCol i (A *ᵥ x)) (by
    intro k j
    rw [Matrix.updateCol_apply]
    split
    · exact hx k
    · exact hA k j)
  rw [hc, abs_mul] at bound
  calc
    |x i| ≤ ((n : ℝ) ^ ((n : ℝ) / 2) * |A.det|) * |x i| :=
      le_mul_of_one_le_left (abs_nonneg _) hd
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * (|A.det| * |x i|) := mul_assoc _ _ _
    _ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) * (n : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = entryBound n := by
      unfold entryBound
      rw [show (3 : ℝ) * n / 2 = (n : ℝ) / 2 + n by ring, Real.rpow_add hn',
        Real.rpow_natCast]
      ring

private theorem column (g : IntGL n) (j : Fin n) :
    embedZ ((g : Matrix (Fin n) (Fin n) ℤ).col j) = linAct g (Pi.single j 1) := by
  rw [linAct, mulVec_single_one]
  rfl

/-- The j-th column of A is the Euclidean coordinate vector of U's j-th
basis element for the given length. -/
private def coordinates (T : OrthCoords n) (U : IntGL n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix'
    ((T.trans (WithLp.linearEquiv 2 ℝ (Vec n))).toLinearMap.comp (realMat U).toLin')

private theorem coordinates_apply (T : OrthCoords n) (U : IntGL n) (x : Vec n) :
    coordinates T U *ᵥ x = (T (linAct U x)).ofLp := by
  rw [coordinates, LinearMap.toMatrix'_mulVec]
  rfl

private theorem nonsingular (T : OrthCoords n) (U : IntGL n) :
    (coordinates T U).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  rw [coordinates_apply, coordinates_apply] at he
  have h : linAct U x = linAct U y :=
    (T.trans (WithLp.linearEquiv 2 ℝ (Vec n))).injective he
  have e := congrArg (linAct U⁻¹) h
  simpa only [← linAct_mul, inv_mul_cancel, linAct_one] using e

private theorem lower {T : OrthCoords n} {G : Subgroup (IntGL n)} (h : RoundForm G T)
    (U : IntGL n) (z : ZVec n) (hz : z ≠ 0) :
    1 ≤ ∑ i, ((coordinates T U *ᵥ embedZ z) i) ^ 2 := by
  let w := (U : Matrix (Fin n) (Fin n) ℤ) *ᵥ z
  have hw : w ≠ 0 := by
    intro he
    apply hz
    have e := congrArg (Matrix.mulVec (U⁻¹ : IntGL n).val) he
    simpa only [w, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_zero] using e
  rw [coordinates_apply, linAct_int]
  have low := h.lower w hw
  rw [sqLen, EuclideanSpace.norm_sq_eq] at low
  simpa only [Real.norm_eq_abs, sq_abs] using low

private theorem component {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ n) (i : Fin n) :
    |x.ofLp i| ≤ n := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans hx

/-- Steps 1–3 of the finite matrix groups proof. One integral basis bounds
all entries simultaneously for every element preserving this round form. -/
theorem bounded {n : ℕ} (hn : 1 ≤ n) (G : Subgroup (IntGL n)) (T : OrthCoords n)
    (h : RoundForm G T) : ∃ U : IntGL n, ∀ g ∈ G, Small (U⁻¹ * g * U) := by
  obtain ⟨U, hU⟩ := JordanLayers.short_basis h.spans
  simp_rw [column] at hU
  let A := coordinates T U
  have hd := JordanCube.covolume hn A (nonsingular T U) (lower h U)
  have hA (i j) : |A i j| ≤ n := by
    have e : A i j = (A *ᵥ Pi.single j 1) i := by rw [mulVec_single_one]; rfl
    rw [e, coordinates_apply]
    exact component (hU j) i
  refine ⟨U, fun g hg i j => ?_⟩
  let k := U⁻¹ * g * U
  let x := embedZ ((k : Matrix (Fin n) (Fin n) ℤ).col j)
  have hx : A *ᵥ x = (T (linAct g (linAct U (Pi.single j 1)))).ofLp := by
    rw [coordinates_apply, show x = _ from column k j, ← linAct_mul, ← linAct_mul,
      show U * k = g * U by simp [k, ← mul_assoc]]
  have len : ‖T (linAct g (linAct U (Pi.single j 1)))‖ ≤ n := by
    have inv := h.invariant g hg (linAct U (Pi.single j 1))
    unfold sqLen at inv
    exact (le_of_sq_le_sq (le_of_eq inv) (norm_nonneg _)).trans (hU j)
  have small (a) : |(A *ᵥ x) a| ≤ n := by
    rw [hx]
    exact component len a
  exact cramer_bound hn A hd hA x small i

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Jordan
