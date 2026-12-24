import Arche.Lessons.Multipliers.Shared
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# The decomposition of Calderón and Zygmund on the Euclidean space

The statement ana.sobolev.calderon-zygmund is cited by ana.multipliers.kernel.proof. TauCeti has it for
functions on `Fin n → ℝ`; here it is moved to `EuclideanSpace ℝ (Fin n)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Multipliers.Cubes
noncomputable section

variable {n : ℕ}

/-- The coordinates preserve the measure. -/
lemma coords : MeasurePreserving (WithLp.ofLp : Sp n → Fin n → ℝ) volume volume :=
  PiLp.volume_preserving_ofLp (Fin n)

lemma coords_emb : MeasurableEmbedding (WithLp.ofLp : Sp n → Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding

/-- The decomposition `f = g + ∑ b_j` at the height `t`. The cube `Q_j` has the centre `c j` and the
side `l j`; all its points have at most the distance `√n/2 · l j` from the centre. -/
theorem decomposition [Nonempty (Fin n)] {f : Sp n → ℂ} (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0) :
    ∃ (J : Type) (_ : Countable J) (c : J → Sp n) (l : J → ℝ) (g : Sp n → ℂ) (b : J → Sp n → ℂ),
      (∀ j, 0 < l j) ∧ t * ∑' j, ENNReal.ofReal (l j ^ n) ≤ ∫⁻ x, ‖f x‖ₑ ∧
      Integrable g ∧ (∀ᵐ x, ‖g x‖ₑ ≤ 2 ^ n * t) ∧ ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      (∀ j, Integrable (b j)) ∧ (∀ j y, b j y ≠ 0 → ‖y - c j‖ ≤ √n / 2 * l j) ∧
      (∀ j, ∫ x, b j x = 0) ∧ ∑' j, ∫⁻ x, ‖b j x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ ∧
      ∀ x, f x = g x + ∑' j, b j x := by
  let h : (Fin n → ℝ) → ℂ := fun x => f (WithLp.toLp 2 x)
  have hh : Integrable h := by
    rw [← coords.integrable_comp_emb coords_emb]; exact hf
  have lin (k : (Fin n → ℝ) → ℂ) : ∫⁻ x : Sp n, ‖k x.ofLp‖ₑ = ∫⁻ x, ‖k x‖ₑ :=
    coords.lintegral_comp_emb coords_emb (fun x => ‖k x‖ₑ)
  have ig {k : (Fin n → ℝ) → ℂ} (hk : Integrable k) : Integrable fun x : Sp n => k x.ofLp :=
    coords.integrable_comp_of_integrable hk
  have hfh : ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, ‖h x‖ₑ := lin h
  let C := TauCeti.calderonZygmundCubes (‖h ·‖ₑ) t
  have disj := TauCeti.pairwiseDisjoint_calderonZygmundCubes (g := (‖h ·‖ₑ)) (t := t)
  have meas (q : C) : MeasurableSet (TauCeti.dyadicCube q.val.1 q.val.2) :=
    TauCeti.measurableSet_dyadicCube _ _
  have sum_le : ∑' q : C, ∫⁻ x in TauCeti.dyadicCube q.val.1 q.val.2, ‖h x‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ := by
    rw [← lintegral_biUnion (to_countable C) (fun q _ => TauCeti.measurableSet_dyadicCube _ _) disj]
    exact setLIntegral_le_lintegral _ _
  refine ⟨C, inferInstance, fun q => WithLp.toLp 2 fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1,
    fun q => 2 ^ q.val.1, fun x => TauCeti.calderonZygmundGood h t x.ofLp,
    fun q x => TauCeti.calderonZygmundBad h q x.ofLp, fun q => by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfh, ← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun q => ?_).trans sum_le
    have := (TauCeti.mul_volume_lt_setLIntegral_of_mem_calderonZygmundCubes q.property).le
    rwa [TauCeti.volume_dyadicCube, Fintype.card_fin] at this
  · exact ig (TauCeti.integrable_calderonZygmundGood hh t)
  · have := coords.quasiMeasurePreserving.ae (TauCeti.ae_enorm_calderonZygmundGood_le hh ht)
    simpa using this
  · rw [lin, hfh]; exact TauCeti.lintegral_enorm_calderonZygmundGood_le h t
  · exact fun q => ig (TauCeti.integrable_calderonZygmundBad hh q)
  · intro q y hy
    have hq : y.ofLp ∈ TauCeti.dyadicCube q.val.1 q.val.2 :=
      by_contra fun k => hy (TauCeti.calderonZygmundBad_of_notMem k)
    have hl : (0 : ℝ) < 2 ^ q.val.1 := by positivity
    have one (i : Fin n) : ‖(y - WithLp.toLp 2 fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1) i‖ ^ 2 ≤
        (2 ^ q.val.1 / 2) ^ 2 := by
      have := (dist_le_pi_dist y.ofLp _ i).trans
        (Metric.mem_closedBall.mp (TauCeti.dyadicCube_subset_closedBall _ _ hq))
      gcongr
      simpa [Real.dist_eq] using this
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => one i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  · intro q
    exact (coords.integral_comp coords_emb _).trans (TauCeti.integral_calderonZygmundBad h q)
  · rw [hfh]
    refine (tsum_le_tsum fun q => ?_).trans (ENNReal.tsum_mul_left.trans_le (by gcongr))
    rw [lin]
    exact TauCeti.lintegral_enorm_calderonZygmundBad_le h q
  · exact fun x => (TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad h t x.ofLp).symm

end
end Arche.Lessons.Multipliers.Cubes
