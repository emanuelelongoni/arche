import Arche.Lessons.Degree.Degree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.FDeriv.Pow

noncomputable section
open Metric Set
open scoped ComplexConjugate ContDiff
open Arche.Lessons.Degree.Degree
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Polynomials

private def F (z : ℂ) := z^3 - z
private def G (z : ℂ) := (conj z)^2
private abbrev D := ball (0:ℂ) 2

private lemma rootsF (z : ℂ) : F z = 0 ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  rw [show F z = z * ((z-1)*(z+1)) by unfold F; ring]
  simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma rootsG (z : ℂ) : G z = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have e : z^2 = (1:ℂ)^2 := by simpa [G] using congrArg (conj : ℂ → ℂ) h
    exact eq_or_eq_neg_of_sq_eq_sq _ _ e
  · rintro (rfl|rfl) <;> simp [G]

private lemma posF (z : ℂ) (hz : F z = 0) : 0 < (fderiv ℝ F z).det := by
  have h := hasFDerivAt_id (𝕜 := ℝ) z
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, r ≠ 0 ∧
      (fderiv ℝ F z).toLinearMap = r • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
    unfold F
    change ∃ r : ℝ, r ≠ 0 ∧ (fderiv ℝ ((fun x : ℂ => id x ^ 3) - id) z).toLinearMap = r • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [((h.pow 3).sub h).fderiv]
    rcases (rootsF _).mp hz with rfl|rfl|rfl
    · refine ⟨-1, by norm_num, ?_⟩
      ext w; norm_num [Complex.real_smul]
    · refine ⟨2, by norm_num, ?_⟩
      ext w; norm_num [Complex.real_smul]; ring
    · refine ⟨2, by norm_num, ?_⟩
      ext w; norm_num [Complex.real_smul]; ring
  rw [ContinuousLinearMap.det, he, LinearMap.det_smul, LinearMap.det_id,
    Complex.finrank_real_complex, mul_one]
  exact sq_pos_of_ne_zero hr

private lemma negG (z : ℂ) (hz : G z = 1) : (fderiv ℝ G z).det < 0 := by
  have h : HasFDerivAt (conj : ℂ → ℂ) Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, r ≠ 0 ∧
      (fderiv ℝ G z).toLinearMap = r • Complex.conjAe.toLinearEquiv.toLinearMap := by
    unfold G
    rw [(h.pow 2).fderiv]
    rcases (rootsG _).mp hz with rfl|rfl
    · refine ⟨2, by norm_num, ?_⟩
      ext w; norm_num [Complex.real_smul, Complex.conjCLE_apply]
    · refine ⟨-2, by norm_num, ?_⟩
      ext w; norm_num [Complex.real_smul, Complex.conjCLE_apply]
  rw [ContinuousLinearMap.det, he, LinearMap.det_smul, Complex.det_conjAe,
    Complex.finrank_real_complex, mul_neg_one, neg_lt_zero]
  exact sq_pos_of_ne_zero hr

private lemma cubic : deg F D 0 = 3 := by
  have sm : ContDiff ℝ ∞ F := (contDiff_id.pow 3).sub contDiff_id
  have good : Good F D 0 := by
    refine ⟨isOpen_ball,isBounded_ball,sm.continuous.continuousOn,?_⟩
    intro z hz he
    rw [frontier_ball _ (by norm_num : (2:ℝ) ≠ 0)] at hz
    rcases (rootsF _).mp he with rfl|rfl|rfl <;> norm_num [mem_sphere] at hz
  have S : {z ∈ D | F z = 0} = {0,1,-1} := by
    ext z
    simp only [mem_ofPred_eq, rootsF, mem_insert_iff, mem_singleton_iff]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases h with rfl|rfl|rfl <;> norm_num [D,mem_ball]
  rw [(regular sm good fun z _ h => (posF z h).ne').2,S,
    finsum_mem_insert _ (by norm_num) (by simp),
    finsum_mem_insert _ (by norm_num) (by simp),finsum_mem_singleton,
    sign_pos (posF 0 (by simp [F])),sign_pos (posF 1 (by simp [F])),
    sign_pos (posF (-1) (by norm_num [F]))]
  norm_num

private lemma reflected : deg G D 0 = -2 := by
  have sm : ContDiff ℝ ∞ G := Complex.conjCLE.toContinuousLinearMap.contDiff.pow 2
  have av : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ frontier D, G z ≠ (t:ℂ) := by
    intro t ht z hz he
    rw [frontier_ball _ (by norm_num : (2:ℝ) ≠ 0),mem_sphere,dist_zero_right] at hz
    have e := congrArg norm he
    rw [G,norm_pow,Complex.norm_conj,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] at e
    linarith [ht.2]
  have good : Good G D 1 := ⟨isOpen_ball,isBounded_ball,sm.continuous.continuousOn,
    by simpa using av 1 (by simp)⟩
  have move : deg G D 0 = deg G D 1 := by
    simpa using homotopy (Ω:=D) (H:=fun y => G y.2) (p:=Complex.ofReal)
      isOpen_ball isBounded_ball (sm.continuous.comp continuous_snd).continuousOn
      Complex.continuous_ofReal.continuousOn av 0 (by simp) 1 (by simp)
  have S : {z ∈ D | G z = 1} = {1,-1} := by
    ext z
    simp only [mem_ofPred_eq, rootsG, mem_insert_iff, mem_singleton_iff]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases h with rfl|rfl <;> norm_num [D,mem_ball]
  rw [move,(regular sm good fun z _ h => (negG z h).ne).2,S,
    finsum_mem_insert _ (by norm_num) (by simp),finsum_mem_singleton,
    sign_neg (negG 1 (by simp [G])),sign_neg (negG (-1) (by norm_num [G]))]
  norm_num

theorem certificate :
    deg (fun z : ℂ => z^3-z) (ball 0 2) 0 = 3 ∧
    deg (fun z : ℂ => (conj z)^2) (ball 0 2) 0 = -2 := ⟨cubic,reflected⟩

end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Polynomials
