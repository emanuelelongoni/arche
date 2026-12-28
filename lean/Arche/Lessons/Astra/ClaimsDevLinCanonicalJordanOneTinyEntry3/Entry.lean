import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry3.Entry

def A {K : Type*} [Field K] (d : K) : Matrix (Fin 2) (Fin 2) K := !![1,1;d,1]

theorem eigen_iff {K : Type*} [Field K] (d x : K) :
    Module.End.HasEigenvalue (A d).toLin' x ↔ (x-1)^2 = d := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, show (A d).toLin'.charpoly = (A d).charpoly from Matrix.charpoly_mulVecLin _,
    Matrix.charpoly_fin_two, Polynomial.IsRoot.def, Matrix.det_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two, A]
  constructor <;> intro h <;> linear_combination h

theorem negative {d : ℝ} (hd : d < 0) :
    (∀ x : ℝ, ¬ Module.End.HasEigenvalue (A d).toLin' x) ∧
    ∃ z w : ℂ, z ≠ w ∧ ∀ x : ℂ, Module.End.HasEigenvalue (A (d:ℂ)).toLin' x ↔ x = z ∨ x = w := by
  constructor
  · intro x hx
    exact hd.not_ge ((eigen_iff d x).mp hx ▸ sq_nonneg (x-1))
  let u : ℂ := Complex.I * (Real.sqrt (-d) : ℂ)
  have sq : u^2 = (d:ℂ) := by
    unfold u
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (neg_nonneg.mpr hd.le)]
    simp
  have nz : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at sq
    exact hd.ne (Complex.ofReal_eq_zero.mp sq.symm)
  refine ⟨1+u, 1-u, fun h => nz (by linear_combination h / 2), fun x => ?_⟩
  rw [eigen_iff, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h|h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  · rintro (rfl|rfl)
    · left; ring
    · right; ring


open Topology Filter
open scoped Matrix

theorem positive_eigenpairs (d : ℝ) (hd : 0 < d) :
    Module.End.HasEigenvector (A d).toLin' (1 + √d) ![1, √d] ∧
    Module.End.HasEigenvector (A d).toLin' (1 - √d) ![1, -√d] ∧ 1 - √d < 1 + √d := by
  have ev (s : ℝ) (hs : s^2 = d) :
      Module.End.HasEigenvector (A d).toLin' (1 + s) ![1, s] := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change (A d).mulVec ![1, s] = _
      rw [Matrix.mulVec_fin_two]
      ext i
      fin_cases i <;> simp [A]
      nlinarith
    · intro h
      simpa using congrFun h 0
  exact ⟨ev _ (Real.sq_sqrt hd.le), by simpa [sub_eq_add_neg] using ev (-√d) (by rw [neg_sq, Real.sq_sqrt hd.le]), by linarith [Real.sqrt_pos.mpr hd]⟩

theorem tends (θ : ℝ → ℝ) (formula : ∀ d : ℝ, 0 < d → d ≤ 1 → θ d = 2 * Real.arctan (√d)) :
    Tendsto θ (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun d : ℝ => 2 * Real.arctan (√d)) :=
    continuous_const.mul (Real.continuous_arctan.comp Real.continuous_sqrt)
  have ht : Tendsto (fun d : ℝ => 2 * Real.arctan (√d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d hd h1
  exact (formula d hd (le_of_lt h1)).symm


open Real
open scoped RealInnerProductSpace

noncomputable def lineAngle (v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  arccos |⟪v,w⟫ / (‖v‖ * ‖w‖)|

theorem angle_result (d : ℝ) (hd : 0 < d) (h : d ≤ 1) :
    lineAngle !₂[1, √d] !₂[1, -√d] = 2 * arctan (√d) := by
  have eq : ⟪(!₂[1, √d] : EuclideanSpace ℝ (Fin 2)), !₂[1, -√d]⟫ = 1-d := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Real.mul_self_sqrt hd.le, sub_eq_add_neg]
  have nm (x : ℝ) : ‖(!₂[1,x] : EuclideanSpace ℝ (Fin 2))‖ = √(1+x^2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have ha := Real.arctan_nonneg.mpr (Real.sqrt_nonneg d)
  have hb := Real.arctan_lt_pi_div_two (√d)
  unfold lineAngle
  rw [eq, nm, nm, neg_sq, Real.sq_sqrt hd.le, Real.mul_self_sqrt (by positivity),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (by positivity))]
  have hc : Real.cos (2 * arctan (√d)) = (1-d)/(1+d) := by
    rw [Real.cos_two_mul, Real.cos_arctan, Real.sq_sqrt hd.le, div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [← hc, Real.arccos_cos (by linarith) (by linarith)]



theorem certificate :
    (∀ d : ℝ, 0 < d →
      Module.End.HasEigenvector (A d).toLin' (1 + √d) ![1, √d] ∧
      Module.End.HasEigenvector (A d).toLin' (1 - √d) ![1, -√d] ∧
      1 - √d < 1 + √d ∧
      (∀ x : ℝ, Module.End.HasEigenvalue (A d).toLin' x ↔ x = 1 + √d ∨ x = 1 - √d) ∧
      (d ≤ 1 → lineAngle !₂[1, √d] !₂[1, -√d] = 2 * Real.arctan (√d))) ∧
    Tendsto (fun d : ℝ => lineAngle !₂[1, √d] !₂[1, -√d]) (𝓝[>] 0) (𝓝 0) ∧
    (∀ d : ℝ, d < 0 →
      (∀ x : ℝ, ¬ Module.End.HasEigenvalue (A d).toLin' x) ∧
      ∃ z w : ℂ, z ≠ w ∧ ∀ x : ℂ, Module.End.HasEigenvalue (A (d:ℂ)).toLin' x ↔ x = z ∨ x = w) := by
  refine ⟨?_, tends _ angle_result, fun _ hd => negative hd⟩
  intro d hd
  obtain ⟨hp, hm, hlt⟩ := positive_eigenpairs d hd
  refine ⟨hp, hm, hlt, ?_, angle_result d hd⟩
  intro x
  rw [eigen_iff, ← Real.sq_sqrt hd.le, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry3.Entry
