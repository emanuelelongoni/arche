import Mathlib

/-! Average nested smooth cutoffs whose derivatives have disjoint supports. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Smooth

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal
open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def energy (u : Plane → ℝ) := ∫ x, ‖fderiv ℝ u x‖ ^ 2

def bump : ContDiffBump (0 : Plane) := ⟨1,2,one_pos,one_lt_two⟩

lemma scale (u : Plane → ℝ) {R : ℝ} (hR : 0 < R) :
    energy (fun x => u (R⁻¹ • x)) = energy u := by
  unfold energy
  simp only [fderiv_comp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖fderiv ℝ u x‖ ^ 2) hR.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

lemma finite {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) {R : ℝ}
    (zero : ∀ x, R ≤ ‖x‖ → u x = 0) : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have hc : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
      (fun x hx => by
        rw [mem_closedBall, dist_zero_right]
        exact le_of_not_gt fun h => hx (zero x h.le))
  exact ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    (by simp only [sq]; exact (hc.fderiv ℝ).norm.mul_right (f' := fun x => ‖fderiv ℝ u x‖))

lemma stack (n : ℕ) :
    ∃ (u : Plane → ℝ) (R : ℝ), 1 ≤ R ∧ ContDiff ℝ 1 u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ n) ∧ (∀ x, ‖x‖ ≤ 1 → u x = n) ∧
      (∀ x, R ≤ ‖x‖ → u x = 0) ∧ energy u = n * energy bump := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,1,le_rfl,contDiff_const,by simp,by simp,by simp,by simp [energy]⟩
  | succ n ih =>
    obtain ⟨u,R,hR,hu,ub,uo,uz,e⟩ := ih
    let r := R + 1
    have hr : 0 < r := by dsimp [r]; linarith
    let v := fun x : Plane => bump (r⁻¹ • x)
    have hv : ContDiff ℝ 1 v := bump.contDiff.comp (contDiff_const_smul _)
    have vo (x : Plane) (hx : ‖x‖ ≤ r) : v x = 1 := by
      apply bump.one_of_mem_closedBall
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ hr).2 (by simpa [bump] using hx)
    have vz (x : Plane) (hx : 2*r ≤ ‖x‖) : v x = 0 := by
      apply bump.zero_of_le_dist
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (le_inv_mul_iff₀ hr).2 (by simpa [bump,mul_comm] using hx)
    refine ⟨fun x => u x + v x,2*r,by dsimp [r]; linarith,hu.add hv,?_,?_,?_,?_⟩
    · intro x
      rw [Nat.cast_succ]
      exact ⟨add_nonneg (ub x).1 bump.nonneg, add_le_add (ub x).2 bump.le_one⟩
    · intro x hx
      change u x + v x = _
      rw [uo x hx, vo x (by dsimp [r]; linarith), Nat.cast_succ]
    · intro x hx
      change u x + v x = _
      rw [uz x (by dsimp [r] at hx; linarith), vz x hx, add_zero]
    · have eq (x : Plane) : ‖fderiv ℝ (fun y => u y + v y) x‖ ^ 2 =
          ‖fderiv ℝ u x‖ ^ 2 + ‖fderiv ℝ v x‖ ^ 2 := by
        change ‖fderiv ℝ (u + v) x‖ ^ 2 = _
        rw [((hu.differentiable one_ne_zero x).hasFDerivAt.add
          (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv]
        by_cases h : ‖x‖ < r
        · have localEq : v =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
            exact vo y hy.le
          simp [localEq.fderiv_eq]
        · have h' : R < ‖x‖ := by dsimp [r] at h; linarith
          have localEq : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h'] with y hy
            exact uz y hy.le
          simp [localEq.fderiv_eq]
      unfold energy
      simp_rw [eq]
      rw [integral_add (finite hu uz) (finite hv vz)]
      change energy u + energy v = ((n+1 : ℕ) : ℝ) * energy bump
      rw [e, show energy v = energy bump from scale _ hr, Nat.cast_succ]
      ring

/-- mathematics.yaml, m7. In fact the energy can be made smaller than ε itself. -/
theorem certificate (k : ℕ) (_hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : Plane → ℝ) (R : ℝ), 1 ≤ R ∧ ContDiff ℝ 1 u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → u x = 1) ∧
      (∀ x, R ≤ ‖x‖ → u x = 0) ∧ (∫ x, ‖gradient u x‖ ^ 2) < 3 * Real.pi / k + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (energy bump / ε)
  have hn' : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hε.le) hn
  obtain ⟨u,R,hR,hu,ub,uo,uz,e⟩ := stack n
  let v := fun x => (n : ℝ)⁻¹ • u x
  refine ⟨v,R,hR,(contDiff_const (c := (n : ℝ)⁻¹)).smul hu,?_,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (by positivity) (ub x).1,(inv_mul_le_iff₀ hn').2 (by simpa using (ub x).2)⟩
  · intro x hx
    simp [v,uo x hx,hn'.ne']
  · intro x hx
    simp [v,uz x hx]
  · have eq (x : Plane) : ‖gradient v x‖ ^ 2 = ((n:ℝ)⁻¹)^2 * ‖fderiv ℝ u x‖ ^ 2 := by
      have hd : fderiv ℝ v x = (n:ℝ)⁻¹ • fderiv ℝ u x :=
        ((hu.differentiable one_ne_zero x).hasFDerivAt.const_smul ((n : ℝ)⁻¹)).fderiv
      have norm : ‖gradient v x‖ = ‖fderiv ℝ v x‖ := by
        rw [← toDual_gradient]
        exact ((InnerProductSpace.toDual ℝ Plane).norm_map _).symm
      rw [norm,hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    simp_rw [eq]
    rw [integral_const_mul]
    change _ * energy u < _
    rw [e, show ((n:ℝ)⁻¹)^2 * (n * energy bump) = energy bump / n by field_simp]
    have h : energy bump / n < ε := (div_lt_iff₀ hn').2 (by
      rw [mul_comm]; exact (div_lt_iff₀ hε).1 hn)
    exact h.trans_le (le_add_of_nonneg_left (by positivity))

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Smooth
