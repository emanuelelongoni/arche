import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Point
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 2)
def square : Set X := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}
def energy (u : X → ℝ) := ∫ x, ‖fderiv ℝ u x‖^2

private def stretch (p x : X) := (3:ℝ) • x - (2:ℝ) • p

private lemma stretch_dist (p x : X) : dist (stretch p x) p = 3 * dist x p := by
  rw [dist_eq_norm, show stretch p x - p = (3:ℝ) • (x-p) by unfold stretch; module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<3), dist_eq_norm]

private lemma smooth (p : X) : ContDiff ℝ ∞ (stretch p) := by
  unfold stretch
  fun_prop

private lemma der (p : X) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (x : X) :
    fderiv ℝ (u ∘ stretch p) x = (3:ℝ) • fderiv ℝ u (stretch p x) := by
  have hd : HasFDerivAt (stretch p) ((3:ℝ) • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (3:ℝ)).sub_const _
  rw [((hu.differentiable (by simp) _).hasFDerivAt.comp x hd).fderiv]
  ext v
  simp

private lemma preserved (p : X) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) :
    energy (u ∘ stretch p) = energy u := by
  let g (x : X) := ‖fderiv ℝ u x‖^2
  have h (x : X) : ‖fderiv ℝ (u ∘ stretch p) x‖^2 =
      9 * g ((3:ℝ) • x - (2:ℝ) • p) := by
    rw [der p hu, norm_smul, mul_pow, Real.norm_eq_abs]
    norm_num [g, stretch]
  unfold energy
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => g (x - (2:ℝ) • p)) 3 (hR := by norm_num),
    integral_sub_right_eq_self g, smul_eq_mul]
  change _ = ∫ x, g x
  norm_num
  ring

private lemma finite {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  apply ((hu.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
  exact (hs.fderiv ℝ).comp_left (g := fun D => ‖D‖^2) (by simp)

private lemma compact {p : X} {r : ℝ} {u : X → ℝ} (hs : tsupport u ⊆ closedBall p r) :
    HasCompactSupport u :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs

private lemma stack (p : X) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧ tsupport u ⊆ closedBall p r ∧
      u p = n ∧ energy u = n * C := by
  let b : ContDiffBump p := ⟨r/2,r, by positivity, by linarith⟩
  have hb : ContDiff ℝ ∞ (b : X → ℝ) := b.contDiff
  have sb : tsupport (b : X → ℝ) = closedBall p r := b.tsupport_eq
  refine ⟨energy b, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, ?_, by simp, ?_⟩
    · simp
    · simp [energy]
  | succ n ih =>
    obtain ⟨u, hu, hs, hp, he⟩ := ih
    let v := u ∘ stretch p
    have hv : ContDiff ℝ ∞ v := hu.comp (smooth p)
    have sv : tsupport v ⊆ closedBall p (r/3) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      have h := mem_closedBall.mp (hs (subset_tsupport u (show stretch p x ∈ Function.support u from hx)))
      rw [stretch_dist] at h
      exact mem_closedBall.mpr (by linarith)
    refine ⟨fun x => b x + v x, hb.add hv, ?_, ?_, ?_⟩
    · refine (tsupport_add _ _).trans (union_subset sb.subset
        (sv.trans (closedBall_subset_closedBall (by linarith))))
    · have h : stretch p p = p := by unfold stretch; module
      have bp : b p = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
      simp [bp, v, h, hp, add_comm]
    · have h (x : X) : ‖fderiv ℝ (fun y => b y + v y) x‖^2 =
          ‖fderiv ℝ (b : X → ℝ) x‖^2 + ‖fderiv ℝ v x‖^2 := by
        rw [fderiv_fun_add (hb.differentiable (by simp) x) (hv.differentiable (by simp) x)]
        by_cases hx : dist x p < r/2
        · have e := b.eventuallyEq_one_of_mem_ball (show x ∈ ball p b.rIn from hx)
          rw [e.fderiv_eq (𝕜 := ℝ)]
          simp
        · have e : x ∉ tsupport v := fun h => hx (lt_of_le_of_lt (mem_closedBall.mp (sv h)) (by linarith))
          rw [fderiv_of_notMem_tsupport ℝ e]
          simp
      unfold energy
      simp_rw [h]
      rw [integral_add (finite hb (compact sb.subset)) (finite hv (compact sv))]
      change energy b + energy (u ∘ stretch p) = _
      rw [preserved p hu, he]
      unfold energy
      push_cast
      ring

private lemma localEnergy {u : X → ℝ} (hs : tsupport u ⊆ square) :
    (∫ x in square, ‖gradient u x‖^2) = energy u := by
  have e (x : X) : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  simp_rw [e]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport u from fun h => hx (hs h))]
  simp

private lemma small (p : X) (hp : p ∈ square) (δ : ℝ) (hd : 0 < δ) :
    ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ square ∧
      √(∫ x in square, ‖gradient v x‖^2) < δ ∧ v p = 1 := by
  have op : IsOpen square := by
    unfold square
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hp)
  obtain ⟨C, hC⟩ := stack p hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / δ^2))
  obtain ⟨hn0, hlt⟩ := max_lt_iff.mp hn
  obtain ⟨u, hu, hs, he, en⟩ := hC n
  let v (x : X) := (n:ℝ)⁻¹ * u x
  have sv : tsupport v ⊆ closedBall p r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply hs
    apply subset_tsupport
    show u x ≠ 0
    intro h
    exact hx (by simp [v, h])
  refine ⟨v, contDiff_const.mul hu, compact sv, sv.trans hsub, ?_, by simp [v, he, hn0.ne']⟩
  rw [localEnergy (sv.trans hsub)]
  apply (Real.sqrt_lt (integral_nonneg (fun _ => sq_nonneg _)) hd.le).mpr
  have e (x : X) : ‖fderiv ℝ v x‖^2 = ((n:ℝ)⁻¹)^2 * ‖fderiv ℝ u x‖^2 := by
    unfold v
    rw [fderiv_const_mul (hu.differentiable (by simp) x), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow]
  unfold energy at en
  simp_rw [e]
  rw [integral_const_mul, en]
  have hc := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hlt
  field_simp
  nlinarith

/-- Failure of the epsilon-delta condition at the zero function. -/
theorem certificate (p : X) (hp : p ∈ square) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : X → ℝ,
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ square →
      √(∫ x in square, ‖gradient v x‖^2) < δ → |v p| < ε := by
  intro h
  obtain ⟨δ, hd, bound⟩ := h 1 one_pos
  obtain ⟨v, hv, hc, hs, ht, he⟩ := small p hp δ hd
  simpa [he] using bound v hv hc hs ht

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Point
