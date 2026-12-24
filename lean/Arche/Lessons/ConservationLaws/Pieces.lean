import Arche.Lessons.ConservationLaws.Shared

/-!
# Solutions that are put together from constants and fans

Auxiliary lemmas for the explicit solutions of `u_t + (u²/2)_x = 0`: the equation and the limits on one
region where `u` is a constant or `x/t`, and the initial values of a function that differs from `u₀` only on a
set of length at most `ct`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws
noncomputable section

/-- The flux `f(u) = u²/2`. -/
def burgers (u : ℝ) : ℝ := u^2/2

lemma burgers_smooth : ContDiff ℝ 1 burgers := by unfold burgers; fun_prop

/-- The fan `x/t`. -/
def fan (p : ℝ × ℝ) : ℝ := p.1 / p.2

/-- On the open set `W` the function `u` is equal to the solution `g`, and `g` is smooth for `t > 0`. -/
structure Piece (u g : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen W
  upper : W ⊆ Upper
  eq : EqOn u g W
  smooth : ∀ p ∈ Upper, ContDiffAt ℝ 1 g p
  pde : ∀ p ∈ Upper, dt g p + dx (fun p => burgers (g p)) p = 0

namespace Piece
variable {u g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}

lemma contDiffOn (h : Piece u g W) : ContDiffOn ℝ 1 u W :=
  (show ContDiffOn ℝ 1 g W from fun p hp => (h.smooth p (h.upper hp)).contDiffWithinAt).congr h.eq

lemma equation (h : Piece u g W) : ∀ p ∈ W, dt u p + dx (fun p => burgers (u p)) p = 0 := by
  intro p hp
  have e : u =ᶠ[𝓝 p] g := by filter_upwards [h.isOpen.mem_nhds hp] with z hz using h.eq hz
  have e' : (fun p => burgers (u p)) =ᶠ[𝓝 p] fun p => burgers (g p) := by
    filter_upwards [e] with z hz; rw [hz]
  rw [dt, dx, e.fderiv_eq, e'.fderiv_eq]
  exact h.pde p (h.upper hp)

lemma limit (h : Piece u g W) {p : ℝ × ℝ} (hp : p ∈ Upper) {c : ℝ} (hc : g p = c) :
    Tendsto u (𝓝[W] p) (𝓝 c) := by
  have : Tendsto g (𝓝[W] p) (𝓝 (g p)) := (h.smooth p hp).continuousAt.mono_left nhdsWithin_le_nhds
  rw [hc] at this
  exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => (h.eq hz).symm)

/-- A constant is a solution. -/
lemma const (hW : IsOpen W) (hU : W ⊆ Upper) {c : ℝ} (e : ∀ p ∈ W, u p = c) :
    Piece u (fun _ => c) W :=
  ⟨hW, hU, e, fun _ _ => contDiffAt_const, fun p _ => by simp [dt, dx]⟩

/-- In the fan `v_t + v v_x = -x/t² + (x/t)(1/t) = 0`. -/
lemma fan (hW : IsOpen W) (hU : W ⊆ Upper) (e : ∀ p ∈ W, u p = fan p) :
    Piece u ConservationLaws.fan W := by
  have d : ∀ p ∈ Upper, HasFDerivAt ConservationLaws.fan
      ((p.2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ - (p.1 / p.2^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have h0 : p.2 ≠ 0 := ne_of_gt hp
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
      ((hasDerivAt_inv h0).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    refine this.congr_fderiv ?_
    ext <;> simp [div_eq_mul_inv]
  refine ⟨hW, hU, e, fun p hp => ?_, fun p hp => ?_⟩
  · have h0 : p.2 ≠ 0 := ne_of_gt hp
    exact contDiffAt_fst.div contDiffAt_snd h0
  · have h0 : p.2 ≠ 0 := ne_of_gt hp
    have d2 : HasDerivAt burgers (ConservationLaws.fan p) (ConservationLaws.fan p) := by
      have := ((hasDerivAt_id (ConservationLaws.fan p)).pow 2).div_const 2
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at this
      rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
      exact this
    have := (d2.comp_hasFDerivAt p (d p hp)).fderiv
    simp only [Function.comp_def] at this
    rw [dt, dx, (d p hp).fderiv, this]
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, ConservationLaws.fan]
    field_simp
    ring

end Piece

lemma isOpen_Upper : IsOpen Upper := isOpen_lt continuous_const continuous_snd

/-- A bounded measurable `u` and its flux pair with all test functions. -/
lemma burgers_integrable {u φ : ℝ × ℝ → ℝ} {M : ℝ} (hu : Measurable u) (bu : ∀ p ∈ Upper, |u p| ≤ M)
    (hφ : Test univ φ) :
    IntegrableOn (fun p => u p * dt φ p + burgers (u p) * dx φ p) Upper := by
  have hb : Measurable fun p => burgers (u p) := burgers_smooth.continuous.measurable.comp hu
  obtain ⟨i1, i2⟩ := pair_integrable (C := M^2/2) isOpen_Upper.measurableSet hu.aestronglyMeasurable
    hb.aestronglyMeasurable bu (fun p hp => by
      rw [burgers, abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (abs_nonneg _) (bu p hp) 2
      rw [sq_abs] at this; linarith) hφ
  exact i1.add i2

/-- If `u(·,t)` differs from `u₀` only on a set of length at most `ct`, then `u(·,t) → u₀` in the mean. -/
lemma initial_mean {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {B c : ℝ} (hB : ∀ t > 0, ∀ x, |u (x, t) - u₀ x| ≤ B)
    (h : ∀ t > 0, ∃ S, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (c * t) ∧ ∀ x ∉ S, u (x, t) = u₀ x) :
    ∃ N : Set ℝ, volume N = 0 ∧
      ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |u (x, t) - u₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0) := by
  refine ⟨∅, measure_empty, fun R hR => ?_⟩
  rw [sdiff_empty]
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 one_pos 0)
  have l : Tendsto (fun t : ℝ => B * |c * t|) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => B * |c * t| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t =>
    intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨S, mS, vS, hS⟩ := h t ht
  have fS : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vS
  have iS : Integrable (S.indicator fun _ => B) :=
    (integrable_indicator_iff mS).mpr (integrableOn_const fS)
  have pw : ∀ x, |u (x, t) - u₀ x| ≤ S.indicator (fun _ => B) x := fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hB t ht x
    · rw [indicator_of_notMem hx, hS x hx]; simp
  calc ∫ x in -R..R, |u (x, t) - u₀ x| = ∫ x in Ioc (-R) R, |u (x, t) - u₀ x| :=
        intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ x in Ioc (-R) R, S.indicator (fun _ => B) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) iS.integrableOn
          (Eventually.of_forall pw)
    _ ≤ ∫ x, S.indicator (fun _ => B) x :=
        setIntegral_le_integral iS (Eventually.of_forall (indicator_nonneg fun _ _ => B0))
    _ = B * volume.real S := by
        rw [integral_indicator mS, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ B * |c * t| := by
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (vS.trans ?_)) B0
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end
end Arche.Lessons.ConservationLaws
