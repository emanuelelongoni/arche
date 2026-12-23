import Arche.Lessons.Distributions.Higher
import Arche.Lessons.Distributions.Mollifier
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.Mollifier
namespace Arche.Lessons.Distributions.Smoothing

/-!
# The functions `T_ε(x) = T(ρ_ε(x - ·))`

The definitions of `ana.distributions.smoothing` and Step 1 of its proof: `T_ε` is smooth on `U_ε`,
and `∂^α T_ε = (∂^α T)_ε`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- A distribution is continuous along each filter: if the `ψ_j` agree with `φ` outside of one
compact subset of `U` and `‖ψ_j - φ‖_N → 0` for each `N`, then `T(ψ_j) → T(φ)`. -/
lemma tendsto_apply (T : Distr U) {ι : Type*} {l : Filter ι} {K : Set E} (hK : IsCompact K)
    (hU : K ⊆ (U : Set E)) {ψ : ι → Test U} {φ : Test U} (h0 : ∀ᶠ j in l, ∀ x ∉ K, ψ j x = φ x)
    (h : ∀ N, Tendsto (fun j => cnorm N (ψ j - φ : Test U)) l (𝓝 0)) :
    Tendsto (fun j => T (ψ j)) l (𝓝 (T φ)) := by
  obtain ⟨N, C, -, hT⟩ := T.estimate hK hU
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by simpa using (h N).const_mul C)
  filter_upwards [h0] with j hj
  have := hT (ψ j - φ) fun x hx => by rw [Test.sub_apply, hj x hx, sub_self]
  rwa [map_sub] at this

variable [FiniteDimensional ℝ E]

/-- `U_ε` is the set of the points of `U` whose closed ball with the radius `ε` lies in `U`. It is
open, because closed balls are compact. -/
def shrink (U : Opens E) (ε : ℝ) : Opens E where
  carrier := {x | x ∈ U ∧ closedBall x ε ⊆ (U : Set E)}
  is_open' := by
    have := FiniteDimensional.proper_real E
    change IsOpen ((U : Set E) ∩ {x | closedBall x ε ⊆ (U : Set E)})
    refine U.isOpen.inter (Metric.isOpen_iff.2 fun x hx => ?_)
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open U.isOpen hx
    refine ⟨δ, hδ, fun y hy z hz => h ?_⟩
    refine mem_cthickening_of_dist_le z (z - y + x) δ _ ?_ ?_
    · simpa [dist_eq_norm] using hz
    · rw [dist_eq_norm, show z - (z - y + x) = y - x by abel, ← dist_eq_norm]
      exact (mem_ball.1 hy).le

omit [Coord n E] in
lemma mem_shrink {ε : ℝ} {x : E} :
    x ∈ shrink U ε ↔ x ∈ U ∧ closedBall x ε ⊆ (U : Set E) := Iff.rfl

omit [Coord n E] in
lemma shrink_sub (ε : ℝ) : (shrink U ε : Set E) ⊆ U := fun _ h => h.1

open Classical in
/-- The function `x ↦ T(σ(x - ·))`, where `σ(x - ·)` is a test function on `U`. -/
noncomputable def average (T : Distr U) (σ : E → ℂ) (x : E) : ℂ :=
  if h : (fun y => σ (x - y)) ∈ testSpace U then T ⟨_, h⟩ else 0

/-- `T_ε(x) = T(ρ_ε(x - ·))` for `x ∈ U_ε`. -/
noncomputable def smooth (T : Distr U) (ρ : E → ℂ) (ε : ℝ) : E → ℂ := average T (scale ρ ε)

/-- `σ` is smooth and `0` outside of the closed ball with the radius `ε` around `0`. -/
structure Small (ε : ℝ) (σ : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ σ
  zero : ∀ z, ε < ‖z‖ → σ z = 0

omit [Coord n E] [FiniteDimensional ℝ E] in
lemma scale_small {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ}
    (hε : 0 < ε) : Small ε (scale ρ ε) :=
  ⟨scale_smooth hs ε, fun _ h => scale_zero hz hε h.le⟩

omit [FiniteDimensional ℝ E] in
lemma Small.pd {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) (i : Fin n) : Small ε (pd i σ) := by
  refine ⟨pd_smooth h.smooth i, fun z hz => ?_⟩
  have : σ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact h.zero y hy
  simp [Partial.pd, this.fderiv_eq]

omit [FiniteDimensional ℝ E] in
lemma Small.W {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) (w : List (Fin n)) : Small ε (W w σ) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pd i

omit [Coord n E] in
lemma Small.compact {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) : HasCompactSupport σ :=
  have := FiniteDimensional.proper_real E
  HasCompactSupport.intro (isCompact_closedBall (0 : E) ε) fun x hx => h.zero x (by
    simpa using hx)

/-- For `x ∈ U_ε` the function `y ↦ σ(x - y)` is a test function on `U`. -/
def Small.test {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) {x : E} (hx : x ∈ shrink U ε) : Test U :=
  mkTest (fun y => σ (x - y)) (h.smooth.comp (contDiff_const.sub contDiff_id)).contDiffOn
    (closedBall x ε) (have := FiniteDimensional.proper_real E; isCompact_closedBall x ε) hx.2
    fun y hy => h.zero _ (by rwa [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy)

@[simp] lemma Small.test_apply {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) {x : E} (hx : x ∈ shrink U ε)
    (y : E) : h.test hx y = σ (x - y) := rfl

lemma average_eq (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) {x : E}
    (hx : x ∈ shrink U ε) : average T σ x = T (h.test hx) := dite_eq_left (h.test hx).2

omit [FiniteDimensional ℝ E] in
/-- `∂_{y_i} [g(x - y)] = -(∂_i g)(x - y)`, and the same for all derivatives. -/
lemma W_reflect {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (x : E) (w : List (Fin n)) :
    W w (fun y => g (x - y)) = fun y => (-1) ^ w.length * W w g (x - y) := by
  have one {h : E → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin n) :
      pd i (fun y => h (x - y)) = fun y => -pd i h (x - y) := by
    ext y
    have := ((hh.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_id y).const_sub x)
    refine (congrArg (· (e i)) this.fderiv).trans ?_
    simp [pd]
  induction w with
  | nil => ext y; simp
  | cons i w ih =>
    rw [W_cons, ih, show (fun y => (-1 : ℂ) ^ w.length * W w g (x - y)) =
      ((-1 : ℂ) ^ w.length) • fun y => W w g (x - y) from rfl, pd_const_smul, one (W_smooth hg w)]
    ext y; simp [pow_succ]

/-! ### Step 1 -/

/-- The error `σ(z + v) - σ(z) - ∂_v σ(z)` of the difference quotients. -/
noncomputable def rem (σ : E → ℂ) (v z : E) : ℂ := σ (z + v) - σ z - ∑ i, (coord i v : ℂ) * pd i σ z

omit [FiniteDimensional ℝ E] in
lemma sum_pd (σ : E → ℂ) (v z : E) : ∑ i, (coord i v : ℂ) * pd i σ z = fderiv ℝ σ z v := by
  conv_rhs => rw [← sum_coord v]
  simp [pd]

omit [FiniteDimensional ℝ E] in
lemma rem_smooth {σ : E → ℂ} (hs : ContDiff ℝ ∞ σ) (v : E) : ContDiff ℝ ∞ (rem σ v) :=
  ((hs.comp (contDiff_id.add contDiff_const)).sub hs).sub
    (ContDiff.sum fun i _ => contDiff_const.mul (pd_smooth hs i))

omit [FiniteDimensional ℝ E] in
/-- The derivatives of the error are the errors of the derivatives. -/
lemma W_rem {σ : E → ℂ} (hs : ContDiff ℝ ∞ σ) (v : E) (w : List (Fin n)) :
    W w (rem σ v) = rem (W w σ) v := by
  have one {τ : E → ℂ} (ht : ContDiff ℝ ∞ τ) (i : Fin n) : pd i (rem τ v) = rem (pd i τ) v := by
    have d (τ : E → ℂ) (ht : ContDiff ℝ ∞ τ) : Differentiable ℝ τ := ht.differentiable (by simp)
    ext z
    have h1 : HasFDerivAt (fun z => τ (z + v)) (fderiv ℝ τ (z + v)) z :=
      (hasFDerivAt_comp_add_right v).2 (d τ ht _).hasFDerivAt
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      ((d _ (pd_smooth ht j) z).hasFDerivAt).const_mul (coord j v : ℂ)
    have h := (h1.sub (d τ ht z).hasFDerivAt).sub h2
    change fderiv ℝ (fun z => τ (z + v) - τ z - ∑ j, (coord j v : ℂ) * pd j τ z) z (e i) = _
    refine (congrArg (· (e i)) h.fderiv).trans ?_
    have c (j : Fin n) : pd j (pd i τ) z = fderiv ℝ (pd j τ) z (e i) :=
      congrFun (pd_comm' ht j i) z
    simp only [rem, c]
    simp [pd]
  induction w with
  | nil => rfl
  | cons i w ih => rw [W_cons, ih, one (W_smooth hs w)]; rfl

/-- The quotients converge uniformly: `|σ(z + v) - σ(z) - ∂_v σ(z)| ≤ η|v|` for all `z`, if `v` is
small. -/
lemma rem_le {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ z, ‖rem σ v z‖ ≤ η * ‖v‖ := by
  have hu : UniformContinuous (fderiv ℝ σ) :=
    (h.compact.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (h.smooth.continuous_fderiv (by simp))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu η hη
  filter_upwards [ball_mem_nhds (0 : E) hδ] with v hv z
  have hv : ‖v‖ < δ := by simpa using hv
  rw [rem, sum_pd]
  have key := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := σ) (C := η)
    (φ := fderiv ℝ σ z) (fun y _ => h.smooth.differentiable (by simp) y)
    (fun y hy => by rw [← dist_eq_norm]; exact (hd hy).le) (mem_ball_self hδ)
    (y := z + v) (by simpa using hv)
  simpa using key

/-- The derivative `v ↦ ∑ v_i T((∂_i σ)(x - ·))`. -/
noncomputable def slope (T : Distr U) (σ : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  ∑ i, (LinearMap.toContinuousLinearMap (coord i : E →ₗ[ℝ] ℝ)).smulRight (average T (pd i σ) x)

lemma slope_apply (T : Distr U) (σ : E → ℂ) (x v : E) :
    slope T σ x v = ∑ i, (coord i v : ℂ) * average T (pd i σ) x := by simp [slope]

/-- Step 1. `T` can be exchanged with the difference quotients. -/
theorem hasFDerivAt_average (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) {x : E}
    (hx : x ∈ shrink U ε) : HasFDerivAt (average T σ) (slope T σ x) x := by
  have := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, hK⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open U.isOpen hx.2
  have cK : IsCompact (cthickening δ (closedBall x ε)) := (isCompact_closedBall x ε).cthickening
  obtain ⟨N, C, hC, hT⟩ := T.estimate cK hK
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ev := eventually_all.2 fun α : {α : Fin n → ℕ // order α ≤ N} =>
    rem_le (h.W (word α.1)) (div_pos hc hC)
  have mem : ∀ᶠ v in 𝓝 (0 : E), x + v ∈ shrink U ε :=
    (continuous_const.add continuous_id).continuousAt.eventually_mem
      ((shrink U ε).isOpen.mem_nhds (by simpa using hx))
  filter_upwards [ev, mem, ball_mem_nhds (0 : E) hδ] with v hv hxv hvδ
  have hvδ : ‖v‖ < δ := by simpa using hvδ
  let R : Test U := h.test hxv - h.test hx - ∑ i, (coord i v : ℂ) • (h.pd i).test hx
  have R_apply (y : E) : R y = rem σ v (x - y) := by
    simp only [R, Test.sub_apply, Test.sum_apply, Test.smul_apply, Small.test_apply, rem]
    rw [show x + v - y = x - y + v by abel]
  have e : average T σ (x + v) - average T σ x - slope T σ x v = T R := by
    rw [slope_apply, average_eq T h hxv, average_eq T h hx]
    simp only [R, map_sub, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [average_eq T (h.pd i) hx]
  rw [e]
  have off : ∀ y ∉ cthickening δ (closedBall x ε), R y = 0 := by
    intro y hy
    have h1 : y ∉ closedBall x ε := fun H => hy (self_subset_cthickening _ H)
    have h2 : y ∉ closedBall (x + v) ε := fun H => hy <| by
      refine mem_cthickening_of_dist_le y (y - v) δ _ ?_ (by simpa using hvδ.le)
      rw [mem_closedBall, dist_eq_norm] at H ⊢
      rwa [show y - v - x = y - (x + v) by abel]
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at h1 h2
    simp [R, Test.sum_apply, h.zero _ h1, h.zero _ h2, fun i => (h.pd i).zero _ h1]
  have hR : cnorm N R ≤ c / C * ‖v‖ := cnorm_le fun α hα y => by
    have : (R : E → ℂ) = fun y => rem σ v (x - y) := funext R_apply
    rw [this, D, W_reflect (g := rem σ v) (rem_smooth h.smooth v), W_rem h.smooth, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hv ⟨α, hα⟩ _
  calc _ ≤ C * (c / C * ‖v‖) := (hT R off).trans (mul_le_mul_of_nonneg_left hR hC.le)
    _ = c * ‖v‖ := by field_simp

/-- `T((∂_i σ)(x - ·)) = (∂_i T)(σ(x - ·))`, because `∂_{y_i} σ(x - y) = -(∂_i σ)(x - y)`. -/
lemma average_pd (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) (i : Fin n) {x : E}
    (hx : x ∈ shrink U ε) : average T (pd i σ) x = average (dD i T) σ x := by
  rw [average_eq T (h.pd i) hx, average_eq _ h hx, dD_apply, ← map_neg]
  congr 1
  ext y
  have := congrFun (W_reflect h.smooth x [i]) y
  simp only [W_cons, W_nil, List.length_singleton, pow_one] at this
  change _ = -(pd i (fun y => σ (x - y)) y)
  rw [this]; simp

/-- `∂_i` of the average of `T` is the average of `∂_i T`. -/
lemma pd_average (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) (i : Fin n) :
    EqOn (pd i (average T σ)) (average (dD i T) σ) (shrink U ε) := fun x hx => by
  rw [← average_pd T h i hx, pd, (hasFDerivAt_average T h hx).fderiv, slope_apply]
  simp [coord_e, apply_ite, ite_mul]

/-- Repeat this: the averages are smooth on `U_ε`. -/
theorem average_smoothOn (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) :
    ContDiffOn ℝ ∞ (average T σ) (shrink U ε) := by
  refine contDiffOn_infty.2 fun k => ?_
  induction k generalizing σ with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_average T h hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen (shrink U ε).isOpen]
    refine ⟨fun x hx => (hasFDerivAt_average T h hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr (f := slope T σ) ?_ fun x hx => (hasFDerivAt_average T h hx).fderiv
    unfold slope
    exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (ih (h.pd i))

/-- All derivatives: `∂^α` of the average of `T` is the average of `∂^α T`. -/
theorem D_average (T : Distr U) {ε : ℝ} {σ : E → ℂ} (h : Small ε σ) (α : Fin n → ℕ) :
    EqOn (D α (average T σ)) (average (DD α T) σ) (shrink U ε) := by
  unfold D DD
  generalize word α = w
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    exact (pd_congr (shrink U ε).isOpen ih i).trans (pd_average _ h i)

end Arche.Lessons.Distributions.Smoothing
