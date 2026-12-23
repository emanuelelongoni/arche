import Arche.Lessons.IntegralGeometry.Steiner

/-!
# The kinematic formula for plane convex sets (`geo.integral.kinematic`)

`M K L` is the measure of the set of all `(z, φ)` with `0 ≤ φ < 2π` for which `z + ρ_φ L` meets
`K`. For fixed `L` it is a continuous invariant valuation in `K`.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Kinematic

open Lines Body SharedA Perimeter Hadwiger Steiner

variable {K L : Set Plane} {φ ψ s : ℝ} {x y : Plane}

/-- The positions `(z, φ)` in which the moved set `z + ρ_φ L` meets `K`. The motion
`motion φ z` is `x ↦ ρ_φ x + z`. -/
def positions (K L : Set Plane) : Set (Plane × ℝ) :=
  {q | q.2 ∈ Ico 0 (2 * π) ∧ (motion q.2 q.1 '' L ∩ K).Nonempty}

/-- The measure of the positions with respect to `dz dφ`. -/
def M (K L : Set Plane) : ℝ≥0∞ := (volume : Measure (Plane × ℝ)) (positions K L)

/-- The set `-ρ_φ L`, so that `K + N L φ` is the set of the differences `x - y`. -/
def N (L : Set Plane) (φ : ℝ) : Set Plane := motion (φ + π) 0 '' L

lemma rot_add_pi (φ : ℝ) (x : Plane) : rot (φ + π) x = -rot φ x := by
  apply plane_ext <;> simp [cos_add_pi, sin_add_pi] <;> ring

lemma mem_N : x ∈ N L φ ↔ ∃ y ∈ L, x = -rot φ y := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [motion, rot_add_pi, add_zero]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [motion, rot_add_pi, add_zero]⟩

lemma isBody_N (hL : IsBody L) (φ : ℝ) : IsBody (N L φ) := isBody_motion hL _ _
lemma N_nonempty (hL : L.Nonempty) (φ : ℝ) : (N L φ).Nonempty := hL.image _

/-- `z + ρ_φ L` meets `K` if and only if `z` is a difference. -/
lemma mem_add_N {z : Plane} : z ∈ K + N L φ ↔ (motion φ z '' L ∩ K).Nonempty := by
  constructor
  · rintro ⟨x, hx, n, hn, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_N.1 hn
    refine ⟨x, ⟨y, hy, ?_⟩, hx⟩
    simp only [motion]; abel
  · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
    exact ⟨_, hx, _, mem_N.2 ⟨y, hy, rfl⟩, by simp only [motion]; abel⟩

/-! ### Step 1 -/

lemma continuous_rot : Continuous fun q : ℝ × Plane => rot q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h0 : Continuous fun q : ℝ × Plane => q.2 0 := by fun_prop
  have h1 : Continuous fun q : ℝ × Plane => q.2 1 := by fun_prop
  fin_cases i
  · exact ((continuous_cos.comp continuous_fst).mul h0).sub
      ((continuous_sin.comp continuous_fst).mul h1)
  · exact ((continuous_sin.comp continuous_fst).mul h0).add
      ((continuous_cos.comp continuous_fst).mul h1)

/-- The set of the positions is measurable. Without the condition on the angle it is closed. -/
lemma measurableSet_positions (hK : IsBody K) (hL : IsBody L) :
    MeasurableSet (positions K L) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.1
  have hc : IsClosed {t : (Plane × ℝ) × L | rot t.1.2 t.2 + t.1.1 ∈ K} := by
    refine hK.1.isClosed.preimage (Continuous.add ?_ (by fun_prop))
    exact continuous_rot.comp (f := fun t : (Plane × ℝ) × L => (t.1.2, (t.2 : Plane)))
      (by fun_prop)
  have h1 := isClosedMap_fst_of_compactSpace _ hc
  have h2 : positions K L = {q | q.2 ∈ Ico 0 (2 * π)} ∩
      Prod.fst '' {t : (Plane × ℝ) × L | rot t.1.2 t.2 + t.1.1 ∈ K} := by
    ext q
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact ⟨(q, ⟨y, hy⟩), hx, rfl⟩
    · rintro ⟨⟨q', y⟩, hx, rfl⟩; exact ⟨_, ⟨y, y.2, rfl⟩, hx⟩
  rw [h2]
  exact (measurable_snd measurableSet_Ico).inter h1.measurableSet

/-- Step 1: `M K L` is the integral of the areas of the sets of differences. -/
theorem M_eq_lintegral (hK : IsBody K) (hL : IsBody L) :
    M K L = ∫⁻ φ in Ico 0 (2 * π), volume (K + N L φ) := by
  rw [M, Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_positions hK hL),
    ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ Ico 0 (2 * π)
  · rw [indicator_of_mem hφ]
    congr 1
    ext z
    rw [mem_add_N]
    exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩
  · rw [indicator_of_notMem hφ]
    have : (fun x : Plane => (x, φ)) ⁻¹' positions K L = ∅ := by
      ext z; exact ⟨fun h => (hφ h.1).elim, fun h => h.elim⟩
    rw [this, measure_empty]

lemma norm_rot_sub (φ φ' : ℝ) (y : Plane) : ‖rot φ y - rot φ' y‖ = ‖u φ - u φ'‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_sq, norm_sq, norm_sq]
  simp only [PiLp.sub_apply, rot_zero, rot_one, u_zero, u_one]
  ring

/-- The area of the set of differences depends continuously on the angle. -/
lemma continuous_A (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    Continuous fun φ => A (K + N L φ) := by
  rw [continuous_iff_seqContinuous]
  intro q φ hq
  obtain ⟨R, hR0, hR⟩ := hL.exists_bound
  have hd : ∀ α β, ∀ x ∈ N L α, ∃ y ∈ N L β, dist x y ≤ ‖u α - u β‖ * R := by
    intro α β x hx
    obtain ⟨y, hy, rfl⟩ := mem_N.1 hx
    refine ⟨_, mem_N.2 ⟨y, hy, rfl⟩, ?_⟩
    rw [dist_neg_neg, dist_eq_norm, norm_rot_sub]
    exact mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg _)
  have hlim : Tendsto (fun n => ‖u (q n) - u φ‖ * R) atTop (𝓝 0) := by
    have h1 := ((continuous_u.tendsto φ).comp hq).sub_const (u φ)
    simpa using h1.norm.mul_const R
  have h2 := tendsto_dist_of_le (K := fun n => N L (q n)) (K₀ := N L φ)
    (fun n => by positivity) (fun n => hd (q n) φ)
    (fun n x hx => by
      obtain ⟨y, hy, h⟩ := hd φ (q n) x hx
      exact ⟨y, hy, by rwa [norm_sub_rev] at h⟩) hlim
  have h3 := tendsto_A_add_right (fun n => isBody_N hL (q n)) (isBody_N hL φ)
    (fun n => N_nonempty hLn _) (N_nonempty hLn _) hK hKn h2
  simpa only [Function.comp_def, add_comm K] using h3

/-- The function `Φ` of the text, as a real number. -/
def Φ (L K : Set Plane) : ℝ := ∫ φ in (0 : ℝ)..(2 * π), A (K + N L φ)

lemma M_eq (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    M K L = ENNReal.ofReal (Φ L K) := by
  have h2 : 0 ≤ 2 * π := by positivity
  have hi : IntegrableOn (fun φ => A (K + N L φ)) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1
      ((continuous_A hK hL hKn hLn).intervalIntegrable _ _)
  rw [M_eq_lintegral hK hL, setLIntegral_congr Ico_ae_eq_Ioc, Φ,
    intervalIntegral.integral_of_le h2,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => A_nonneg _)]
  simp_rw [fun φ => ofReal_A (hK.add (isBody_N hL φ))]

/-! ### Step 2 -/

lemma N_periodic (L : Set Plane) (φ : ℝ) : N L (φ + 2 * π) = N L φ := by
  have h1 : ∀ y, rot (φ + 2 * π) y = rot φ y := fun y => by
    apply plane_ext
    · rw [rot_zero, rot_zero, cos_add_two_pi, sin_add_two_pi]
    · rw [rot_one, rot_one, cos_add_two_pi, sin_add_two_pi]
  ext x
  rw [mem_N, mem_N]
  simp_rw [h1]

lemma rot_image_N (L : Set Plane) (ψ φ : ℝ) : rot ψ '' N L (φ - ψ) = N L φ := by
  have key : ∀ y, rot ψ (rot (φ - ψ) y) = rot φ y := fun y => by
    have hc : cos φ = cos (φ - ψ) * cos ψ - sin (φ - ψ) * sin ψ := by rw [← cos_add]; ring_nf
    have hs : sin φ = sin (φ - ψ) * cos ψ + cos (φ - ψ) * sin ψ := by rw [← sin_add]; ring_nf
    apply plane_ext
    · simp only [rot_zero, rot_one]; rw [hc, hs]; ring
    · simp only [rot_zero, rot_one]; rw [hc, hs]; ring
  ext x
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_N.1 hz
    exact mem_N.2 ⟨y, hy, by rw [map_neg, key]⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_N.1 hx
    exact ⟨_, mem_N.2 ⟨y, hy, rfl⟩, by rw [map_neg, key]⟩

lemma Φ_empty (L : Set Plane) : Φ L ∅ = 0 := by simp [Φ]

/-- `Φ` is a valuation. -/
lemma isValuation_Φ (hL : IsBody L) (hLn : L.Nonempty) : IsValuation (Φ L) := by
  refine ⟨Φ_empty L, fun K K' hK hK' hU => ?_⟩
  have hcont : ∀ K, IsBody K → IntervalIntegrable (fun φ => A (K + N L φ)) volume 0 (2 * π) := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKn
    · simp
    · exact (continuous_A hK hL hKn hLn).intervalIntegrable _ _
  unfold Φ
  rw [← intervalIntegral.integral_add (hcont _ hU) (hcont _ (hK.inter hK')),
    ← intervalIntegral.integral_add (hcont _ hK) (hcont _ hK')]
  simp_rw [fun φ => A_add_valuation hK hK' (isBody_N hL φ) hU]

/-- `Φ` is invariant. -/
lemma isInvariant_Φ (L : Set Plane) : IsInvariant (Φ L) := by
  intro K _ ψ a
  have h1 : ∀ φ, A (motion ψ a '' K + N L φ) = A (K + N L (φ - ψ)) := fun φ => by
    rw [← rot_image_N L ψ φ, motion_add, A_motion]
  unfold Φ
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_right (fun φ => A (K + N L φ)) ψ]
  have hper : Function.Periodic (fun φ => A (K + N L φ)) (2 * π) := fun φ => by
    simp only [N_periodic]
  have := hper.intervalIntegral_add_eq (0 - ψ) 0
  rw [show 2 * π - ψ = 0 - ψ + 2 * π by ring, this, zero_add]

/-- `Φ` is continuous. -/
lemma isContinuous_Φ (hL : IsBody L) (hLn : L.Nonempty) : IsContinuous (Φ L) := by
  intro K K₀ hK hK₀ hn hn₀ hlim
  obtain ⟨R, hR0, hR⟩ := hK₀.exists_bound
  obtain ⟨R', hR0', hR'⟩ := hL.exists_bound
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => π * (R + 1 + R') ^ 2) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n =>
      (continuous_A (hK n) hL (hn n) hLn).aestronglyMeasurable
  · -- a common bound: all sets lie in a disc
    filter_upwards [hlim.eventually_lt_const one_pos] with n h1
    refine Eventually.of_forall fun φ _ => ?_
    rw [Real.norm_of_nonneg (A_nonneg _), ← A_closedBall 0 (by positivity)]
    refine A_mono ?_ (isBody_closedBall 0 _)
    rintro _ ⟨x, hx, n', hn', rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_N.1 hn'
    obtain ⟨x', hx', hd⟩ := mem_add_closedBall.1
      (((dist_le_iff (hK n) hK₀ (hn n) hn₀ zero_le_one).1 h1.le).1 hx)
    rw [mem_closedBall, dist_zero_right]
    have h2 : ‖x‖ ≤ R + 1 := by
      have h3 := norm_le_norm_add_norm_sub' x x'
      rw [← dist_eq_norm] at h3
      linarith [hR x' hx']
    have h4 : ‖-rot φ y‖ ≤ R' := by
      rw [norm_neg, (rot φ).norm_map]; exact hR' y hy
    exact (norm_add_le _ _).trans (by linarith)
  · exact Eventually.of_forall fun φ _ =>
      tendsto_A_add_right hK hK₀ hn hn₀ (isBody_N hL φ) (N_nonempty hLn φ) hlim

theorem isCIV_Φ (hL : IsBody L) (hLn : L.Nonempty) : IsCIV (Φ L) :=
  ⟨isValuation_Φ hL hLn, isInvariant_Φ L, isContinuous_Φ hL hLn⟩

/-! ### Step 3 -/

/-- `geo.integral.kinematic.proof`: the kinematic formula. -/
theorem kinematic (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    M K L = ENNReal.ofReal (2 * π * A K + P K * P L + 2 * π * A L) := by
  obtain ⟨a, b, c, h⟩ := exists_coefficients (isCIV_Φ hL hLn)
  -- the values on the discs, by Steiner's formula
  have hd : ∀ s : ℝ, 0 ≤ s → 2 * π * (A L + s * P L + π * s ^ 2) =
      a + b * (2 * π * s) + c * (π * s ^ 2) := by
    intro s hs
    have h1 := h _ (isBody_closedBall 0 s)
    rw [χ_of_nonempty (nonempty_closedBall.2 hs), P_closedBall hs, A_closedBall _ hs, mul_one,
      Φ] at h1
    have h2 : ∀ φ, A (closedBall 0 s + N L φ) = A L + s * P L + π * s ^ 2 := fun φ => by
      rw [add_comm, steiner (isBody_N hL φ) (N_nonempty hLn φ) hs, N, A_motion, P_motion hL]
    simp_rw [h2] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact h1
  have hπ := pi_pos.ne'
  have h0 := hd 0 le_rfl
  have h1 := hd 1 zero_le_one
  have h2 := hd 2 zero_le_two
  have ha : a = 2 * π * A L := by linarith
  have hc : c = 2 * π := by
    apply mul_left_cancel₀ hπ
    linarith
  have hb : b = P L := by
    apply mul_left_cancel₀ hπ
    rw [ha, hc] at h1
    linarith
  rw [M_eq hK hL hKn hLn, h K hK, χ_of_nonempty hKn, ha, hb, hc]
  congr 1; ring

end Arche.Lessons.IntegralGeometry.Kinematic
