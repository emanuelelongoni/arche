import Arche.Lessons.Spacetime.Velocities
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Spacetime.Twins
open Velocities

/-- The unit vector on the third axis. -/
def axis : Space := EuclideanSpace.single 2 1

/-- The event `(t, z)` of the plane of the journey, as an event `(t, 0, 0, z)`. -/
def ev (t z : ℝ) : Event := (t, z • axis)

lemma axis_norm : ‖axis‖ = 1 := by simp [axis]
lemma axis_two : axis 2 = 1 := by simp [axis]

lemma form_ev (t z : ℝ) : form (ev t z) (ev t z) = t ^ 2 - z ^ 2 := by
  rw [form_self, ev]
  simp only [norm_smul, axis_norm, mul_one, Real.norm_eq_abs, sq_abs]

lemma τ_ev (t z : ℝ) : τ (ev t z) = √(t ^ 2 - z ^ 2) := by rw [τ, form_ev]

/-- The two parts of the journey and the whole: each part takes five years at home, the
velocities are `3/5` and `-3/5`, and the traveller comes home. -/
theorem journey : ev 5 3 = (5, (5 * (3 / 5) : ℝ) • axis) ∧ ev 5 (-3) = (5, (5 * -(3 / 5) : ℝ) • axis) ∧
    ev 5 3 + ev 5 (-3) = ev 10 0 := by
  refine ⟨by norm_num [ev], by norm_num [ev], ?_⟩
  ext i
  · norm_num [ev]
  · simp [ev]

/-- The two clocks. -/
theorem clocks : τ (ev 10 0) = 10 ∧ τ (ev 5 3) + τ (ev 5 (-3)) = √(25 - 9) + √(25 - 9) ∧
    √(25 - 9 : ℝ) + √(25 - 9) = 8 := by
  have r : √(25 - 9 : ℝ) = 4 := by
    rw [show (25 - 9 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, by rw [r]; norm_num⟩
  · rw [τ_ev, show (10 ^ 2 - 0 ^ 2 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [τ_ev, τ_ev]; norm_num

/-- The comparison is an instance of the reversed triangle inequality, and it is strict because
the two parts are not multiples of each other. -/
theorem broken : τ (ev 5 3) + τ (ev 5 (-3)) < τ (ev 5 3 + ev 5 (-3)) := by
  have f (z : ℝ) (h : |z| < 5) : Future (ev 5 z) := by
    change ‖z • axis‖ < 5
    rwa [norm_smul, axis_norm, mul_one, Real.norm_eq_abs]
  obtain ⟨-, le, eq⟩ := Velocities.sum (f 3 (by norm_num)) (f (-3) (by norm_num))
  refine lt_of_le_of_ne le fun h => ?_
  obtain ⟨c, hc, e⟩ := eq.mp h.symm
  have h1 := congrArg Prod.fst e
  have h2 := congrArg (fun v : Event => v.2 2) e
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.smul_apply, axis_two,
    mul_one] at h1 h2
  linarith

/-- A path of two straight parts from `p` over `q` to `r` is straight at `q` if the second part has
the direction of the first one. -/
def Straight (p q r : Event) : Prop := ∃ c : ℝ, 0 < c ∧ r - q = c • (q - p)

/-- A linear bijection that keeps the form keeps the time of every part, maps segments to segments,
and a path has a corner exactly if its image has one. -/
theorem invariant (L : Event ≃ₗ[ℝ] Event) (hL : ∀ v w, form (L v) (L w) = form v w) :
    (∀ v, τ (L v) = τ v) ∧ (∀ p q : Event, L '' segment ℝ p q = segment ℝ (L p) (L q)) ∧
    (∀ p q r : Event, Straight (L p) (L q) (L r) ↔ Straight p q r) := by
  refine ⟨fun v => by rw [τ, hL, τ], fun p q => ?_, fun p q r => ?_⟩
  · exact image_segment ℝ L.toLinearMap.toAffineMap p q
  · unfold Straight
    refine exists_congr fun c => and_congr_right fun _ => ?_
    rw [← map_sub, ← map_sub, ← map_smul]
    exact L.injective.eq_iff

/-- The path of the twin at home is straight at the moment in the middle, and the path of the
traveller has a corner. -/
theorem corner : Straight 0 (ev 5 0) (ev 10 0) ∧ ¬ Straight 0 (ev 5 3) (ev 10 0) := by
  constructor
  · refine ⟨1, one_pos, ?_⟩
    ext i
    · norm_num [ev]
    · simp [ev]
  · rintro ⟨c, hc, e⟩
    have h2 := congrArg (fun v : Event => v.2 2) e
    simp only [ev, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply,
      axis_two, mul_one, sub_zero] at h2
    linarith

/-- The probe: the two boosts give the velocity `15/17`, which is not `6/5`. -/
theorem probe : B (3 / 5) ∘ₗ B (3 / 5) = B ((3 / 5 + 3 / 5) / (1 + 9 / 25)) ∧
    (3 / 5 + 3 / 5) / (1 + 9 / 25) = (15 / 17 : ℝ) ∧ (15 / 17 : ℝ) ≠ 6 / 5 ∧
    B (3 / 5) '' line (3 / 5) = line (15 / 17) := by
  have h : |(3 / 5 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  have h' : |(15 / 17 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  have c := compose h h
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [c]; norm_num
  · rw [← rest h, ← image_comp, ← LinearMap.coe_comp, c, ← rest h']; norm_num

/-- geo.spacetime.eg-twins. All claims of the example. -/
theorem certificate :
    (ev 5 3 = (5, (5 * (3 / 5) : ℝ) • axis) ∧ ev 5 (-3) = (5, (5 * -(3 / 5) : ℝ) • axis) ∧
      ev 5 3 + ev 5 (-3) = ev 10 0) ∧
    (τ (ev 10 0) = 10 ∧ τ (ev 5 3) + τ (ev 5 (-3)) = √(25 - 9) + √(25 - 9) ∧
      √(25 - 9 : ℝ) + √(25 - 9) = 8) ∧
    τ (ev 5 3) + τ (ev 5 (-3)) < τ (ev 5 3 + ev 5 (-3)) ∧
    (Straight 0 (ev 5 0) (ev 10 0) ∧ ¬ Straight 0 (ev 5 3) (ev 10 0)) ∧
    (∀ L : Event ≃ₗ[ℝ] Event, (∀ v w, form (L v) (L w) = form v w) →
      (∀ v, τ (L v) = τ v) ∧ (∀ p q : Event, L '' segment ℝ p q = segment ℝ (L p) (L q)) ∧
      (∀ p q r : Event, Straight (L p) (L q) (L r) ↔ Straight p q r)) ∧
    (B (3 / 5) ∘ₗ B (3 / 5) = B ((3 / 5 + 3 / 5) / (1 + 9 / 25)) ∧
      (3 / 5 + 3 / 5) / (1 + 9 / 25) = (15 / 17 : ℝ) ∧ (15 / 17 : ℝ) ≠ 6 / 5 ∧
      B (3 / 5) '' line (3 / 5) = line (15 / 17)) :=
  ⟨journey, clocks, broken, corner, invariant, probe⟩

end Arche.Lessons.Spacetime.Twins
