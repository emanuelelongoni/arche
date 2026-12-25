import Arche.Lessons.First.W5Near.SameLimits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Between

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.near.completion.the-horizon`, stated in the problem
"How many ends has a line?".

Three distances live on the line, so limits are those of `SameLimits`, written out for a distance.
There `line` is the usual distance, `squeeze` is `h(x) = x/(1+|x|)`, and `squeezed` is
`d'(x,y) = |h(x) - h(y)|`.
-/

namespace Arche.Developments.TheHorizon.Claim6

open Filter Topology
open Arche.Lessons.First.W5Near.SameLimits

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The distance on the circle, `d''`. -/
noncomputable def chord (x y : ℝ) : ℝ := |x - y| / (√(1 + x ^ 2) * √(1 + y ^ 2))

/-- The point of the circle that belongs to `x`. -/
noncomputable def c (x : ℝ) : Plane := !₂[x / (1 + x ^ 2), x ^ 2 / (1 + x ^ 2)]

/-- The point `N`. -/
noncomputable def N : Plane := !₂[0, 1]

/-- The circle with the centre `(0, 1/2)` and the radius `1/2`. -/
noncomputable def circle : Set Plane := Metric.sphere !₂[0, 1 / 2] (1 / 2)

theorem c_zero (x : ℝ) : c x 0 = x / (1 + x ^ 2) := rfl

theorem c_one (x : ℝ) : c x 1 = x ^ 2 / (1 + x ^ 2) := rfl

theorem pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem dist_c (x y : ℝ) : dist (c x) (c y) = chord x y := by
  have px := pos x
  have py := pos y
  rw [EuclideanSpace.dist_eq, chord, ← Real.sqrt_mul px.le, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_div (sq_nonneg _)]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, c_zero, c_one]
  field_simp
  ring

/-- The equation of the circle, `u² + v² = v`. -/
theorem mem_circle (p : Plane) : p ∈ circle ↔ p 0 ^ 2 + p 1 ^ 2 = p 1 := by
  have e : dist p !₂[0, 1 / 2] = √(p 0 ^ 2 + (p 1 - 1 / 2) ^ 2) := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  rw [circle, Metric.mem_sphere, e, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem ext_plane {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

/-- The way back is `x = u/(1-v)`. -/
theorem back (x : ℝ) : c x 0 / (1 - c x 1) = x := by
  have := pos x
  have e : 1 - x ^ 2 / (1 + x ^ 2) = 1 / (1 + x ^ 2) := by
    field_simp
    ring
  rw [c_zero, c_one, e]
  field_simp

theorem c_injective : Function.Injective c := fun x y h => by rw [← back x, h, back y]

theorem range_c : Set.range c = circle \ {N} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have := pos x
    refine ⟨(mem_circle _).2 ?_, fun h => ?_⟩
    · rw [c_zero, c_one]
      field_simp
    · have h1 : x ^ 2 / (1 + x ^ 2) = 1 := congrArg (fun q : Plane => q 1) h
      rw [div_eq_one_iff_eq this.ne'] at h1
      linarith
  · rintro ⟨hp, hN⟩
    rw [mem_circle] at hp
    have hv : 1 - p 1 ≠ 0 := by
      intro h
      have h1 : p 1 = 1 := by linarith
      have h0 : p 0 = 0 := by
        rw [h1] at hp
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact hN (ext_plane h0 h1)
    have e : 1 + (p 0 / (1 - p 1)) ^ 2 = 1 / (1 - p 1) := by
      field_simp
      linarith
    have q : (p 0 / (1 - p 1)) ^ 2 = p 1 / (1 - p 1) := by
      field_simp
      linarith
    refine ⟨p 0 / (1 - p 1), ext_plane ?_ ?_⟩
    · rw [c_zero, e]
      field_simp
    · rw [c_one, e, q]
      field_simp

theorem c_continuous : Continuous c := by
  have h (x : ℝ) : 1 + x ^ 2 ≠ 0 := (pos x).ne'
  have below : Continuous fun x : ℝ => 1 + x ^ 2 := continuous_const.add (continuous_pow 2)
  have first : Continuous fun x : ℝ => x / (1 + x ^ 2) := continuous_id.div below h
  have second : Continuous fun x : ℝ => x ^ 2 / (1 + x ^ 2) := (continuous_pow 2).div below h
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact first
  · exact second

theorem lim_chord {x : ℕ → ℝ} {p : ℝ} :
    Lim chord x p ↔ Tendsto (fun n => c (x n)) atTop (𝓝 (c p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Lim, dist_c]

/-- The same limits: `c` is continuous, and so is the way back at the points of the circle other
than `N`. -/
theorem chord_same_limits : AgreeOnLimits line chord := by
  intro x p
  rw [lim_line, lim_chord]
  refine ⟨fun h => (c_continuous.tendsto p).comp h, fun h => ?_⟩
  have h0 : Tendsto (fun n => c (x n) 0) atTop (𝓝 (c p 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto _).comp h
  have h1 : Tendsto (fun n => c (x n) 1) atTop (𝓝 (c p 1)) :=
    ((PiLp.continuous_apply 2 _ 1).tendsto _).comp h
  have ne : 1 - c p 1 ≠ 0 := by
    have := pos p
    have e : 1 - p ^ 2 / (1 + p ^ 2) = 1 / (1 + p ^ 2) := by
      field_simp
      ring
    rw [c_one, e]
    positivity
  have h2 := h0.div (h1.const_sub 1) ne
  rw [back] at h2
  exact h2.congr fun n => back (x n)

theorem chord_distance : IsDistance chord where
  nonneg x y := by rw [← dist_c]; exact dist_nonneg
  zero_iff x y := by rw [← dist_c, dist_eq_zero, c_injective.eq_iff]
  symm x y := by rw [← dist_c, ← dist_c, dist_comm]
  triangle x y z := by simpa only [← dist_c] using dist_triangle (c x) (c y) (c z)

/-- `c(x)` lies between `N` and the point `(x, 0)` of the line, on the segment from one to the
other. -/
theorem on_segment (x : ℝ) : c x ∈ segment ℝ N !₂[x, 0] := by
  have px := pos x
  rw [segment_eq_image']
  refine ⟨1 / (1 + x ^ 2), ⟨by positivity, (div_le_one px).2 (by linarith [sq_nonneg x])⟩, ?_⟩
  apply ext_plane
  · simp [N, c_zero]
    ring
  · simp [N, c_one]
    field_simp
    ring

/-- `N` is the limit of `c(1), c(2), c(3), …` -/
theorem c_to_N : Tendsto (fun n : ℕ => c ((n : ℝ) + 1)) atTop (𝓝 N) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e (x : ℝ) : dist (c x) N = 1 / √(1 + x ^ 2) := by
    have := pos x
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, c_zero, c_one, N, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [e]
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le p (Real.le_sqrt_of_sq_le (by linarith))

theorem circle_closed : IsClosed circle := Metric.isClosed_sphere

theorem N_mem : N ∈ circle := by
  rw [mem_circle]
  simp [N]

theorem closure_c : closure (Set.range c) = circle := by
  refine Set.Subset.antisymm (closure_minimal ?_ circle_closed) fun p hp => ?_
  · rw [range_c]
    exact Set.sdiff_subset
  · by_cases h : p = N
    · rw [h]
      exact mem_closure_of_tendsto c_to_N (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    · exact subset_closure (range_c ▸ ⟨hp, h⟩)

theorem range_h : Set.range squeeze = Set.Ioo (-1 : ℝ) 1 := by
  rw [squeeze_range]
  ext u
  exact abs_lt (a := u) (b := 1)

/-- The claim `m6`. -/
theorem certificate :
    -- both are metrics, with the same limits as the usual one
    (IsDistance line ∧ IsDistance squeezed ∧ IsDistance chord ∧
      AgreeOnLimits line squeezed ∧ AgreeOnLimits line chord) ∧
    -- the usual distance is complete
    Complete line ∧
    -- `d''` is the distance in the plane, and `c` is a bijection onto the circle without `N`
    ((∀ x y, chord x y = dist (c x) (c y)) ∧
      Set.BijOn c Set.univ (circle \ {N}) ∧
      (∀ x, c x 0 / (1 - c x 1) = x) ∧
      ∀ x : ℝ, c x ∈ segment ℝ N !₂[x, 0] ∧ Collinear ℝ {c x, N, !₂[x, 0]}) ∧
    -- the strip: the image is dense in `[-1,1]`, which is complete and has two more points
    (Set.InjOn squeeze Set.univ ∧ closure (Set.range squeeze) = Set.Icc (-1) 1 ∧
      IsComplete (Set.Icc (-1 : ℝ) 1) ∧
      Set.Icc (-1 : ℝ) 1 \ Set.range squeeze = {-1, 1} ∧ ({-1, 1} : Set ℝ).ncard = 2) ∧
    -- the circle: the image is dense in it, it is complete and has one more point
    (closure (Set.range c) = circle ∧ IsComplete circle ∧ circle \ Set.range c = {N}) := by
  refine ⟨⟨line_distance, squeezed_distance, chord_distance, line_same_limits,
    chord_same_limits⟩, line_complete,
    ⟨fun x y => (dist_c x y).symm, ?_, back, fun x => ⟨on_segment x, ?_⟩⟩,
    ⟨squeeze_injective.injOn, ?_, isClosed_Icc.isComplete, ?_, Set.ncard_pair (by norm_num)⟩,
    closure_c, circle_closed.isComplete, ?_⟩
  · rw [← range_c, ← Set.image_univ]
    exact c_injective.injOn.bijOn_image
  · have between : Wbtw ℝ N (c x) !₂[x, 0] := mem_segment_iff_wbtw.1 (on_segment x)
    exact between.collinear.subset (by
      rintro p (rfl | rfl | rfl) <;> simp)
  · rw [range_h, closure_Ioo (by norm_num)]
  · rw [range_h, Set.Icc_sdiff_Ioo_same (by norm_num)]
  · rw [range_c, Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 N_mem)]

end Arche.Developments.TheHorizon.Claim6
