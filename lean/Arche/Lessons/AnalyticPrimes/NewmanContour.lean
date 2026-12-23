import Arche.Lessons.Conformal.Star

/-! The path of `nt.analytic.newman.proof`: the right half circle, and the left part `C₋`, made of
two short arcs and a vertical edge. All integrals of holomorphic functions are computed with
primitives. -/

namespace Arche.Lessons.AnalyticPrimes.NewmanContour
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- The integral of `u` along the path `γ` between the times `a` and `b`. -/
def along (γ : ℝ → ℂ) (a b : ℝ) (u : ℂ → ℂ) := ∫ t in a..b, deriv γ t * u (γ t)

open Real in
/-- The half circle `r e^{iθ}`, `|θ| ≤ π/2`: the right one for `r = R`, the left one for `r = -R`.
Both run counterclockwise. -/
def arc (r : ℝ) (u : ℂ → ℂ) := along (circleMap 0 r) (-(π/2)) (π/2) u

/-- The vertical edge `Re z = -R sin α`, downwards. -/
def edge (R α t : ℝ) : ℂ := -(R * Real.sin α : ℝ) - t * I

open Real in
/-- The path `C₋`, counterclockwise from `iR` to `-iR`. -/
def left (R α : ℝ) (u : ℂ → ℂ) :=
  along (circleMap 0 R) (π/2) (π/2+α) u +
    along (edge R α) (-(R * Real.cos α)) (R * Real.cos α) u +
    along (circleMap 0 R) (-(π/2+α)) (-(π/2)) u

/-- The set `K` of the prose. -/
def K (R δ : ℝ) : Set ℂ := {z | ‖z‖ ≤ R ∧ -δ ≤ z.re}

/-- The part of `K` with `Re z ≤ 0`, without the origin. -/
def S (R δ : ℝ) : Set ℂ := {z | z ∈ K R δ ∧ z.re ≤ 0 ∧ z ≠ 0}

variable {R α : ℝ} {γ : ℝ → ℂ} {a b : ℝ} {u F : ℂ → ℂ} {A V : Set ℂ}

lemma circle_smooth (r : ℝ) : ContDiff ℝ 1 (circleMap 0 r) := contDiff_circleMap 0 r

lemma edge_smooth (R α : ℝ) : ContDiff ℝ 1 (edge R α) := by
  unfold edge
  exact contDiff_const.sub (ofRealCLM.contDiff.mul contDiff_const)

lemma edge_re (R α t : ℝ) : (edge R α t).re = -(R * Real.sin α) := by
  rw [edge, sub_re, neg_re, ofReal_re]; simp

lemma edge_im (R α t : ℝ) : (edge R α t).im = -t := by
  rw [edge, sub_im, neg_im, ofReal_im]; simp

/-- Fundamental theorem of calculus along a path. -/
lemma along_eq (hγ : ContDiff ℝ 1 γ) (hA : MapsTo γ (uIcc a b) A)
    (hF : ∀ z ∈ A, HasDerivAt F (u z) z) (hu : ContinuousOn u A) :
    along γ a b u = F (γ b) - F (γ a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (γ t))
  · intro t ht
    exact (hF _ (hA ht)).scomp t (hγ.differentiable one_ne_zero t).hasDerivAt
  · exact ((hγ.continuous_deriv le_rfl).continuousOn.mul
      (hu.comp hγ.continuous.continuousOn hA)).intervalIntegrable

/-- The three pieces of `C₋` lie in `S`, and their inner points have negative real part. -/
lemma pieces (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2) :
    (∀ θ ∈ uIcc (Real.pi/2) (Real.pi/2+α), circleMap 0 R θ ∈ S R (R * Real.sin α)) ∧
    (∀ t ∈ uIcc (-(R * Real.cos α)) (R * Real.cos α), edge R α t ∈ S R (R * Real.sin α)) ∧
    (∀ θ ∈ uIcc (-(Real.pi/2+α)) (-(Real.pi/2)), circleMap 0 R θ ∈ S R (R * Real.sin α)) ∧
    (∀ θ ∈ uIoc (Real.pi/2) (Real.pi/2+α), (circleMap 0 R θ).re < 0) ∧
    (∀ t, (edge R α t).re < 0) ∧
    (∀ θ ∈ uIoc (-(Real.pi/2+α)) (-(Real.pi/2)), θ ≠ -(Real.pi/2) →
      (circleMap 0 R θ).re < 0) := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have re (θ : ℝ) : (circleMap 0 R θ).re = R * Real.cos θ := by rw [circleMap_zero_re]
  -- the angle measured from the imaginary axis
  have cosle {β : ℝ} (p : 0 ≤ β) (q : β ≤ α) :
      -Real.sin α ≤ Real.cos (Real.pi/2 + β) ∧ Real.cos (Real.pi/2 + β) ≤ 0 := by
    rw [add_comm, Real.cos_add_pi_div_two]
    exact ⟨neg_le_neg (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1.le q),
      neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi p (by linarith))⟩
  have coslt {β : ℝ} (p : 0 < β) (q : β ≤ α) : Real.cos (Real.pi/2 + β) < 0 := by
    rw [add_comm, Real.cos_add_pi_div_two]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi p (by linarith))
  have circ (θ : ℝ) (h : -Real.sin α ≤ Real.cos θ ∧ Real.cos θ ≤ 0) :
      circleMap 0 R θ ∈ S R (R * Real.sin α) := by
    refine ⟨⟨by rw [norm_circleMap_zero, abs_of_pos hR], ?_⟩, ?_, circleMap_ne_center hR.ne'⟩
    · rw [re]; nlinarith [h.1]
    · rw [re]; nlinarith [h.2]
  have en (t : ℝ) : (edge R α t).re < 0 := by rw [edge_re]; exact neg_neg_of_pos (mul_pos hR hs)
  refine ⟨fun θ h => ?_, fun t h => ?_, fun θ h => ?_, fun θ h => ?_, en, fun θ h h' => ?_⟩
  · rw [uIcc_of_le (by linarith)] at h
    apply circ
    have := cosle (β := θ - Real.pi/2) (by linarith [h.1]) (by linarith [h.2])
    rwa [add_sub_cancel] at this
  · rw [uIcc_of_le (by nlinarith)] at h
    refine ⟨⟨?_, (edge_re R α t).ge⟩, (en t).le, fun e => ?_⟩
    · apply abs_le_of_sq_le_sq' _ hR.le |>.2
      rw [Complex.sq_norm, normSq_apply, edge_re, edge_im]
      have := Real.sin_sq_add_cos_sq α
      have : t^2 ≤ (R * Real.cos α)^2 := sq_le_sq' h.1 h.2
      nlinarith
    · have := en t
      rw [e] at this
      exact lt_irrefl _ this
  · rw [uIcc_of_le (by linarith)] at h
    apply circ
    have := cosle (β := -θ - Real.pi/2) (by linarith [h.2]) (by linarith [h.1])
    rwa [add_sub_cancel, Real.cos_neg] at this
  · rw [uIoc_of_le (by linarith)] at h
    rw [re]
    have := coslt (β := θ - Real.pi/2) (by linarith [h.1]) (by linarith [h.2])
    rw [add_sub_cancel] at this
    exact mul_neg_of_pos_of_neg hR this
  · rw [uIoc_of_le (by linarith)] at h
    rw [re]
    have := coslt (β := -θ - Real.pi/2) (by linarith [lt_of_le_of_ne h.2 h'])
      (by linarith [h.1])
    rw [add_sub_cancel, Real.cos_neg] at this
    exact mul_neg_of_pos_of_neg hR this

lemma circle_top (r : ℝ) : circleMap 0 r (Real.pi/2) = r * I := by
  simp [circleMap]

lemma circle_bot (r : ℝ) : circleMap 0 r (-(Real.pi/2)) = -(r * I) := by
  rw [circleMap, ofReal_neg, exp_mul_I]
  simp

/-- The integral along `C₋` by a primitive. -/
lemma left_eq (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2)
    (hF : ∀ z ∈ S R (R * Real.sin α), HasDerivAt F (u z) z)
    (hu : ContinuousOn u (S R (R * Real.sin α))) :
    left R α u = F (-(R * I)) - F (R * I) := by
  obtain ⟨p1, p2, p3, -⟩ := pieces hR h0 h1
  rw [left, along_eq (circle_smooth R) p1 hF hu, along_eq (edge_smooth R α) p2 hF hu,
    along_eq (circle_smooth R) p3 hF hu, circle_top, circle_bot]
  have e1 : circleMap 0 R (Real.pi/2+α) = edge R α (-(R * Real.cos α)) := by
    apply Complex.ext
    · rw [circleMap_zero_re, add_comm, Real.cos_add_pi_div_two, edge_re, mul_neg]
    · rw [circleMap_zero_im, add_comm, Real.sin_add_pi_div_two, edge_im]; ring
  have e2 : circleMap 0 R (-(Real.pi/2+α)) = edge R α (R * Real.cos α) := by
    apply Complex.ext
    · rw [circleMap_zero_re, Real.cos_neg, add_comm, Real.cos_add_pi_div_two, edge_re, mul_neg]
    · rw [circleMap_zero_im, Real.sin_neg, add_comm, Real.sin_add_pi_div_two, edge_im]; ring
  rw [e1, e2]
  ring

/-- The integral along a half circle by a primitive. -/
lemma arc_eq {r : ℝ}
    (hF : ∀ z : ℂ, ‖z‖ = |r| → 0 ≤ r * z.re → HasDerivAt F (u z) z)
    (hu : ContinuousOn u {z | ‖z‖ = |r| ∧ 0 ≤ r * z.re}) :
    arc r u = F (r * I) - F (-(r * I)) := by
  rw [arc, along_eq (A := {z | ‖z‖ = |r| ∧ 0 ≤ r * z.re}) (circle_smooth r) ?_
    (fun z hz => hF z hz.1 hz.2) hu, circle_top, circle_bot]
  · intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    refine ⟨norm_circleMap_zero r θ, ?_⟩
    rw [circleMap_zero_re, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg r) (Real.cos_nonneg_of_mem_Icc hθ)

/-- A primitive of a holomorphic function on a convex open set that contains `0`. -/
lemma primitive (o : IsOpen V) (c : Convex ℝ V) (h0 : (0:ℂ) ∈ V) {q : ℂ → ℂ}
    (d : DifferentiableOn ℂ q V) : ∃ P : ℂ → ℂ, ∀ z ∈ V, HasDerivAt P (q z) z := by
  obtain ⟨⟨P, dP, hP⟩, -⟩ := Conformal.Star.star o h0 (c.starConvex h0) d
  exact ⟨P, fun z hz => hP z hz ▸ (dP.differentiableAt (o.mem_nhds hz)).hasDerivAt⟩

lemma slit {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ z.re) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! H
  exact hz (Complex.ext (le_antisymm H.1 h) H.2)

/-- The quotient `(h(z) - h(0))/z` has a primitive on `V`; what is left of `h(z)/z` is `h(0)/z`,
with the primitive `h(0) log z` away from `(-∞,0]` and `h(0) log (-z)` away from `[0,∞)`. -/
lemma split (o : IsOpen V) (c : Convex ℝ V) (h0 : (0:ℂ) ∈ V) {h : ℂ → ℂ}
    (d : DifferentiableOn ℂ h V) : ∃ P : ℂ → ℂ, ∀ z ∈ V, z ≠ 0 →
      (0 ≤ z.re → HasDerivAt (fun w => P w + h 0 * log w) (h z / z) z) ∧
      (z.re ≤ 0 → HasDerivAt (fun w => P w + h 0 * log (-w)) (h z / z) z) := by
  obtain ⟨P, hP⟩ := primitive o c h0
    ((Complex.differentiableOn_dslope (o.mem_nhds h0)).mpr d)
  refine ⟨P, fun z hz nz => ?_⟩
  have e : h z / z = dslope h 0 z + h 0 * z⁻¹ := by
    rw [dslope_of_ne _ nz, slope_def_field]
    field_simp
    ring
  rw [e]
  refine ⟨fun hx => (hP z hz).add ((hasDerivAt_log (slit nz hx)).const_mul _), fun hx => ?_⟩
  have H := (hasDerivAt_log (slit (neg_ne_zero.mpr nz) (by simpa using hx))).comp z
    (hasDerivAt_neg z)
  refine (hP z hz).add ((H.const_mul (h 0)).congr_deriv ?_)
  rw [inv_neg, neg_mul_neg, mul_one]

lemma halfTurn (hR : 0 < R) : log (R * I) - log (-(R * I)) = Real.pi * I := by
  rw [← mul_neg, log_ofReal_mul hR I_ne_zero, log_ofReal_mul hR (neg_ne_zero.mpr I_ne_zero),
    log_I, log_neg_I]
  ring

lemma quotient_cont {h : ℂ → ℂ} (d : ContinuousOn h A) (n : ∀ z ∈ A, z ≠ 0) :
    ContinuousOn (fun z => h z / z) A := d.div continuousOn_id n

lemma delta_nonneg (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2) :
    0 ≤ R * Real.sin α :=
  (mul_pos hR (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))).le

/-- nt.analytic.newman.proof, step 1, for a holomorphic `h` on a convex open set that contains
`K`: the integral of `h(z)/z` along `C = C₊ + C₋` is `2πi h(0)`. -/
theorem residue (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2) (o : IsOpen V)
    (c : Convex ℝ V) (hK : K R (R * Real.sin α) ⊆ V) {h : ℂ → ℂ} (d : DifferentiableOn ℂ h V) :
    arc R (fun z => h z / z) + left R α (fun z => h z / z) = 2 * Real.pi * I * h 0 := by
  have hδ := delta_nonneg hR h0 h1
  obtain ⟨P, hP⟩ := split o c (hK ⟨by simpa using hR.le, by simpa using hδ⟩) d
  have sub : {z : ℂ | ‖z‖ = |R| ∧ 0 ≤ R * z.re} ⊆ {z | z ∈ V ∧ 0 ≤ z.re ∧ z ≠ 0} := by
    rintro z ⟨hz, hx⟩
    rw [abs_of_pos hR] at hz
    have hx := nonneg_of_mul_nonneg_right hx hR
    exact ⟨hK ⟨hz.le, by linarith⟩, hx, norm_ne_zero_iff.mp (hz ▸ hR.ne')⟩
  rw [arc_eq (F := fun w => P w + h 0 * log w)
      (fun z hz hx => (hP z (sub ⟨hz, hx⟩).1 (sub ⟨hz, hx⟩).2.2).1 (sub ⟨hz, hx⟩).2.1)
      (quotient_cont (d.continuousOn.mono fun z hz => (sub hz).1) fun z hz => (sub hz).2.2),
    left_eq hR h0 h1 (F := fun w => P w + h 0 * log (-w))
      (fun z hz => (hP z (hK hz.1) hz.2.2).2 hz.2.1)
      (quotient_cont (d.continuousOn.mono fun z hz => hK hz.1) fun z hz => hz.2.2)]
  rw [neg_neg]
  linear_combination 2 * h 0 * halfTurn hR

/-- nt.analytic.newman.proof, step 3. For an entire function `h` the path `C₋` may be replaced
by the left half circle in the integral of `h(z)/z`. -/
theorem deform (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2) {h : ℂ → ℂ}
    (d : Differentiable ℂ h) :
    left R α (fun z => h z / z) = arc (-R) (fun z => h z / z) := by
  obtain ⟨P, hP⟩ := split isOpen_univ convex_univ (mem_univ 0) d.differentiableOn
  have sub {z : ℂ} (hz : ‖z‖ = |-R|) (hx : 0 ≤ -R * z.re) : z ≠ 0 ∧ z.re ≤ 0 := by
    rw [abs_neg, abs_of_pos hR] at hz
    exact ⟨norm_ne_zero_iff.mp (hz ▸ hR.ne'), by nlinarith⟩
  rw [arc_eq (F := fun w => P w + h 0 * log (-w))
      (fun z hz hx => (hP z (mem_univ _) (sub hz hx).1).2 (sub hz hx).2)
      (quotient_cont d.continuous.continuousOn fun z hz => (sub hz.1 hz.2).1),
    left_eq hR h0 h1 (F := fun w => P w + h 0 * log (-w))
      (fun z hz => (hP z (mem_univ _) hz.2.2).2 hz.2.1)
      (quotient_cont d.continuous.continuousOn fun z hz => hz.2.2)]
  simp only [ofReal_neg, neg_mul, neg_neg]

lemma along_int (hγ : ContDiff ℝ 1 γ) (hA : MapsTo γ (uIcc a b) A) (hu : ContinuousOn u A) :
    ContinuousOn (fun t => deriv γ t * u (γ t)) (uIcc a b) :=
  (hγ.continuous_deriv le_rfl).continuousOn.mul (hu.comp hγ.continuous.continuousOn hA)

lemma along_sub (hγ : ContDiff ℝ 1 γ) (hA : MapsTo γ (uIcc a b) A) {v : ℂ → ℂ}
    (hu : ContinuousOn u A) (hv : ContinuousOn v A) :
    along γ a b (fun z => u z - v z) = along γ a b u - along γ a b v := by
  unfold along
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (along_int hγ hA hu).intervalIntegrable
    (along_int hγ hA hv).intervalIntegrable

/-- On `C₋` the two functions are treated separately. -/
lemma left_sub (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2) {v : ℂ → ℂ}
    (hu : ContinuousOn u (S R (R * Real.sin α))) (hv : ContinuousOn v (S R (R * Real.sin α))) :
    left R α (fun z => u z - v z) = left R α u - left R α v := by
  obtain ⟨p1, p2, p3, -⟩ := pieces hR h0 h1
  rw [left, along_sub (circle_smooth R) p1 hu hv, along_sub (edge_smooth R α) p2 hu hv,
    along_sub (circle_smooth R) p3 hu hv, left, left]
  ring

/-- Dominated convergence along one piece: `|e^{zT}| ≤ 1`, and `e^{zT} → 0` where `Re z < 0`. -/
lemma along_tendsto (hγ : ContDiff ℝ 1 γ) (hA : MapsTo γ (uIcc a b) A) (hu : ContinuousOn u A)
    (h : ∀ z ∈ A, z.re ≤ 0) (h' : ∀ᵐ t : ℝ, t ∈ uIoc a b → (γ t).re < 0) :
    Tendsto (fun T : ℝ => along γ a b (fun z => exp (z * T) * u z)) atTop (𝓝 0) := by
  have c := along_int hγ hA hu
  have z : (0:ℂ) = ∫ _t in a..b, (0:ℂ) := by simp
  rw [z]
  have ne (t T : ℝ) : ‖deriv γ t * (exp (γ t * T) * u (γ t))‖ =
      Real.exp ((γ t).re * T) * ‖deriv γ t * u (γ t)‖ := by
    simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    ring
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖deriv γ t * u (γ t)‖)
  · refine Eventually.of_forall fun T => ?_
    have := along_int hγ hA (u := fun z => exp (z * T) * u z)
      ((by fun_prop : Continuous fun z : ℂ => exp (z * T)).continuousOn.mul hu)
    exact (this.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall fun t ht => ?_
    rw [ne]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (h _ (hA (uIoc_subset_uIcc ht))) hT))
  · exact c.norm.intervalIntegrable
  · filter_upwards [h'] with t ht i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [ne]
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (ht i))).mul_const
      ‖deriv γ t * u (γ t)‖
    simpa using this

/-- nt.analytic.newman.proof, step 3. The integral along `C₋` with the factor `e^{zT}` tends
to `0`. -/
theorem left_tendsto (hR : 0 < R) (h0 : 0 < α) (h1 : α < Real.pi/2)
    (hu : ContinuousOn u (S R (R * Real.sin α))) :
    Tendsto (fun T : ℝ => left R α (fun z => exp (z * T) * u z)) atTop (𝓝 0) := by
  obtain ⟨p1, p2, p3, n1, n2, n3⟩ := pieces hR h0 h1
  have h : ∀ z ∈ S R (R * Real.sin α), z.re ≤ 0 := fun z hz => hz.2.1
  have H := ((along_tendsto (circle_smooth R) p1 hu h (Eventually.of_forall n1)).add
    (along_tendsto (edge_smooth R α) p2 hu h (Eventually.of_forall fun t _ => n2 t))).add
    (along_tendsto (circle_smooth R) p3 hu h (by
      filter_upwards [Measure.ae_ne volume (-(Real.pi/2))] with t ht i using n3 t i ht))
  simp only [add_zero] at H
  exact H

end
end Arche.Lessons.AnalyticPrimes.NewmanContour
