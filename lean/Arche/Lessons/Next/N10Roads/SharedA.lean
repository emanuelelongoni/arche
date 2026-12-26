import Arche.Lessons.Curves.Curvature

/-! Roads: plane curves parametrised by arc length, with an angle and a curvature. -/

namespace Arche.Lessons.Next.N10Roads.SharedA
open Set Complex Filter
open Arche.Lessons.Curves.Curvature (U unit)
noncomputable section

/-- On `S` the curve `γ` has the velocity `(cos θ, sin θ)` and the curvature `κ = θ'`. -/
structure Road (S : Set ℝ) (γ : ℝ → ℂ) (θ κ : ℝ → ℝ) : Prop where
  vel : ∀ s ∈ S, HasDerivWithinAt γ (U (θ s)) S s
  ang : ∀ s ∈ S, HasDerivWithinAt θ (κ s) S s

/-- The unit normal vector to the left of the direction with the angle `a`. -/
def N (a : ℝ) : ℂ := I * U a

lemma U_add (a b : ℝ) : U (a + b) = U a * U b := by
  simp [U, add_mul, exp_add]

lemma U_ne (a : ℝ) : U a ≠ 0 := exp_ne_zero _

lemma U_cont : Continuous U := by unfold U; fun_prop

lemma U_zero : U 0 = 1 := by simp [U]

lemma U_re (a : ℝ) : (U a).re = Real.cos a := by simp [U, exp_mul_I, ← ofReal_cos]

lemma U_im (a : ℝ) : (U a).im = Real.sin a := by simp [U, exp_mul_I, ← ofReal_sin]

lemma U_eq (a b : ℝ) : U a = U b ↔ ∃ m : ℤ, a = b + m * (2 * Real.pi) := by
  rw [← Circle.exp_eq_exp]
  exact ⟨fun h => Circle.ext h, fun h => congrArg (fun z : Circle => (z : ℂ)) h⟩

lemma U_one (a : ℝ) : U a = 1 ↔ ∃ m : ℤ, a = m * (2 * Real.pi) := by
  rw [← U_zero, U_eq]; simp

lemma U_turn (a : ℝ) (m : ℤ) : U (a + m * (2 * Real.pi)) = U a := (U_eq _ _).2 ⟨m, rfl⟩

lemma N_norm (a : ℝ) : ‖N a‖ = 1 := by simp [N, unit]

lemma U_deriv {S : Set ℝ} {θ : ℝ → ℝ} {k s : ℝ} (h : HasDerivWithinAt θ k S s) :
    HasDerivWithinAt (fun x => U (θ x)) (k • N (θ s)) S s := by
  have d := (h.ofReal_comp.mul_const I).cexp
  rw [show k • N (θ s) = exp (θ s * I) * (k * I) by rw [real_smul, N, U]; ring]
  exact d

/-- The formula `N' = -κ γ'` of `geo.curves.curvature`. -/
lemma N_deriv {S : Set ℝ} {θ : ℝ → ℝ} {k s : ℝ} (h : HasDerivWithinAt θ k S s) :
    HasDerivWithinAt (fun x => N (θ x)) ((-k) • U (θ s)) S s := by
  have d := (U_deriv h).const_mul I
  rw [show (-k) • U (θ s) = I * k • N (θ s) by
    simp only [real_smul, ofReal_neg, N]
    linear_combination -(↑k * U (θ s)) * I_sq]
  exact d

variable {γ δ : ℝ → ℂ} {θ φ κ : ℝ → ℝ}

lemma Road.v (h : Road univ γ θ κ) (s : ℝ) : HasDerivAt γ (U (θ s)) s :=
  hasDerivWithinAt_univ.1 (h.vel s trivial)

lemma Road.a (h : Road univ γ θ κ) (s : ℝ) : HasDerivAt θ (κ s) s :=
  hasDerivWithinAt_univ.1 (h.ang s trivial)

lemma Road.cont (h : Road univ γ θ κ) : Continuous γ :=
  continuous_iff_continuousAt.2 fun s => (h.v s).continuousAt

lemma Road.mono {S R : Set ℝ} (h : Road S γ θ κ) (hR : R ⊆ S) : Road R γ θ κ :=
  ⟨fun s hs => (h.vel s (hR hs)).mono hR, fun s hs => (h.ang s (hR hs)).mono hR⟩

lemma Road.angle (h : Road univ γ θ κ) (hc : Continuous κ) (s t : ℝ) :
    θ t - θ s = ∫ x in s..t, κ x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.a x)
    (hc.intervalIntegrable s t)).symm

lemma Road.shift (h : Road univ γ θ κ) (c : ℝ) :
    Road univ (fun s => γ (s + c)) (fun s => θ (s + c)) (fun s => κ (s + c)) :=
  ⟨fun s _ => ((h.v (s + c)).comp_add_const s c).hasDerivWithinAt,
    fun s _ => ((h.a (s + c)).comp_add_const s c).hasDerivWithinAt⟩

/-- The road run through backwards. -/
lemma Road.reverse (h : Road univ γ θ κ) :
    Road univ (fun s => γ (-s)) (fun s => θ (-s) + Real.pi) (fun s => -κ (-s)) := by
  refine ⟨fun s _ => ?_, fun s _ => ?_⟩
  · have d := (h.v (-s)).scomp s (hasDerivAt_neg s)
    have e : U (θ (-s) + Real.pi) = (-1 : ℝ) • U (θ (-s)) := by
      rw [U_add, show U Real.pi = -1 from exp_pi_mul_I]; simp
    rw [e]; exact d.hasDerivWithinAt
  · have d := ((h.a (-s)).scomp s (hasDerivAt_neg s)).add_const Real.pi
    rw [show (-1 : ℝ) • κ (-s) = -κ (-s) by simp] at d
    exact d.hasDerivWithinAt

/-- `geo.curves.curvature` for `s ≥ 0`: curvature, starting point and direction fix the road. -/
lemma Road.unique_right (h : Road univ γ θ κ) (h' : Road univ δ φ κ) (hc : Continuous κ)
    (h0 : γ 0 = δ 0) (hd : U (θ 0) = U (φ 0)) {s : ℝ} (hs : 0 ≤ s) : γ s = δ s := by
  obtain ⟨m, hm⟩ := (U_eq _ _).1 hd
  obtain ⟨_, _, hu⟩ := Curves.Curvature.reconstruct (L := s + 1) (by linarith) κ
    hc.continuousOn (γ 0) (θ 0)
  have a := hu γ ⟨rfl, θ, rfl, fun x _ => ⟨(h.a x).hasDerivWithinAt, (h.v x).hasDerivWithinAt⟩⟩
  have b := hu δ ⟨h0.symm, fun x => φ x + m * (2 * Real.pi), hm.symm, fun x _ =>
    ⟨((h'.a x).add_const _).hasDerivWithinAt, by
      rw [U_turn]; exact (h'.v x).hasDerivWithinAt⟩⟩
  have hs' : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
  rw [a hs', b hs']

/-- `geo.curves.curvature` on the whole line, with the reversed roads for `s < 0`. -/
lemma Road.unique (h : Road univ γ θ κ) (h' : Road univ δ φ κ) (hc : Continuous κ)
    (h0 : γ 0 = δ 0) (hd : U (θ 0) = U (φ 0)) (s : ℝ) : γ s = δ s := by
  rcases le_total 0 s with hs | hs
  · exact h.unique_right h' hc h0 hd hs
  · have := h.reverse.unique_right h'.reverse (by fun_prop) (by simpa using h0)
      (by simp only [neg_zero, U_add, hd]) (neg_nonneg.2 hs)
    simpa using this

/-- A road with a given continuous curvature exists. -/
lemma exists_road (hc : Continuous κ) (p : ℂ) (a : ℝ) :
    ∃ γ θ, Road univ γ θ κ ∧ γ 0 = p ∧ θ 0 = a := by
  let θ := fun s => a + ∫ u in (0 : ℝ)..s, κ u
  have ht (s) : HasDerivAt θ (κ s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add a
  have hU : Continuous fun s => U (θ s) :=
    U_cont.comp (continuous_iff_continuousAt.2 fun s => (ht s).continuousAt)
  exact ⟨fun s => p + ∫ u in (0 : ℝ)..s, U (θ u), θ,
    ⟨fun s _ => ((intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable 0 s)
      (hU.stronglyMeasurableAtFilter _ _) hU.continuousAt).const_add p).hasDerivWithinAt,
      fun s _ => (ht s).hasDerivWithinAt⟩, by simp, by simp [θ]⟩

/-- A period of a road is a period of its direction. -/
lemma Road.dir_periodic (h : Road univ γ θ κ) {P : ℝ} (hP : Function.Periodic γ P) (s : ℝ) :
    U (θ (s + P)) = U (θ s) := by
  have d := (h.shift P).v s
  rw [show (fun s => γ (s + P)) = γ from funext hP] at d
  exact d.unique (h.v s)

/-- A period of a road is a period of its curvature. -/
lemma Road.curv_periodic (h : Road univ γ θ κ) {P : ℝ} (hP : Function.Periodic γ P) :
    Function.Periodic κ P := by
  intro s
  have d := hasDerivWithinAt_univ.1 (U_deriv ((h.shift P).ang s trivial))
  rw [show (fun s => U (θ (s + P))) = fun s => U (θ s) from funext (h.dir_periodic hP)] at d
  have e := d.unique (hasDerivWithinAt_univ.1 (U_deriv (h.ang s trivial)))
  simp only [N, h.dir_periodic hP] at e
  exact smul_left_injective ℝ (mul_ne_zero I_ne_zero (U_ne (θ s))) e

/-- A curve in the plane from its two coordinates. -/
lemma pair {f g : ℝ → ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => (⟨f s, g s⟩ : ℂ)) ⟨f', g'⟩ s := by
  have := hf.ofReal_comp.add (hg.ofReal_comp.mul_const I)
  convert this using 1
  · funext s; exact Complex.mk_eq_add_mul_I _ _
  · exact Complex.mk_eq_add_mul_I _ _

/-- The length of the part of a curve between the parameters `a ≤ b`. -/
def length (γ : ℝ → ℂ) (a b : ℝ) : ℝ := ∫ s in a..b, ‖derivWithin γ (Icc a b) s‖

/-- The length is the integral of the norm of the velocity. -/
lemma length_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {w : ℝ → ℂ}
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt γ (w s) (Icc a b) s)
    (hf : ∀ s ∈ Icc a b, ‖w s‖ = f s) : length γ a b = ∫ s in a..b, f s := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hab.le] at hs
  simp only [(hd s hs).derivWithin (uniqueDiffOn_Icc hab s hs), hf s hs]

/-- The main theorem of calculus on a closed interval with one-sided derivatives. -/
lemma ftc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hc : ContinuousOn f' (Icc a b)) : (∫ s in a..b, f' s) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hc.intervalIntegrable_of_Icc hab)

/-- The angle of a road with the curvature `cos s + c`. -/
lemma sway_angle {c : ℝ} (h : Road univ γ θ fun s => Real.cos s + c) (s : ℝ) :
    θ s = θ 0 + (Real.sin s + c * s) := by
  have := h.angle (by fun_prop) 0 s
  rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_cos,
    intervalIntegral.integral_const] at this
  simp only [Real.sin_zero, sub_zero, smul_eq_mul] at this
  linarith

/-- The turn of one period of the curvature `cos s + c`. -/
lemma sway_turn (c : ℝ) : 2 * Real.pi * c = ∫ s in (0 : ℝ)..2 * Real.pi, (Real.cos s + c) := by
  rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_cos, intervalIntegral.integral_const]
  simp

lemma sway_periodic (c : ℝ) : Function.Periodic (fun s => Real.cos s + c) (2 * Real.pi) :=
  fun s => by simp

end
end Arche.Lessons.Next.N10Roads.SharedA
