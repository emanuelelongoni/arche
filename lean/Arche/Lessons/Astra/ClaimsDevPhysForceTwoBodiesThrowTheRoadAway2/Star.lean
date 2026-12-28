import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Star

open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With masses 1000m and m the common factor m cancels. -/
def centre (s p : ℝ → E) (t : ℝ) : E :=
  (1/1001 : ℝ) • ((1000 : ℝ) • s t + p t)

/-- Return to the same point of the orbit, with no earlier positive return. -/
def Turn (x : ℝ → E) (t T : ℝ) : Prop :=
  0 < T ∧ x (t+T) = x t ∧ ∀ u : ℝ, 0 < u → u < T → x (t+u) ≠ x t

lemma affine {x v : ℝ → E} (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v 0 t) (t : ℝ) : x t = x 0 + t • v 0 := by
  have eq (s : ℝ) : v s = v 0 :=
    is_const_of_deriv_eq_zero (fun r => (dv r).differentiableAt) (fun r => (dv r).deriv) s 0
  have d (s : ℝ) : HasDerivAt (fun r => x r - r • v 0) 0 s := by
    simpa [eq s] using! (dx s).sub ((hasDerivAt_id' s).smul_const (v 0))
  have h := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t 0
  simpa using sub_eq_iff_eq_add.mp (show x t - t • v 0 = x 0 by simpa using h)

lemma scale {s p : ℝ → E} (h : ∀ t, p t = (-1000 : ℝ) • s t) :
    (∀ t, ‖p t‖ = 1000 * ‖s t‖) ∧
    (∀ t u, p t = p u ↔ s t = s u) ∧
    (∀ t T, Turn p t T ↔ Turn s t T) ∧
    (∀ T, Function.Periodic p T ↔ Function.Periodic s T) := by
  have pair (t u : ℝ) : p t = p u ↔ s t = s u := by
    rw [h t, h u]
    exact (smul_right_injective E (by norm_num : (-1000:ℝ) ≠ 0)).eq_iff
  exact ⟨fun t => by rw [h t, norm_smul]; norm_num, pair,
    fun t T => by simp only [Turn, ne_eq, pair], fun T => by simp only [Function.Periodic, pair]⟩

lemma acceleration {x v a : ℝ → E} {r : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t) (dv : ∀ t, HasDerivAt v (a t) t)
    (circle : ∀ t, ‖x t‖ = r) (t : ℝ) (hv : v t ≠ 0) : a t ≠ 0 := by
  have orth (u : ℝ) : ⟪x u, v u⟫ = 0 := by
    have d := (dx u).norm_sq
    simp_rw [circle] at d
    linarith [d.unique (hasDerivAt_const u (r^2))]
  have e := (dx t).inner ℝ (dv t)
  have f : (fun u => ⟪x u,v u⟫) = (fun _ => 0) := funext orth
  rw [f] at e
  intro z
  have h := e.unique (hasDerivAt_const t 0)
  simp [z, hv] at h

/-- The orbits and speeds are measured in the centre-of-mass frame. The
force hypothesis is Newton's third law for the two inertial trajectories. -/
theorem certificate {m r t₀ T : ℝ} (hm : 0 < m) (hr : 0 < r)
    {s p v w a b : ℝ → E}
    (ds : ∀ t, HasDerivAt s (v t) t) (dp : ∀ t, HasDerivAt p (w t) t)
    (dv : ∀ t, HasDerivAt v (a t) t) (dw : ∀ t, HasDerivAt w (b t) t)
    (law : ∀ t, m • b t = -((1000*m) • a t))
    (circle : ∀ t, ‖(p - centre s p) t‖ = r)
    (turn : Turn (p - centre s p) t₀ T) :
    (∀ t, centre s p t = centre s p 0 + t • centre v w 0) ∧
    (∀ t, (p - centre s p) t = (-1000 : ℝ) • (s - centre s p) t) ∧
    (∀ t, 0 < ‖(s - centre s p) t‖ ∧ ‖(s - centre s p) t‖ = r / 1000) ∧
    (∀ t, ‖(v - centre v w) t‖ = ‖(w - centre v w) t‖ / 1000) ∧
    (∀ t u, (p - centre s p) t = (p - centre s p) u ↔
      (s - centre s p) t = (s - centre s p) u) ∧
    (∀ u, Function.Periodic (p - centre s p) u ↔ Function.Periodic (s - centre s p) u) ∧
    (∀ t u, Turn (p - centre s p) t u ↔ Turn (s - centre s p) t u) ∧
    Turn (s - centre s p) t₀ T ∧ ¬ Turn (s - centre s p) t₀ (T/1000) ∧
    (∀ t, ‖m • b t‖ = ‖(1000*m) • a t‖ ∧ ‖b t‖ = 1000 * ‖a t‖) ∧
    (∀ t, (w - centre v w) t ≠ 0 → ‖a t‖ < ‖b t‖) ∧
    ¬ (∀ t, ‖m • b t‖ = 1000 * ‖(1000*m) • a t‖) := by
  have bal (t) : b t = (-1000 : ℝ) • a t := by
    apply smul_right_injective E hm.ne'
    change m • b t = m • ((-1000:ℝ) • a t)
    rw [law, smul_smul, mul_neg, neg_smul, mul_comm m]
  have dc (t) : HasDerivAt (centre s p) (centre v w t) t :=
    (((ds t).const_smul (1000:ℝ)).add (dp t)).const_smul (1/1001:ℝ)
  have du (t) : HasDerivAt (centre v w) 0 t := by
    have e : HasDerivAt (centre v w) (centre a b t) t :=
      (((dv t).const_smul (1000:ℝ)).add (dw t)).const_smul (1/1001:ℝ)
    have z : centre a b t = 0 := by simp [centre, bal t, neg_smul]
    exact z ▸ e
  have rel (x y : ℝ → E) (t : ℝ) :
      (y - centre x y) t = (-1000:ℝ) • (x - centre x y) t := by
    simp only [Pi.sub_apply,centre]
    module
  obtain ⟨len, pair, turns, periods⟩ := scale (rel s p)
  have small : ¬ Turn (s - centre s p) t₀ (T/1000) := by
    intro h
    exact turn.2.2 _ h.1 (by linarith [turn.1]) ((turns _ _).mpr h).2.1
  have ab := (scale bal).1
  have speed (t) (h : (w - centre v w) t ≠ 0) : ‖a t‖ < ‖b t‖ := by
    have nonzero : b t ≠ 0 := acceleration
      (fun u => (dp u).sub (dc u))
      (fun u => by simpa only [sub_zero] using! (dw u).sub (du u)) circle t h
    linarith [ab t, norm_pos_iff.mpr nonzero]
  refine ⟨affine dc du,rel s p,fun t => ?_,fun t => ?_,pair,periods,turns,
    (turns _ _).mp turn,small,fun t => ⟨by rw [law, norm_neg],ab t⟩,speed,?_⟩
  · constructor <;> linarith [circle t, len t]
  · linarith [(scale (rel v w)).1 t]
  · intro ratio
    have stationary (t) : HasDerivAt (p - centre s p) 0 t := by
      have z : (w - centre v w) t = 0 := by
        by_contra hn
        have h := ratio t
        rw [law, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
        have pos : 0 < ‖a t‖ := by linarith [speed t hn, ab t]
        have := mul_pos (by positivity : 0 < 1000*m) pos
        linarith
      rw [Pi.sub_apply] at z
      exact z ▸ (dp t).sub (dc t)
    exact turn.2.2 (T/2) (by linarith [turn.1]) (by linarith [turn.1])
      (is_const_of_deriv_eq_zero (fun t => (stationary t).differentiableAt)
        (fun t => (stationary t).deriv) _ _)

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Star
