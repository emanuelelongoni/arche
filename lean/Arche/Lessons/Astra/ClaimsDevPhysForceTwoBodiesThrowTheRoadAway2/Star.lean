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
    simpa [eq s] using (dx s).sub ((hasDerivAt_id' s).smul_const (v 0))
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
    fun t T => by simp only [Turn, pair], fun T => by simp only [Function.Periodic, pair]⟩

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
  simp [z, real_inner_self_eq_norm_sq, hv] at h
