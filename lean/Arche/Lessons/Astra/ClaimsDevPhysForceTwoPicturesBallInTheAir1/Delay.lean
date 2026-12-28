import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Delay
set_option autoImplicit false

open Set Filter
open scoped Topology

def Solution (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ ∀ t, HasDerivAt (deriv x) (12 * √|x t|) t

def waitUntil (s : ℝ) (x : ℝ → ℝ) (t : ℝ) := if t ≤ s then 0 else x t

private theorem wait_deriv (s : ℝ) (x v : ℝ → ℝ)
    (dx : ∀ t, HasDerivAt x (v t) t) (hx : x s = 0) (hv : v s = 0) (t : ℝ) :
    HasDerivAt (waitUntil s x) (waitUntil s v t) t := by
  rcases lt_trichotomy t s with h|h|h
  · rw [show waitUntil s v t = 0 by simp [waitUntil, h.le]]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz using ite_eq_left (le_of_lt hz)
  · subst t
    rw [show waitUntil s v s = 0 by simp [waitUntil]]
    have left : HasDerivWithinAt (waitUntil s x) 0 (Iic s) s :=
      (hasDerivAt_const s (0:ℝ)).hasDerivWithinAt.congr
        (fun _ hz => ite_eq_left hz) (ite_eq_left le_rfl)
    have right : HasDerivWithinAt (waitUntil s x) 0 (Ici s) s := by
      rw [← hv]
      apply (dx s).hasDerivWithinAt.congr
      · intro z hz
        rcases (show s ≤ z from hz).eq_or_lt with rfl|hlt
        · simp [waitUntil, hx]
        · exact ite_eq_right hlt.not_ge
      · simp [waitUntil, hx]
    simpa using left.union right
  · rw [show waitUntil s v t = v t by exact ite_eq_right h.not_ge]
    apply (dx t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz using ite_eq_right (not_le_of_gt hz)

private theorem fourth (s : ℝ) : Solution (fun t => (t-s)^4) := by
  have dx (t : ℝ) : HasDerivAt (fun z => (z-s)^4) (4*(t-s)^3) t := by
    simpa using! (((hasDerivAt_id' t).sub_const s).pow 4)
  refine ⟨fun t => (dx t).differentiableAt, fun t => ?_⟩
  rw [show deriv (fun z => (z-s)^4) = fun z => 4*(z-s)^3 by funext z; exact (dx z).deriv]
  rw [abs_of_nonneg (by positivity : 0 ≤ (t-s)^4),
    show (t-s)^4 = ((t-s)^2)^2 by ring, sqrt_sq (sq_nonneg _)]
  convert ((((hasDerivAt_id' t).sub_const s).pow 3).const_mul 4) using 1
  norm_num
  ring

private theorem fourth_zero (s : ℝ) : deriv (fun z => (z-s)^4) s = 0 := by
  have hd : HasDerivAt (fun z => (z-s)^4) 0 s := by
    simpa using! (((hasDerivAt_id' s).sub_const s).pow 4)
  exact hd.deriv

private theorem delayed (s : ℝ) : Solution (waitUntil s (fun t => (t-s)^4)) := by
  let x := fun t => (t-s)^4
  have hx : Solution x := fourth s
  have h0 : x s = 0 := by simp [x]
  have hv : deriv x s = 0 := fourth_zero s
  have dx := wait_deriv s x (deriv x) (fun t => (hx.1 t).hasDerivAt) h0 hv
  refine ⟨fun t => (dx t).differentiableAt, fun t => ?_⟩
  rw [show deriv (waitUntil s x) = waitUntil s (deriv x) by funext z; exact (dx z).deriv]
  have dv := wait_deriv s (deriv x) (fun z => 12 * √|x z|) hx.2 hv (by simp [h0]) t
  by_cases h : t ≤ s <;> simpa [waitUntil, h, x] using dv

def StartsAtRest (x : ℝ → ℝ) : Prop := x 0 = 0 ∧ deriv x 0 = 0

theorem certificate :
    (Solution (fun _ => 0) ∧ StartsAtRest (fun _ => 0)) ∧
    (Solution (fun t => t^4) ∧ StartsAtRest (fun t => t^4)) ∧
    (∀ s : ℝ, Solution (fun t => if t ≤ s then 0 else (t-s)^4)) ∧
    ¬ ∃ K : ℝ, ∀ h ∈ Ioo (0:ℝ) 1, 12 * √h ≤ K*h := by
  refine ⟨⟨⟨differentiable_const _, ?_⟩, by simp [StartsAtRest]⟩, ?_, delayed, ?_⟩
  · intro t
    simpa using hasDerivAt_const t (0:ℝ)
  · simpa [StartsAtRest] using And.intro (fourth 0) (fourth_zero 0)
  · rintro ⟨K,hK⟩
    let a := |K| + 2
    have ha : 1 < a := by unfold a; linarith [abs_nonneg K]
    have hp : 0 < a := by linarith
    have hi := hK ((1/a)^2) ⟨by positivity, by
      have := (div_lt_one hp).2 ha
      nlinarith [show 0 < 1/a by positivity]⟩
    rw [sqrt_sq (by positivity)] at hi
    field_simp at hi
    unfold a at hi
    linarith [le_abs_self K, abs_nonneg K]

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Delay
