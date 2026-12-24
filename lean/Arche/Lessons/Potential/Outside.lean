import Arche.Lessons.Potential.Kelvin
import Arche.Lessons.Potential.Removable

/-!
# Behaviour of a harmonic function far away

`|x| → ∞` is the filter `Bornology.cobounded`.
-/

open Metric Set Filter Bornology
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Outside
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Ball
open Arche.Lessons.Potential.Kelvin Arche.Lessons.Potential.Removable
variable {n : ℕ} {u : E n → ℝ}

/-- The inversion carries the outside of the unit ball to the punctured unit ball. -/
lemma image : star '' {x : E n | 1 < ‖x‖} = B n \ {0} := by
  ext x
  rw [starImage fun x hx => norm_pos_iff.mp (one_pos.trans (show 1 < ‖x‖ from hx))]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨?_, h⟩
    have k' : 1 < ‖star x‖ := k
    rw [starNorm, one_lt_inv₀ (norm_pos_iff.mpr h)] at k'
    simpa using k'
  · rintro ⟨h, k⟩
    refine ⟨k, ?_⟩
    change 1 < ‖star x‖
    rw [starNorm, one_lt_inv₀ (norm_pos_iff.mpr k)]
    simpa using h

/-- `|x*| → ∞` for `x → 0`. -/
lemma starFar : Tendsto (star (n := n)) (𝓝[≠] 0) (cobounded (E n)) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [starNorm]
  exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero

/-- `x* → 0` for `|x| → ∞`. -/
lemma starNear : Tendsto (star (n := n)) (cobounded (E n)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [starNorm]
  exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop

/-- x.ana.potential.outside.solution, Step 1. Kelvin's transform of `u` is harmonic in the
punctured unit ball and has a harmonic extension to the unit ball. -/
theorem transform (hn : 3 ≤ n) (hu : Harm {x : E n | 1 < ‖x‖} u)
    (lim : Tendsto u (cobounded (E n)) (𝓝 0)) :
    Harm (B n \ {0}) (K u) ∧ Extends (B n) 0 (K u) := by
  have h : Harm (B n \ {0}) (K u) := by
    rw [← image]
    exact harmK (fun x hx => norm_pos_iff.mp (one_pos.trans (show 1 < ‖x‖ from hx))) hu
  refine ⟨h, growth (by omega) isOpen_ball (mem_ball_self one_pos) h ?_⟩
  refine (lim.comp starFar).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nz : ‖x‖ ^ (2 - (n : ℤ)) ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [sub_zero, sing, ite_eq_right (by omega), K, mul_div_cancel_left₀ _ nz]
  rfl

/-- x.ana.potential.outside.solution. The limit exists and is finite, and it is the value at the
origin of the harmonic extension of Kelvin's transform. -/
theorem outside (hn : 3 ≤ n) (hu : Harm {x : E n | 1 < ‖x‖} u)
    (lim : Tendsto u (cobounded (E n)) (𝓝 0)) :
    (∃ L : ℝ, Tendsto (fun x => ‖x‖ ^ (n - 2) * u x) (cobounded (E n)) (𝓝 L)) ∧
    ∃ w, Harm (B n) w ∧ EqOn w (K u) (B n \ {0}) ∧
      Tendsto (fun x => ‖x‖ ^ (n - 2) * u x) (cobounded (E n)) (𝓝 (w 0)) := by
  obtain ⟨w, hw, ew⟩ := (transform hn hu lim).2
  have t : Tendsto (fun x => ‖x‖ ^ (n - 2) * u x) (cobounded (E n)) (𝓝 (w 0)) := by
    have c := ((hw 0 (mem_ball_self one_pos)).1.continuousAt.tendsto).comp (starNear (n := n))
    refine c.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with x hx
    have nx : x ≠ 0 := norm_pos_iff.mp (one_pos.trans hx)
    have m : star x ∈ B n \ {0} := image ▸ mem_image_of_mem _ hx
    -- part (a) of Kelvin's theorem: `u(x) = |x|^(2-n) w(x*)`
    have a : u x = ‖x‖ ^ (2 - (n : ℤ)) * w (star x) := by
      rw [ew m, ← twice u nx]
      rfl
    have p : ‖x‖ ^ (n - 2) * ‖x‖ ^ (2 - (n : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (norm_ne_zero_iff.mpr nx),
        show ((n - 2 : ℕ) : ℤ) + (2 - n) = 0 by omega, zpow_zero]
    rw [a, ← mul_assoc, p, one_mul]
    rfl
  exact ⟨⟨_, t⟩, w, hw, ew, t⟩

end Arche.Lessons.Potential.Outside
