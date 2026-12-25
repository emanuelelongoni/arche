import Arche.Lessons.First.W5Near.SameLimits

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.near.nested.nowhere-to-meet`, stated in the problem
"A complete interval without ends".

Two distances live on one set, so limits, Cauchy sequences and completeness are those of
`SameLimits`, written out for a distance `d`: `Lim d x p` says that `d (x n) p` goes to 0.
-/

namespace Arche.Developments.NowhereToMeet.Claim8

open Filter Topology
open Arche.Lessons.First.W5Near.SameLimits

/-- The open interval from -1 to 1. -/
abbrev J : Type := Set.Ioo (-1 : ℝ) 1

/-- The map `k(u) = u / (1 - |u|)` from the interval to the line. -/
noncomputable def k (u : J) : ℝ := (u : ℝ) / (1 - |(u : ℝ)|)

/-- The usual distance on the interval. -/
def usual (u w : J) : ℝ := |(u : ℝ) - w|

/-- The new distance `d'`. -/
noncomputable def far (u w : J) : ℝ := |k u - k w|

/-- The way back, `h(x) = x / (1 + |x|)`. -/
noncomputable def back (x : ℝ) : J := ⟨squeeze x, abs_lt.1 (abs_squeeze_lt x)⟩

theorem k_back (x : ℝ) : k (back x) = x := unsqueeze_squeeze x

theorem back_k (u : J) : back (k u) = u := Subtype.ext (squeeze_unsqueeze (abs_lt.2 u.2))

theorem k_injective : Function.Injective k := Function.LeftInverse.injective back_k

/-- The claim `m8`. -/
theorem certificate :
    -- `k` takes the interval to the whole line, one to one
    Function.Bijective k ∧
    -- both are distances
    IsDistance usual ∧ IsDistance far ∧
    -- the same sequences converge to the same points
    (∀ (x : ℕ → J) (p : J), Lim usual x p ↔ Lim far x p) ∧
    -- the interval is complete for `d'`, and not for the usual distance
    Complete far ∧ ¬ Complete usual := by
  refine ⟨⟨k_injective, fun x => ⟨back x, k_back x⟩⟩,
    ⟨fun _ _ => abs_nonneg _, fun _ _ => (abs_eq_zero.trans sub_eq_zero).trans Subtype.ext_iff.symm,
      fun _ _ => abs_sub_comm _ _, fun _ _ _ => abs_sub_le _ _ _⟩,
    ⟨fun _ _ => abs_nonneg _, fun _ _ => (abs_eq_zero.trans sub_eq_zero).trans k_injective.eq_iff,
      fun _ _ => abs_sub_comm _ _, fun _ _ _ => abs_sub_le _ _ _⟩, fun x p => ?_, fun x hx => ?_,
    fun h => ?_⟩
  · -- `k` and the way back are continuous
    have e1 : Lim usual x p ↔ Tendsto (fun n => (x n : ℝ)) atTop (𝓝 p) :=
      lim_line (x := fun n => (x n : ℝ))
    have e2 : Lim far x p ↔ Tendsto (fun n => k (x n)) atTop (𝓝 (k p)) :=
      lim_line (x := fun n => k (x n))
    rw [e1, e2]
    refine ⟨fun h => (unsqueeze_continuousAt (abs_lt.2 p.2)).tendsto.comp h, fun h => ?_⟩
    have := (squeeze_continuous.tendsto _).comp h
    have inv : ∀ u : J, squeeze (k u) = u := fun u => squeeze_unsqueeze (abs_lt.2 u.2)
    simpa only [Function.comp_def, inv] using this
  · -- the numbers `k (x n)` settle on the line, which is complete
    obtain ⟨y, hy⟩ := line_complete (fun n => k (x n)) hx
    refine ⟨back y, ?_⟩
    simpa only [Lim, far, line, k_back] using hy
  · -- 1/2, 2/3, 3/4, ... settles for the usual distance, and the end 1 is not in the interval
    obtain ⟨p, hp⟩ := h (fun n => back (count n)) count_cauchy
    have lim : Tendsto (fun n => squeeze (count n)) atTop (𝓝 (p : ℝ)) :=
      lim_line (x := fun n => squeeze (count n)).1 hp
    exact p.2.2.ne (tendsto_nhds_unique lim squeeze_count)

end Arche.Developments.NowhereToMeet.Claim8
