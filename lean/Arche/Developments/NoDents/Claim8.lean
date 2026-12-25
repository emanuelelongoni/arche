import Arche.Lessons.First.W5Near.MissingFunction

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.near.unit-ball.no-dents`, stated in the section
"Where they disagree".

`C(I, ℝ)` is the vector space of the continuous functions on `I = [0,1]`. The height is Mathlib's
norm `‖f‖` and the area is `MissingFunction.intNorm f`; the first two lines of the theorem say which
numbers these are.
-/

open Arche.Lessons.First.W5Near.MissingFunction
open Filter Topology

/-- The argument of the text. A limit `g` for the height would have the area `0`, because the area
is never larger than the height. So `g = 0`. But the height of `g` would be `1`. -/
theorem no_selection {φ : ℕ → ℕ} (hφ : StrictMono φ) (g : C(I, ℝ)) :
    ¬ Tendsto (fun k => ‖power (φ k) - g‖) atTop (𝓝 0) := by
  intro h
  have area : intNorm g ≤ 0 := by
    have a : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ge_of_tendsto' (by simpa using h.add a) fun k => ?_
    have t := intNorm_isNorm.add_le (g - power (φ k)) (power (φ k))
    have s := int_le_max (g - power (φ k))
    rw [sub_add_cancel, power_int] at t
    rw [norm_sub_rev] at s
    simp only [one_div] at t ⊢
    linarith
  have g0 : g = 0 := intNorm_isNorm.eq_zero g (le_antisymm area (intNorm_isNorm.nonneg g))
  simp only [g0, sub_zero, power_max] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- The claim `m8`. -/
theorem certificate :
    -- the height is the largest value of `|f|`
    (∀ f : C(I, ℝ), IsGreatest (Set.range fun x => |f x|) ‖f‖) ∧
    -- the area is the integral of `|f|` from `0` to `1`
    (∀ (f : C(I, ℝ)) (F : ℝ → ℝ), (∀ x : I, F x = f x) → intNorm f = ∫ x in (0 : ℝ)..1, |F x|) ∧
    -- both are norms, and the second is at most the first
    IsNorm (fun f : C(I, ℝ) => ‖f‖) ∧ IsNorm intNorm ∧ (∀ f : C(I, ℝ), intNorm f ≤ ‖f‖) ∧
    -- `xⁿ` has the height `1` and the area `1/(n+1)`
    (∀ (n : ℕ) (x : I), power n x = (x : ℝ) ^ n) ∧
    (∀ n : ℕ, ‖power n‖ = 1 ∧ intNorm (power n) = 1 / (n + 1)) ∧
    -- no subsequence converges for the height
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ g : C(I, ℝ),
      ¬ Tendsto (fun k => ‖power (φ k) - g‖) atTop (𝓝 0) := by
  refine ⟨maxNorm_isGreatest, fun f F hF => ?_, maxNorm_isNorm, intNorm_isNorm, int_le_max,
    fun _ _ => rfl, fun n => ⟨power_max n, power_int n⟩, fun φ hφ g => no_selection hφ g⟩
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [ext_of_mem f hx, ← hF ⟨x, hx⟩]

end Arche.Developments.NoDents.Claim8
