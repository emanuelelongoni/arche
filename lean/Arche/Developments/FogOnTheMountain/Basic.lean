import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

set_option autoImplicit false

/-!
The partial derivatives of the reading `dev.ana.linearise.partials.fog-on-the-mountain`, the ground
of its first page, and the estimate along one edge.

The plane is `ℝ × ℝ`. A map from an open part `U` of the plane is a map on the whole plane whose
values outside `U` are never used.
-/

namespace Arche.Developments.FogOnTheMountain

open Filter Topology

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `∂ₓf(a, b)` exists and is `p`: the limit of `(f(a + t, b) - f(a, b)) / t`. -/
def HasPartialX (f : ℝ × ℝ → W) (a b : ℝ) (p : W) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (a + t, b) - f (a, b))) (𝓝[≠] 0) (𝓝 p)

/-- `∂ᵧf(a, b)` exists and is `q`: the limit of `(f(a, b + t) - f(a, b)) / t`. -/
def HasPartialY (f : ℝ × ℝ → W) (a b : ℝ) (q : W) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (a, b + t) - f (a, b))) (𝓝[≠] 0) (𝓝 q)

theorem HasPartialX.unique {f : ℝ × ℝ → W} {a b : ℝ} {p p' : W} (h : HasPartialX f a b p)
    (h' : HasPartialX f a b p') : p = p' := tendsto_nhds_unique h h'

theorem HasPartialY.unique {f : ℝ × ℝ → W} {a b : ℝ} {q q' : W} (h : HasPartialY f a b q)
    (h' : HasPartialY f a b q') : q = q' := tendsto_nhds_unique h h'

/-- To find `∂ₓf` one treats `y` as a fixed number. -/
theorem hasPartialX_iff {f : ℝ × ℝ → W} {a b : ℝ} {p : W} :
    HasPartialX f a b p ↔ HasDerivAt (fun x => f (x, b)) p a := by
  rw [hasDerivAt_iff_tendsto_slope_zero, HasPartialX]

/-- To find `∂ᵧf` one treats `x` as a fixed number. -/
theorem hasPartialY_iff {f : ℝ × ℝ → W} {a b : ℝ} {q : W} :
    HasPartialY f a b q ↔ HasDerivAt (fun y => f (a, y)) q b := by
  rw [hasDerivAt_iff_tendsto_slope_zero, HasPartialY]

/-- The linear map `(h, k) ↦ h p + k q`. -/
noncomputable def lin (p q : W) : ℝ × ℝ →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q

theorem lin_apply (p q : W) (h k : ℝ) : lin p q (h, k) = h • p + k • q := by simp [lin]

/-- One edge: if the velocity of `g` between `0` and `t` differs from `w` by at most `ε`, then
`u(s) = g(s) - s w` has at most the speed `ε`, and `u(t)` and `u(0)` have at most the distance
`ε |t|`. -/
theorem edge {g q : ℝ → W} {w : W} {t ε : ℝ} (hg : ∀ s, |s| ≤ |t| → HasDerivAt g (q s) s)
    (hw : ∀ s, |s| ≤ |t| → ‖q s - w‖ ≤ ε) : ‖g t - g 0 - t • w‖ ≤ ε * |t| := by
  have small : ∀ s ∈ Set.uIcc 0 t, |s| ≤ |t| := fun s hs => by
    simpa using Set.abs_sub_left_of_mem_uIcc hs
  have key := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => g s - s • w) (f' := fun s => q s - w) (C := ε)
    (fun s hs => ((hg s (small s hs)).sub
      (by simpa using (hasDerivAt_id s).smul_const w)).hasDerivWithinAt)
    (fun s hs => hw s (small s hs)) Set.left_mem_uIcc Set.right_mem_uIcc
  have e : g t - t • w - (g 0 - (0 : ℝ) • w) = g t - g 0 - t • w := by rw [zero_smul]; abel
  rw [e, sub_zero, Real.norm_eq_abs] at key
  exact key

/-- Two edges with small errors make a derivative. -/
theorem hasFDerivAt_of_edges {f : ℝ × ℝ → W} {a b : ℝ} {p q : W}
    (H : ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ →
      ‖f (a + h, b + k) - f (a + h, b) - k • q‖ ≤ ε * |k| ∧
      ‖f (a + h, b) - f (a, b) - h • p‖ ≤ ε * |h|) :
    HasFDerivAt f (lin p q) (a, b) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, d0, hδ⟩ := H (c / 2) (half_pos hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) d0] with ⟨h, k⟩ hh
  rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff] at hh
  obtain ⟨h2, h1⟩ := hδ h k hh.1 hh.2
  have e : f ((a, b) + (h, k)) - f (a, b) - lin p q (h, k) =
      (f (a + h, b + k) - f (a + h, b) - k • q) + (f (a + h, b) - f (a, b) - h • p) := by
    rw [lin_apply, Prod.mk_add_mk]; abel
  have n1 : |h| ≤ ‖(h, k)‖ := le_max_left _ _
  have n2 : |k| ≤ ‖(h, k)‖ := le_max_right _ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith

end

/-! ### The ground -/

open Classical in
/-- The height of the ground: `xy / (x² + y²)`, and `0` at `(0, 0)`. -/
noncomputable def ground (v : ℝ × ℝ) : ℝ :=
  if v = 0 then 0 else v.1 * v.2 / (v.1 ^ 2 + v.2 ^ 2)

/-- In Lean `0 / 0 = 0`, so the quotient gives the right value at the tent too. -/
theorem ground_eq (x y : ℝ) : ground (x, y) = x * y / (x ^ 2 + y ^ 2) := by
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h; simp [ground]
  · simp [ground, h]

/-- The denominator is not `0` away from the tent. -/
theorem denominator {x y : ℝ} (h : (x, y) ≠ (0, 0)) : x ^ 2 + y ^ 2 ≠ 0 := by
  intro q
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact h (by rw [hx, hy])

theorem ground_partialX {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    HasPartialX ground x y (y * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) := by
  rw [hasPartialX_iff]
  simp only [ground_eq]
  have h1 := ((hasDerivAt_id' x).mul_const y).fun_div
    ((hasDerivAt_pow 2 x).add_const (y ^ 2)) (denominator h)
  exact h1.congr_deriv (by congr 1; push_cast; ring)

theorem ground_partialY {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    HasPartialY ground x y (x * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) := by
  rw [hasPartialY_iff]
  simp only [ground_eq]
  have h1 := ((hasDerivAt_id' y).const_mul x).fun_div
    ((hasDerivAt_pow 2 y).const_add (x ^ 2)) (denominator h)
  exact h1.congr_deriv (by congr 1; push_cast; ring)

/-- At the tent both walks are level. -/
theorem ground_tent : HasPartialX ground 0 0 0 ∧ HasPartialY ground 0 0 0 := by
  constructor <;> simp [HasPartialX, HasPartialY, ground_eq]

end Arche.Developments.FogOnTheMountain
