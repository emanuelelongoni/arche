import Arche.Developments.FogOnTheMountain.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
section "Two walks and a landscape".
-/

namespace Arche.Developments.FogOnTheMountain.Claim1

open Filter Topology

/-- The statement of the block "At least continuous?": a function on the plane with numbers as
values, both of whose partial derivatives exist at every point, is continuous. -/
def Statement : Prop :=
  ∀ f : ℝ × ℝ → ℝ, (∀ a b, (∃ p, HasPartialX f a b p) ∧ ∃ q, HasPartialY f a b q) → Continuous f

theorem diagonal {x : ℝ} (hx : x ≠ 0) : ground (x, x) = 1 / 2 := by
  rw [ground_eq]; field_simp; norm_num

theorem not_continuousAt : ¬ ContinuousAt ground (0, 0) := by
  intro h
  have path : Tendsto (fun x : ℝ => (x, x)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
    ((continuous_id.prodMk continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1 := h.tendsto.comp path
  have h2 : Tendsto (ground ∘ fun x : ℝ => (x, x)) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx => (diagonal hx).symm)
  have := tendsto_nhds_unique h1 h2
  norm_num [ground_eq] at this

theorem partials_exist (a b : ℝ) :
    (∃ p, HasPartialX ground a b p) ∧ ∃ q, HasPartialY ground a b q := by
  by_cases h : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨0, ground_tent.1⟩, 0, ground_tent.2⟩
  · exact ⟨⟨_, ground_partialX h⟩, _, ground_partialY h⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the ground is `xy / (x² + y²)`, with the value `0` at the tent
    (ground (0, 0) = 0 ∧
      ∀ x y : ℝ, (x, y) ≠ (0, 0) → ground (x, y) = x * y / (x ^ 2 + y ^ 2)) ∧
    -- on each ray the height is constant
    (∀ r t : ℝ, 0 < r →
      ground (r * Real.cos t, r * Real.sin t) = Real.cos t * Real.sin t ∧
      Real.cos t * Real.sin t = Real.sin (2 * t) / 2) ∧
    -- on the axes, and on the two diagonals
    (∀ x : ℝ, ground (x, 0) = 0 ∧ ground (0, x) = 0) ∧
    (∀ x : ℝ, x ≠ 0 → ground (x, x) = 1 / 2 ∧ ground (x, -x) = -(1 / 2)) ∧
    -- both partial derivatives exist everywhere, and are `0` at the tent
    (∀ a b, (∃ p, HasPartialX ground a b p) ∧ ∃ q, HasPartialY ground a b q) ∧
    (HasPartialX ground 0 0 0 ∧ HasPartialY ground 0 0 0) ∧
    -- not continuous at the tent, and so without a derivative there
    ¬ ContinuousAt ground (0, 0) ∧ ¬ DifferentiableAt ℝ ground (0, 0) ∧
    -- the statement of the block is false
    ¬ Statement := by
  refine ⟨⟨by simp [ground_eq], fun x y _ => ground_eq x y⟩, fun r t hr => ⟨?_, ?_⟩,
    fun x => by simp [ground_eq], fun x hx => ⟨diagonal hx, ?_⟩, partials_exist, ground_tent,
    not_continuousAt, fun h => not_continuousAt h.continuousAt,
    fun S => not_continuousAt (S ground partials_exist).continuousAt⟩
  · have d : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    rw [ground_eq, d]
    field_simp
  · rw [Real.sin_two_mul]; ring
  · rw [ground_eq]; field_simp; norm_num

end Arche.Developments.FogOnTheMountain.Claim1
