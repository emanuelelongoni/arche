import Arche.Developments.FogOnTheMountain.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
problem "Which tents are smooth at the tip?".
-/

namespace Arche.Developments.FogOnTheMountain.Claim7

open Filter Topology

open Classical in
/-- The function `x³ / (x² + y²)`, with the value `0` at `(0, 0)`. -/
noncomputable def cone (v : ℝ × ℝ) : ℝ := if v = 0 then 0 else v.1 ^ 3 / (v.1 ^ 2 + v.2 ^ 2)

theorem cone_eq (x y : ℝ) : cone (x, y) = x ^ 3 / (x ^ 2 + y ^ 2) := by
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h; simp [cone]
  · simp [cone, h]

theorem cone_smul (t : ℝ) (v : ℝ × ℝ) : cone (t • v) = t • cone v := by
  obtain ⟨x, y⟩ := v
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cone]
  rw [Prod.smul_mk, cone_eq, cone_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (t * x) ^ 3 = t ^ 2 * (t * x ^ 3) by ring,
    show (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht), mul_div_assoc]

theorem cone_le (x y : ℝ) : |cone (x, y)| ≤ |x| := by
  rw [cone_eq, abs_div, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
  refine div_le_of_le_mul₀ (by positivity) (abs_nonneg x) ?_
  rw [show |x ^ 3| = |x| * x ^ 2 by rw [pow_succ', abs_mul, abs_pow, sq_abs]]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (abs_nonneg x)

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f : V → W}

/-- The quotient along `v` is `f v` for every `t ≠ 0`. -/
theorem quotient (hf : ∀ (t : ℝ) (x : V), f (t • x) = t • f x) (v : V) {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ • (f (t • v) - f 0) = f v := by
  have h0 : f 0 = 0 := by simpa using hf 0 0
  rw [h0, sub_zero, hf, inv_smul_smul₀ ht]

theorem slope (hf : ∀ (t : ℝ) (x : V), f (t • x) = t • f x) (v : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (t • v) - f 0)) (𝓝[≠] 0) (𝓝 (f v)) :=
  tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (quotient hf v ht).symm)

/-- A derivative at `0` has the values of `f`. -/
theorem derivative_eq (hf : ∀ (t : ℝ) (x : V), f (t • x) = t • f x) {D : V →L[ℝ] W}
    (hD : HasFDerivAt f D 0) (v : V) : D v = f v := by
  have h : HasDerivAt (fun t : ℝ => f (0 + t • v)) (D v) 0 := hD.hasLineDerivAt v
  have h' := hasDerivAt_iff_tendsto_slope_zero.mp h
  simp only [zero_add, zero_smul] at h'
  exact tendsto_nhds_unique h' (slope hf v)

theorem differentiable_iff (hf : ∀ (t : ℝ) (x : V), f (t • x) = t • f x) :
    DifferentiableAt ℝ f 0 ↔ IsBoundedLinearMap ℝ f := by
  constructor
  · rintro ⟨D, hD⟩
    rw [← funext (derivative_eq hf hD)]
    exact D.isBoundedLinearMap
  · intro h
    exact h.differentiableAt

end

/-- The claim `m7`. -/
theorem certificate :
    (∀ (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (f : V → W), (∀ (t : ℝ) (x : V), f (t • x) = t • f x) →
      -- the slope at `0` along `v` is `f v`
      (∀ v, Tendsto (fun t : ℝ => t⁻¹ • (f (t • v) - f 0)) (𝓝[≠] 0) (𝓝 (f v))) ∧
      -- differentiable at `0` if and only if linear and bounded
      (DifferentiableAt ℝ f 0 ↔ IsBoundedLinearMap ℝ f) ∧
      -- and then `f` is its own derivative
      ∀ D : V →L[ℝ] W, HasFDerivAt f D 0 → ∀ v, D v = f v) ∧
    -- the example belongs to this family
    (cone (0, 0) = 0 ∧
      (∀ x y : ℝ, (x, y) ≠ (0, 0) → cone (x, y) = x ^ 3 / (x ^ 2 + y ^ 2)) ∧
      ∀ (t : ℝ) (v : ℝ × ℝ), cone (t • v) = t • cone v) ∧
    -- its partial derivatives at `(0, 0)` are `1` and `0`
    (HasPartialX cone 0 0 1 ∧ HasPartialY cone 0 0 0) ∧
    -- it is continuous there, by the bound of the text, and not differentiable
    ((∀ x y : ℝ, |cone (x, y)| ≤ |x|) ∧ ContinuousAt cone (0, 0)) ∧
    (cone (1, 1) = 1 / 2 ∧ cone (1, 0) + cone (0, 1) = 1) ∧
    ¬ DifferentiableAt ℝ cone (0, 0) := by
  have v11 : cone (1, 1) = 1 / 2 := by rw [cone_eq]; norm_num
  have v10 : cone (1, 0) = 1 := by rw [cone_eq]; norm_num
  have v01 : cone (0, 1) = 0 := by rw [cone_eq]; norm_num
  refine ⟨fun V W _ _ _ _ f hf => ⟨slope hf, differentiable_iff hf, fun D => derivative_eq hf⟩,
    ⟨by simp [cone_eq], fun x y _ => cone_eq x y, cone_smul⟩, ⟨?_, ?_⟩, ⟨cone_le, ?_⟩,
    ⟨v11, by rw [v10, v01, add_zero]⟩, fun h => ?_⟩
  · have := slope cone_smul (1, 0)
    rw [v10] at this
    simpa [HasPartialX, ← Prod.mk_zero_zero] using this
  · have := slope cone_smul (0, 1)
    rw [v01] at this
    simpa [HasPartialY, ← Prod.mk_zero_zero] using this
  · have c0 : cone (0, 0) = 0 := by simp [cone_eq]
    rw [ContinuousAt, c0]
    refine squeeze_zero_norm (a := fun v : ℝ × ℝ => |v.1|) (fun v => cone_le v.1 v.2) ?_
    simpa using (continuous_fst.abs.tendsto ((0, 0) : ℝ × ℝ))
  · have L := ((differentiable_iff cone_smul).mp h).map_add (1, 0) (0, 1)
    rw [Prod.mk_add_mk, add_zero, zero_add, v11, v10, v01] at L
    norm_num at L

end Arche.Developments.FogOnTheMountain.Claim7
