import Arche.Lessons.First.W7Extensions.FiniteDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The real numbers `p + q c + r c²` with `c = ∛2` and rational `p, q, r`. -/

namespace Arche.Lessons.First.W7Extensions.CubeRoots

section Steps
variable {c : ℝ} (hc : c ^ 3 = 2)

/-- The numbers `p + q c + r c²` form a ring that contains `ℚ`, because `c³ = 2` and `c⁴ = 2c`. -/
def ring : Subalgebra ℚ ℝ where
  carrier := {x | ∃ p q r : ℚ, x = p + q * c + r * c ^ 2}
  mul_mem' := by
    rintro _ _ ⟨p, q, r, rfl⟩ ⟨p', q', r', rfl⟩
    have h4 : c ^ 4 = 2 * c := by rw [pow_succ, hc]
    refine ⟨p * p' + 2 * (q * r' + r * q'), p * q' + q * p' + 2 * (r * r'),
      p * r' + q * q' + r * p', ?_⟩
    push_cast
    linear_combination ((q : ℝ) * r' + r * q') * hc + (r : ℝ) * r' * h4
  add_mem' := by
    rintro _ _ ⟨p, q, r, rfl⟩ ⟨p', q', r', rfl⟩
    exact ⟨p + p', q + q', r + r', by push_cast; ring⟩
  algebraMap_mem' p := ⟨p, 0, 0, by simp⟩

/-- The ring is spanned by `1, c, c²`. -/
def coordinates : (Fin 3 → ℚ) →ₗ[ℚ] ring hc where
  toFun v := ⟨v 0 + v 1 * c + v 2 * c ^ 2, _, _, _, rfl⟩
  map_add' v v' := Subtype.ext (by simp; ring)
  map_smul' a v := Subtype.ext (by simp [Algebra.smul_def]; ring)

theorem coordinates_surjective : Function.Surjective (coordinates hc) := by
  rintro ⟨_, p, q, r, rfl⟩
  exact ⟨![p, q, r], rfl⟩

/-- Its dimension is at most 3. -/
theorem dimension : FiniteDimensional ℚ (ring hc) ∧ Module.finrank ℚ (ring hc) ≤ 3 := by
  refine ⟨Module.Finite.of_surjective _ (coordinates_surjective hc), ?_⟩
  have := LinearMap.finrank_le_finrank_of_surjective (coordinates_surjective hc)
  rwa [Module.finrank_fin_fun] at this

/-- Step 1. The numbers form a field, by `fld.extensions.finite-domain`. -/
theorem step1 : IsField (ring hc) :=
  have := (dimension hc).1
  FiniteDomain.proof_by_multiplication (K := ℚ) (algebraMap ℚ (ring hc)).injective
    (fun _ _ => mul_eq_zero.mp)

include hc in
/-- Step 2. The product is `c³ - 1`. -/
theorem step2 : (1 + c + c ^ 2) * (c - 1) = 1 := by
  have : (1 + c + c ^ 2) * (c - 1) = c ^ 3 - 1 := by ring
  rw [this, hc]
  norm_num

include hc in
/-- Step 3. The product `(1 + c)(1 - c + c²)` is `1 + c³ = 3`. -/
theorem step3 : (1 + c) * (1 / 3 * (1 - c + c ^ 2)) = 1 := by
  have : (1 + c) * (1 - c + c ^ 2) = 1 + c ^ 3 := by ring
  rw [mul_left_comm, this, hc]
  norm_num

end Steps

/-- The real cube root of 2. -/
noncomputable def root : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem root_cube : root ^ 3 = 2 := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `x.fld.extensions.denominator.solution`. The numbers form a subring of `ℝ` of dimension at most
3 over `ℚ` which is a field, so inverses have the same form; then the two inverses. -/
theorem denominator :
    (∃ S : Subalgebra ℚ ℝ,
      (∀ x : ℝ, x ∈ S ↔ ∃ p q r : ℚ, x = p + q * root + r * root ^ 2) ∧
      FiniteDimensional ℚ S ∧ Module.finrank ℚ S ≤ 3 ∧ IsField S) ∧
    (∀ p q r : ℚ, (p + q * root + r * root ^ 2 : ℝ) ≠ 0 →
      ∃ p' q' r' : ℚ, (p + q * root + r * root ^ 2)⁻¹ = (p' + q' * root + r' * root ^ 2 : ℝ)) ∧
    1 / (1 + root + root ^ 2) = -1 + root ∧
    1 / (1 + root) = 1 / 3 - 1 / 3 * root + 1 / 3 * root ^ 2 := by
  refine ⟨⟨ring root_cube, fun _ => Iff.rfl, (dimension root_cube).1, (dimension root_cube).2,
    step1 root_cube⟩, fun p q r h => ?_, ?_, ?_⟩
  · obtain ⟨⟨_, p', q', r', rfl⟩, hb⟩ := (step1 root_cube).mul_inv_cancel
      (a := ⟨_, p, q, r, rfl⟩) (fun h0 => h (congrArg Subtype.val h0))
    exact ⟨p', q', r', inv_eq_of_mul_eq_one_right (congrArg Subtype.val hb)⟩
  · rw [one_div, inv_eq_of_mul_eq_one_right (step2 root_cube)]
    ring
  · rw [one_div, inv_eq_of_mul_eq_one_right (step3 root_cube)]
    ring

end Arche.Lessons.First.W7Extensions.CubeRoots
