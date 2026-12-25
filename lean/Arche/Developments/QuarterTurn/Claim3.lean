import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim3

open Module.End

/-!
Certificate for the claim `m3` of `dev.lin.invariant.field.quarter-turn`, stated in the section
"What a real operator keeps". Lengths and inner products are those of `EuclideanSpace ℝ (Fin 3)`.
-/

/-- The map `P(x, y, z) = (z, x, y)` on the columns with three entries in `K`. -/
def P (K : Type*) [Field K] : Module.End K (Fin 3 → K) where
  toFun v := ![v 2, v 0, v 1]
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

/-- The three equations of `P v = t v`. -/
theorem apply_eq_iff {K : Type*} [Field K] (t : K) (v : Fin 3 → K) :
    P K v = t • v ↔ v 2 = t * v 0 ∧ v 0 = t * v 1 ∧ v 1 = t * v 2 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    exacts [h0, h1, h2]

/-- Over every field the eigenvalues of `P` are exactly the solutions of `t ^ 3 = 1`. -/
theorem eigenvalue_iff {K : Type*} [Field K] (t : K) : HasEigenvalue (P K) t ↔ t ^ 3 = 1 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨h0, h1, h2⟩ := (apply_eq_iff t v).1 hv.apply_eq_smul
    by_contra ht
    have ht' : t ^ 3 - 1 ≠ 0 := sub_ne_zero.2 ht
    have k0 : v 0 = 0 := (mul_eq_zero.1 (show (t ^ 3 - 1) * v 0 = 0 by
      linear_combination -h1 - t * h2 - t ^ 2 * h0)).resolve_left ht'
    have k2 : v 2 = 0 := by rw [h0, k0, mul_zero]
    have k1 : v 1 = 0 := by rw [h2, k2, mul_zero]
    refine hv.2 ?_
    ext i
    fin_cases i
    exacts [k0, k1, k2]
  · intro ht
    refine hasEigenvalue_of_hasEigenvector (x := ![1, t ^ 2, t])
      (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ((apply_eq_iff _ _).2 ⟨?_, ?_, ?_⟩), fun h => ?_⟩)
    · simp
    · change 1 = t * t ^ 2
      linear_combination -ht
    · change t ^ 2 = t * t
      ring
    · exact one_ne_zero (congrFun h 0)

/-- For `v` in the plane, the inner product of `v` and `P v` is `-|v|^2 / 2`. -/
theorem inner_eq (v : Fin 3 → ℝ) (h : v 0 + v 1 + v 2 = 0) :
    inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (P ℝ v)) = -‖WithLp.toLp 2 v‖ ^ 2 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  linear_combination (v 0 + v 1 + v 2) / 2 * h

/-- `P` keeps lengths. -/
theorem norm_eq (v : Fin 3 → ℝ) : ‖WithLp.toLp 2 (P ℝ v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
  ring

/-- The cosine of a third of a full turn is `-1/2`. -/
theorem cos_third : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- The claim `m3`. -/
theorem certificate :
    -- the map, and the fixed vector
    (∀ x y z : ℝ, P ℝ ![x, y, z] = ![z, x, y]) ∧
    (∀ x y z : ℂ, P ℂ ![x, y, z] = ![z, x, y]) ∧
    P ℝ ![1, 1, 1] = ![1, 1, 1] ∧
    -- the only real eigenvalue is 1
    (∀ c : ℝ, HasEigenvalue (P ℝ) c ↔ c = 1) ∧
    -- the plane `x + y + z = 0` goes into itself, and all lengths are kept
    (∀ v : Fin 3 → ℝ, v 0 + v 1 + v 2 = 0 → P ℝ v 0 + P ℝ v 1 + P ℝ v 2 = 0) ∧
    (∀ v : Fin 3 → ℝ, ‖WithLp.toLp 2 (P ℝ v)‖ = ‖WithLp.toLp 2 v‖) ∧
    -- in the plane the inner product of `v` and `P v` is `-|v|^2 / 2`
    (∀ v : Fin 3 → ℝ, v 0 + v 1 + v 2 = 0 →
      inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (P ℝ v)) = -‖WithLp.toLp 2 v‖ ^ 2 / 2) ∧
    -- so it is `|v| |P v|` times the cosine of a third of a full turn
    Real.cos (2 * Real.pi / 3) = -1 / 2 ∧
    (∀ v : Fin 3 → ℝ, v 0 + v 1 + v 2 = 0 →
      inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (P ℝ v)) =
        Real.cos (2 * Real.pi / 3) * (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (P ℝ v)‖)) ∧
    -- the complex eigenvalues, and the eigenvectors for those other than 1
    (∀ t : ℂ, HasEigenvalue (P ℂ) t ↔ t ^ 3 = 1) ∧
    (∀ (t : ℂ) (v : Fin 3 → ℂ), t ≠ 1 → HasEigenvector (P ℂ) t v → v 0 + v 1 + v 2 = 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun c => ?_, fun v h => ?_, norm_eq, inner_eq,
    cos_third, fun v h => ?_, eigenvalue_iff, fun t v ht hv => ?_⟩
  · rw [eigenvalue_iff]
    constructor
    · intro h
      have h1 : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · nlinarith [sq_nonneg (2 * c + 1)]
    · rintro rfl
      norm_num
  · change v 2 + v 0 + v 1 = 0
    linarith
  · rw [inner_eq v h, norm_eq, cos_third]
    ring
  · obtain ⟨h0, h1, h2⟩ := (apply_eq_iff t v).1 hv.apply_eq_smul
    refine (mul_eq_zero.1 (?_ : (t - 1) * (v 0 + v 1 + v 2) = 0)).resolve_left (sub_ne_zero.2 ht)
    linear_combination -h0 - h1 - h2

end Arche.Developments.QuarterTurn.Claim3
