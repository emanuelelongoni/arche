import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.free.basis.exactly-one-way`, stated in the pause of the section
"When there are too many names".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule

/-- The multiples of `(2, -3)`. -/
abbrev K : Submodule ℤ (ℤ × ℤ) := span ℤ {(2, -3)}

/-- The module with generators `x, y` and the relation `2x = 3y`. -/
abbrev M : Type := (ℤ × ℤ) ⧸ K

/-- The coset of `(1, 0)`. -/
def x : M := K.mkQ (1, 0)

/-- The coset of `(0, 1)`. -/
def y : M := K.mkQ (0, 1)

/-- The element `x - y`. -/
def t : M := x - y

theorem coset (a b : ℤ) : K.mkQ (a, b) = a • x + b • y := by
  rw [x, y, ← map_zsmul, ← map_zsmul, ← map_add]
  simp

theorem relation : (2 : ℤ) • x = (3 : ℤ) • y := by
  have h : K.mkQ (2, -3) = 0 := (Quotient.mk_eq_zero K).2 (subset_span rfl)
  rw [coset, neg_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.1 h

/-- The map `ax + by ↦ 3a + 2b`. -/
def f : M →ₗ[ℤ] ℤ := K.liftQ ((3 : ℤ) • LinearMap.fst ℤ ℤ ℤ + (2 : ℤ) • LinearMap.snd ℤ ℤ ℤ)
  (span_le.2 fun w hw => by rw [Set.mem_singleton_iff.1 hw]; rfl)

theorem f_x : f x = 3 := rfl
theorem f_y : f y = 2 := rfl

theorem three_t : (3 : ℤ) • t = x := by
  rw [t, smul_sub, ← relation, ← sub_smul]
  exact one_smul ℤ x

theorem two_t : (2 : ℤ) • t = y := by
  rw [t, smul_sub, relation, ← sub_smul]
  exact one_smul ℤ y

/-- Every element is a multiple of `t`, and the map gives the coefficient. -/
theorem coefficient (m : M) : f m • t = m := by
  obtain ⟨⟨a, b⟩, rfl⟩ := K.mkQ_surjective m
  rw [coset, map_add, map_smul, map_smul, f_x, f_y, add_smul, smul_assoc, smul_assoc, three_t,
    two_t]

/-- The claim `m6`. -/
theorem certificate :
    -- the relation, and `x`, `y` as multiples of `t = x - y`
    (2 : ℤ) • x = (3 : ℤ) • y ∧ t = x - y ∧ (3 : ℤ) • t = x ∧ (2 : ℤ) • t = y ∧
    -- there is a linear map with `x ↦ 3` and `y ↦ 2`
    (∃ g : M →ₗ[ℤ] ℤ, g x = 3 ∧ g y = 2) ∧
    -- and every such map is one to one and onto and sends `t` to `1`
    ∀ g : M →ₗ[ℤ] ℤ, g x = 3 → g y = 2 → Function.Bijective g ∧ g t = 1 := by
  refine ⟨relation, rfl, three_t, two_t, ⟨f, f_x, f_y⟩, fun g hx hy => ?_⟩
  have ht : g t = 1 := by rw [t, map_sub, hx, hy]; rfl
  refine ⟨⟨fun m n h => ?_, fun n => ⟨n • t, by rw [map_smul, ht, smul_eq_mul, mul_one]⟩⟩, ht⟩
  rw [← coefficient m, ← coefficient n, map_smul, map_smul, ht, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h
  rw [← coefficient m, h, coefficient]

end Arche.Developments.ExactlyOneWay.Claim6
