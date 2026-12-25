import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim6

open Module

/-!
Certificate for the claim `m6` of `dev.lin.dual.second.baskets-and-prices`, stated in the problem
"Points and functions".
-/

/-- The evaluation `E_x` at the point `x`: the linear functional `f ↦ f x` on the functions from
`X` to `K`. -/
def evalAt {X : Type*} (K : Type*) [Field K] (x : X) : Dual K (X → K) := LinearMap.proj x

/-- A functional that respects products and sends the constant function 1 to 1 is the evaluation
at a point. -/
theorem exists_point {X K : Type*} [Finite X] [Field K] {Φ : Dual K (X → K)}
    (hmul : ∀ f g : X → K, Φ (f * g) = Φ f * Φ g) (hone : Φ (fun _ => 1) = 1) :
    ∃ x, Φ = evalAt K x := by
  classical
  have := Fintype.ofFinite X
  -- some `δ_z` has a value other than 0
  obtain ⟨z, hz⟩ : ∃ z, Φ (Pi.single z 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (fun _ : X => (1 : K)) = ∑ x, Pi.single x 1 :=
      (Finset.univ_sum_single fun _ : X => (1 : K)).symm
    rw [h1, map_sum, Finset.sum_eq_zero fun x _ => hall x] at hone
    exact zero_ne_one hone
  refine ⟨z, LinearMap.ext fun f => mul_right_cancel₀ hz ?_⟩
  -- `f δ_z = f(z) δ_z`
  have h2 : f * Pi.single z 1 = f z • Pi.single z (1 : K) := by
    ext x
    by_cases hx : x = z
    · subst hx; simp
    · simp [hx]
  rw [← hmul, h2, map_smul, smul_eq_mul]
  rfl

/-- The claim `m6`. -/
theorem certificate (X K : Type*) [Finite X] [Field K] :
    -- the evaluation at `x` sends `f` to `f x`
    (∀ (x : X) (f : X → K), evalAt K x f = f x) ∧
    -- the functionals that respect products and send 1 to 1 are exactly the evaluations
    (∀ Φ : Dual K (X → K),
      ((∀ f g : X → K, Φ (f * g) = Φ f * Φ g) ∧ Φ (fun _ => 1) = 1) ↔ ∃ x, Φ = evalAt K x) ∧
    -- different points give different functionals
    (∀ x y : X, x ≠ y → evalAt K x ≠ evalAt K y) := by
  classical
  refine ⟨fun _ _ => rfl, fun Φ => ⟨fun h => exists_point h.1 h.2, ?_⟩, fun x y hxy h => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun _ _ => rfl, rfl⟩
  · have h1 : (Pi.single x 1 : X → K) x = (Pi.single x 1 : X → K) y :=
      LinearMap.congr_fun h (Pi.single x 1)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hxy.symm] at h1
    exact one_ne_zero h1

end Arche.Developments.BasketsAndPrices.Claim6
