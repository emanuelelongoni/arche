import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.rank.factor.from-what-you-know`, stated in
the opening.
-/

/-- What you are told about `(x, y, z)`: the two sums `x + y` and `y + z`, as a linear map. -/
def told : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 + v.2.1, v.2.1 + v.2.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring

/-- The claim `m1`. -/
theorem certificate :
    -- `told` is the map of the claim
    (∀ x y z : ℝ, told (x, y, z) = (x + y, y + z)) ∧
    -- `x - z` is the difference of the two sums
    (∀ x y z : ℝ, x - z = (x + y) - (y + z)) ∧
    -- no function whatever gives the total from the two sums
    (¬ ∃ φ : ℝ × ℝ → ℝ, ∀ x y z : ℝ, φ (x + y, y + z) = x + y + z) ∧
    -- the kernel consists of the multiples of `(1, -1, 1)`
    (∀ v : ℝ × ℝ × ℝ, v ∈ LinearMap.ker told ↔ ∃ r : ℝ, v = r • ((1, -1, 1) : ℝ × ℝ × ℝ)) := by
  refine ⟨fun _ _ _ => rfl, fun x y z => by ring, ?_, ?_⟩
  · rintro ⟨φ, h⟩
    have h0 := h 0 0 0
    have h1 := h 1 (-1) 1
    norm_num at h0 h1
    linarith
  · rintro ⟨x, y, z⟩
    rw [LinearMap.mem_ker]
    change (x + y, y + z) = ((0, 0) : ℝ × ℝ) ↔ _
    simp only [Prod.mk.injEq, Prod.smul_mk, smul_eq_mul, mul_one, mul_neg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, rfl, by linarith, by linarith⟩
    · rintro ⟨r, rfl, rfl, rfl⟩
      constructor <;> ring

end Arche.Developments.FromWhatYouKnow.Claim1
