import Arche.Lessons.First.L2Volume.Examples

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim2

open Arche.Lessons.First.L2Volume.Examples

/-!
Certificate for the claim `m2` of `dev.lin.det.maps.same-factor`, stated in the section
"The map was a multiplication".

`V` is the set of the real numbers `x + y√2` with rational `x` and `y`, as a vector space over the
rational numbers; `el x y` is the number `x + y√2` in it, and `b₁` is the basis `1, √2`. They come
from the certificate of the atom `lin.volume.eg-norm`.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- `V` consists of the numbers `x + y√2`, and `el x y` is this number
    (∀ r : ℝ, r ∈ V ↔ ∃ x y : ℚ, r = x + y * √2) ∧
    (∀ x y : ℚ, ((el x y : V) : ℝ) = x + y * √2) ∧
    -- `b₁` is the basis `1, √2`, and `x, y` are the coordinates of `el x y`
    (((b₁ 0 : V) : ℝ) = 1 ∧ ((b₁ 1 : V) : ℝ) = √2) ∧
    (∀ x y : ℚ, b₁.repr (el x y) 0 = x ∧ b₁.repr (el x y) 1 = y) ∧
    -- multiplication by `3 + √2` sends `(x, y)` to `(3x + 2y, x + 3y)`
    (∀ x y : ℚ, el 3 1 * el x y = el (3 * x + 2 * y) (x + 3 * y)) ∧
    -- multiplication by `a + b√2` is a linear map with the determinant `a² - 2b²`
    (∀ a b : ℚ, ∃ m : V →ₗ[ℚ] V, (∀ v, m v = el a b * v) ∧
      LinearMap.det m = a ^ 2 - 2 * b ^ 2) ∧
    -- the identity
    (∀ a b c d : ℚ, (a ^ 2 - 2 * b ^ 2) * (c ^ 2 - 2 * d ^ 2) =
      (a * c + 2 * b * d) ^ 2 - 2 * (a * d + b * c) ^ 2) := by
  refine ⟨fun r => Iff.rfl, fun x y => rfl, norm.1.elim fun h h' => ⟨h, h'.1⟩, fun x y => ?_,
    fun x y => ?_, fun a b => ⟨m (el a b), fun _ => rfl, det_m a b⟩, squares⟩
  · have h : el x y = ∑ i, (![x, y] : Fin 2 → ℚ) i • b₁ i := by
      simp [b₁, Fin.sum_univ_two, el_smul, el_add]
    rw [h, b₁.repr_sum_self]
    exact ⟨rfl, rfl⟩
  · rw [el_mul]
    congr 1 <;> ring

end Arche.Developments.SameFactor.Claim2
