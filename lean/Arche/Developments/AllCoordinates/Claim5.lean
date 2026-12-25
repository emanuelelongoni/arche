import Arche.Lessons.First.W4Topology.ProductFailures

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.top.built.product-map.all-coordinates`, stated in the sections
"Maps out of a product" and "Shadows". `quot` is the function `xy / (x² + y²)` with the value `0` at
the origin, and `hyperbola` is the set of all `(x, y)` with `xy = 1`.
-/

namespace Arche.Developments.AllCoordinates.Claim5

open Set Topology
open Arche.Lessons.First.W4Topology.Products
open Arche.Lessons.First.W4Topology.ProductFailures

universe u v

/-- The points of a line through the origin, without the origin, are `(ta, tb)` with `t ≠ 0`, where
`(a, b)` is not the origin. There `quot` has the value that it has at `(a, b)`. -/
theorem quot_line {a b t : ℝ} (h : (a, b) ≠ ((0 : ℝ), (0 : ℝ))) (ht : t ≠ 0) :
    quot (t * a, t * b) = quot (a, b) := by
  have h' : (t * a, t * b) ≠ ((0 : ℝ), (0 : ℝ)) := fun e => h (Prod.ext
    ((mul_eq_zero.1 (Prod.mk.inj e).1).resolve_left ht)
    ((mul_eq_zero.1 (Prod.mk.inj e).2).resolve_left ht))
  rw [quot_of_ne h, quot_of_ne h']
  change t * a * (t * b) / ((t * a) ^ 2 + (t * b) ^ 2) = a * b / (a ^ 2 + b ^ 2)
  rw [show t * a * (t * b) = t ^ 2 * (a * b) by ring,
    show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- Certifies the claim. The function is given by its formula, continuous in each variable, equal to
`1/2` on the diagonal, constant on each line through the origin without the origin, and not
continuous. The projections of every product, and of a product of two spaces, carry open sets to open
sets. The hyperbola is closed, its image under the first projection is the set of all `x ≠ 0`, which
is not closed, and the points `(1/n, n)` lie on it. -/
theorem certificate :
    ((quot (0, 0) = 0 ∧ ∀ x y : ℝ, (x, y) ≠ (0, 0) → quot (x, y) = x * y / (x ^ 2 + y ^ 2)) ∧
      (∀ y, Continuous fun x => quot (x, y)) ∧ (∀ x, Continuous fun y => quot (x, y)) ∧
      (∀ t ≠ 0, quot (t, t) = 1 / 2) ∧
      (∀ a b : ℝ, (a, b) ≠ (0, 0) → ∃ c, ∀ t ≠ 0, quot (t * a, t * b) = c) ∧
      ¬ Continuous quot) ∧
    ((∀ (ι : Type u) (X : ι → Type v) [∀ i, TopologicalSpace (X i)] (i : ι) (V : Set (∀ i, X i)),
        IsOpen V → IsOpen ((fun x : ∀ i, X i => x i) '' V)) ∧
      ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (V : Set (X × Y)),
        IsOpen V → IsOpen (Prod.fst '' V) ∧ IsOpen (Prod.snd '' V)) ∧
    (hyperbola = {p : ℝ × ℝ | p.1 * p.2 = 1} ∧ IsClosed hyperbola ∧
      Prod.fst '' hyperbola = {x | x ≠ 0} ∧ ¬ IsClosed (Prod.fst '' hyperbola) ∧
      ∀ n : ℕ, 1 ≤ n → (1 / (n : ℝ), (n : ℝ)) ∈ hyperbola) :=
  ⟨⟨⟨quot_zero, fun _ _ h => quot_of_ne h⟩, continuous_horizontal, continuous_vertical,
      fun _ => quot_diagonal, fun a b h => ⟨quot (a, b), fun _ ht => quot_line h ht⟩,
      fun h => not_continuousAt_quot h.continuousAt⟩,
    ⟨fun _ _ _ i _ hV => isOpen_image i hV,
      fun _ _ _ _ _ hV => ⟨isOpenMap_fst _ hV, isOpenMap_snd _ hV⟩⟩,
    rfl, isClosed_hyperbola, shadow, shadow ▸ not_isClosed_shadow,
    fun _ hn => one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega))⟩

end Arche.Developments.AllCoordinates.Claim5
