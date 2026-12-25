import Arche.Lessons.Next.N1Cancel.Addition

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim1

/-!
Angles have no product with both distributive laws and a one. The group of angles is `ℝ/ℤ`, here
`AddCircle (1 : ℝ)`.
-/

open Arche.Lessons.Next.N1Cancel

/-- There is no operation on `ℝ/ℤ` with both distributive laws and an element `e` with `t e = t` for
all `t`; the associative law is not asked for, nor is `e t = t`. On every abelian group the product
that is always `0` is associative and satisfies both distributive laws. -/
theorem certificate :
    (¬ ∃ (m : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (e : AddCircle (1 : ℝ)),
      (∀ x y z, m x (y + z) = m x y + m x z) ∧ (∀ x y z, m (x + y) z = m x z + m y z) ∧
        ∀ t, m t e = t) ∧
    ∀ (A : Type*) [AddCommGroup A] (m : A → A → A), (∀ x y, m x y = 0) →
      (∀ x y z, m (m x y) z = m x (m y z)) ∧ (∀ x y z, m x (y + z) = m x y + m x z) ∧
        ∀ x y z, m (x + y) z = m x z + m y z := by
  refine ⟨?_, fun A _ m h => by simp [h]⟩
  rintro ⟨m, e, h1, h2, h3⟩
  obtain ⟨-, halve, half_ne, half_two, -⟩ := Addition.divisible.{0}
  exact Addition.no_product halve half_ne half_two m e h1 h2 h3

end Arche.Developments.TheHalfTurn.Claim1
