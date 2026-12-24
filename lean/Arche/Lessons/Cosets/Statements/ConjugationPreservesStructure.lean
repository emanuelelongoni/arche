import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugationPreservesStructure

open scoped Pointwise

variable {G : Type*} [Group G]

abbrev c (g x : G) : G := MulAut.conj g x

abbrev conjugateSet (g : G) (S : Set G) : Set G := c g '' S

private theorem compose (h g : G) : c h ∘ c g = c (h * g) := by
  funext x
  simp [c, mul_assoc]

/-- Source: grp.cosets.conjugation-preserves-structure.
Here `orderOf` takes the value zero for an element of infinite order. -/
theorem conjugationPreservesStructure (g h : G) :
    Function.Bijective (c g) ∧ Function.LeftInverse (c g⁻¹) (c g) ∧
    Function.RightInverse (c g⁻¹) (c g) ∧
    (∀ x y : G, c g (x * y) = c g x * c g y) ∧ c g 1 = 1 ∧
    (∀ x : G, c g x⁻¹ = (c g x)⁻¹) ∧
    (∀ (x : G) (k : ℤ), c g x ^ k = c g (x ^ k)) ∧
    (∀ x : G, orderOf (c g x) = orderOf x) ∧
    (∀ x y : G, Commute x y → Commute (c g x) (c g y)) ∧
    c h ∘ c g = c (h * g) ∧ c (1 : G) = id ∧
    (∀ S T : Set G, conjugateSet g (S * T) = conjugateSet g S * conjugateSet g T) ∧
    (∀ S : Set G, conjugateSet h (conjugateSet g S) = conjugateSet (h * g) S) ∧
    (∀ S T : Set G, conjugateSet g S = conjugateSet g T ↔ S = T) := by
  let f := MulAut.conj g
  refine ⟨f.bijective, ?_, ?_, f.map_mul, f.map_one, f.map_inv,
    fun x k => (map_zpow f x k).symm, orderOf_injective f.toMonoidHom f.injective,
    fun _ _ commutes => commutes.map f, compose h g, ?_,
    fun _ _ => Set.image_mul f, ?_, ?_⟩
  · intro x
    simpa only [c, f, MulAut.conj_apply, MulAut.conj_symm_apply, inv_inv] using
      f.symm_apply_apply x
  · intro x
    simpa only [c, f, MulAut.conj_apply, MulAut.conj_symm_apply, inv_inv] using
      f.apply_symm_apply x
  · funext x
    simp [c]
  · intro S
    exact (Set.image_image _ _ _).trans (congrArg (fun k : G → G => k '' S) (compose h g))
  · intro S T
    exact (Set.image_injective.mpr f.injective).eq_iff

end Arche.Lessons.Cosets.Statements.ConjugationPreservesStructure
