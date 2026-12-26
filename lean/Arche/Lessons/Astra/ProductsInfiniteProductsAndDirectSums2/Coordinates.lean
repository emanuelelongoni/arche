import Mathlib

namespace Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Coordinates

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

/-- The dependent function type encodes closure at each coordinate.
Construct the group from the coordinate laws, without invoking the product group axioms. -/
abbrev family : Group (∀ i, G i) :=
  Group.ofLeftAxioms
    (fun f g h => funext fun i => mul_assoc (f i) (g i) (h i))
    (fun f => funext fun i => one_mul (f i))
    (fun f => funext fun i => inv_mul_cancel (f i))

def projection (j : I) : (∀ i, G i) →* G j where
  toFun f := f j
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
noncomputable def inclusion (j : I) : G j →* (∀ i, G i) where
  toFun := Pi.mulSingle j
  map_one' := by
    funext i
    by_cases h : i = j
    · subst i; exact Pi.mulSingle_eq_same _ _
    · exact Pi.mulSingle_eq_of_ne h _
  map_mul' x y := by
    funext i
    rw [Pi.mul_apply]
    by_cases h : i = j
    · subst i; simp only [Pi.mulSingle_eq_same]
    · simp only [Pi.mulSingle_eq_of_ne h,one_mul]

theorem certificate :
    (∃ S : Group (∀ i, G i),
      (∀ (f g : ∀ i, G i) i, S.mul f g i = f i * g i) ∧
      (∀ i, S.one i = 1) ∧ (∀ (f : ∀ i, G i) i, S.inv f i = (f i)⁻¹)) ∧
    (∀ f g h : ∀ i, G i, f * g * h = f * (g * h)) ∧
    (∀ f : ∀ i, G i, f * 1 = f ∧ 1 * f = f ∧ f * f⁻¹ = 1 ∧ f⁻¹ * f = 1) ∧
    ∀ j : I, (∀ f, projection G j f = f j) ∧
      (∀ x, inclusion G j x j = x) ∧ (∀ x i, i ≠ j → inclusion G j x i = 1) ∧
      (projection G j).comp (inclusion G j) = MonoidHom.id (G j) ∧
      Function.Injective (inclusion G j) := by
  refine ⟨⟨family G,fun _ _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
    fun f g h => funext fun i => mul_assoc (f i) (g i) (h i),
    fun f => ⟨funext fun i => mul_one (f i),funext fun i => one_mul (f i),
      funext fun i => mul_inv_cancel (f i),funext fun i => inv_mul_cancel (f i)⟩,?_⟩
  intro j
  classical
  have atJ : ∀ x, inclusion G j x j = x := fun x => Pi.mulSingle_eq_same j x
  have left : Function.LeftInverse (projection G j) (inclusion G j) := atJ
  exact ⟨fun _ => rfl,atJ,fun x i h => Pi.mulSingle_eq_of_ne h x,
    MonoidHom.ext left,left.injective⟩

end Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Coordinates
