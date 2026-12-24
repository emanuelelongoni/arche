import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Tactic

/-! Strict monoidal categories in the sense of cat.monoidal.category, and the bookkeeping of
equal objects. The arrows of a strict monoidal category, with all sources and targets
together, form a monoid under the tensor product, and composition is a partial operation on
this monoid that satisfies the interchange law. -/

open CategoryTheory MonoidalCategory
set_option autoImplicit false
namespace Arche.Lessons.Monoidal.Strict
universe v u

/-- The products of objects are strictly associative and unital, and `α`, `λ`, `ρ` are
identities, that is, the arrows given by the equalities of objects. -/
class IsStrict (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  one_tensor : ∀ X : C, 𝟙_ C ⊗ X = X
  tensor_one : ∀ X : C, X ⊗ 𝟙_ C = X
  associator_hom : ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (assoc X Y Z)
  leftUnitor_hom : ∀ X : C, (λ_ X).hom = eqToHom (one_tensor X)
  rightUnitor_hom : ∀ X : C, (ρ_ X).hom = eqToHom (tensor_one X)

variable {C : Type u} [Category.{v} C]

/-- `r` is the composition of `p`, then `q`. -/
def Comp (p q r : Arrow C) : Prop :=
  ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    p = Arrow.mk f ∧ q = Arrow.mk g ∧ r = Arrow.mk (f ≫ g)

lemma Comp.mk {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Comp (Arrow.mk f) (Arrow.mk g) (Arrow.mk (f ≫ g)) := ⟨_, _, _, f, g, rfl, rfl, rfl⟩

/-- A composition through two names of one object. -/
lemma Comp.cast {X Y Y' Z : C} (f : X ⟶ Y) (h : Y = Y') (g : Y' ⟶ Z) :
    Comp (Arrow.mk f) (Arrow.mk g) (Arrow.mk (f ≫ eqToHom h ≫ g)) := by
  subst h
  simpa using Comp.mk f g

lemma Comp.unique {p q r r' : Arrow C} (h : Comp p q r) (h' : Comp p q r') : r = r' := by
  obtain ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩ := h
  obtain ⟨X', Y', Z', f', g', hf, hg, rfl⟩ := h'
  have hX : X = X' := congrArg (·.left) hf
  have hY : Y = Y' := congrArg (·.right) hf
  have hZ : Z = Z' := congrArg (·.right) hg
  subst hX hY hZ
  rw [Arrow.mk_inj] at hf hg
  rw [hf, hg]

lemma Comp.id_left (p : Arrow C) : Comp (Arrow.mk (𝟙 p.left)) p p := by
  simpa using Comp.mk (𝟙 p.left) p.hom

lemma Comp.id_right (p : Arrow C) : Comp p (Arrow.mk (𝟙 p.right)) p := by
  simpa using Comp.mk p.hom (𝟙 p.right)

lemma comp_assoc {p q r s t : Arrow C} (h : Comp p q s) (k : Comp s r t) :
    ∃ x, Comp q r x ∧ Comp p x t := by
  obtain ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩ := h
  obtain ⟨X', Y', W, f', g', e, rfl, rfl⟩ := k
  have hX : X = X' := congrArg (·.left) e
  have hY : Z = Y' := congrArg (·.right) e
  subst hX hY
  rw [Arrow.mk_inj] at e
  subst e
  exact ⟨_, Comp.mk g g', by simpa using Comp.mk f (g ≫ g')⟩

lemma comp_assoc' {p q r x t : Arrow C} (h : Comp q r x) (k : Comp p x t) :
    ∃ s, Comp p q s ∧ Comp s r t := by
  obtain ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩ := h
  obtain ⟨X', Y', W, f', g', rfl, e, rfl⟩ := k
  have hX : X = Y' := congrArg (·.left) e
  have hY : Z = W := congrArg (·.right) e
  subst hX hY
  rw [Arrow.mk_inj] at e
  subst e
  exact ⟨_, Comp.mk f' f, by simpa using Comp.mk (f' ≫ f) g⟩

lemma chain {p q r s t x : Arrow C} (h : Comp p q s) (k : Comp s r t) (l : Comp q r x) :
    Comp p x t := by
  obtain ⟨y, hy, c⟩ := comp_assoc h k
  rwa [hy.unique l] at c

lemma chain' {p q r s t x : Arrow C} (l : Comp q r x) (k : Comp p x t) (h : Comp p q s) :
    Comp s r t := by
  obtain ⟨y, hy, c⟩ := comp_assoc' l k
  rwa [hy.unique h] at c

lemma eqToHom_mk {X Y : C} (h : X = Y) : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 X) := by
  subst h; rfl

lemma mk_id_congr {X Y : C} (h : X = Y) : Arrow.mk (𝟙 X) = Arrow.mk (𝟙 Y) := by
  subst h; rfl

variable [MonoidalCategory C]

lemma eqToHom_tensor {X X' Y Y' : C} (h : X = X') (k : Y = Y') :
    eqToHom h ⊗ₘ eqToHom k = eqToHom (by rw [h, k]) := by
  subst h k; simp

variable [IsStrict C]

lemma tensor_assoc {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Arrow.mk ((f ⊗ₘ g) ⊗ₘ h) = Arrow.mk (f ⊗ₘ (g ⊗ₘ h)) := by
  have k := associator_naturality f g h
  rw [IsStrict.associator_hom, IsStrict.associator_hom] at k
  have l := congrArg Arrow.mk k
  rwa [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp] at l

lemma tensor_one_left {X X' : C} (f : X ⟶ X') : Arrow.mk (𝟙 (𝟙_ C) ⊗ₘ f) = Arrow.mk f := by
  have k := leftUnitor_naturality f
  rw [IsStrict.leftUnitor_hom, IsStrict.leftUnitor_hom] at k
  have l := congrArg Arrow.mk k
  rwa [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp, ← id_tensorHom] at l

lemma tensor_one_right {X X' : C} (f : X ⟶ X') : Arrow.mk (f ⊗ₘ 𝟙 (𝟙_ C)) = Arrow.mk f := by
  have k := rightUnitor_naturality f
  rw [IsStrict.rightUnitor_hom, IsStrict.rightUnitor_hom] at k
  have l := congrArg Arrow.mk k
  rwa [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp, ← tensorHom_id] at l

/-- The tensor product as an honest associative multiplication on the set of all arrows. -/
scoped instance arrowMonoid : Monoid (Arrow C) where
  mul p q := Arrow.mk (p.hom ⊗ₘ q.hom)
  one := Arrow.mk (𝟙 (𝟙_ C))
  mul_assoc p q r := tensor_assoc p.hom q.hom r.hom
  one_mul p := tensor_one_left p.hom
  mul_one p := tensor_one_right p.hom

lemma mk_mul {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Arrow.mk f * Arrow.mk g = Arrow.mk (f ⊗ₘ g) := rfl

lemma one_def : (1 : Arrow C) = Arrow.mk (𝟙 (𝟙_ C)) := rfl

lemma id_mul_id (X Y : C) : Arrow.mk (𝟙 X) * Arrow.mk (𝟙 Y) = Arrow.mk (𝟙 (X ⊗ Y)) := by
  rw [mk_mul, id_tensorHom_id]

/-- The interchange law. -/
lemma Comp.mul {p q r p' q' r' : Arrow C} (h : Comp p q r) (h' : Comp p' q' r') :
    Comp (p * p') (q * q') (r * r') := by
  obtain ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩ := h
  obtain ⟨X', Y', Z', f', g', rfl, rfl, rfl⟩ := h'
  rw [mk_mul, mk_mul, mk_mul, ← tensorHom_comp_tensorHom]
  exact Comp.mk _ _

end Arche.Lessons.Monoidal.Strict
