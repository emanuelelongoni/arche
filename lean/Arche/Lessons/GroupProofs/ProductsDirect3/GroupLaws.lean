import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

set_option autoImplicit false

/-!
# The direct product of groups is a group, by checking each entry
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.GroupLaws

/-- The laws of a group for an operation, an element and a map of a set, without any type class. -/
structure Laws {X : Type*} (op : X → X → X) (e : X) (inv : X → X) : Prop where
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  one_op : ∀ x, op e x = x
  op_one : ∀ x, op x e = x
  op_inv : ∀ x, op x (inv x) = e
  inv_op : ∀ x, op (inv x) x = e

/-- An operation with these laws is the multiplication of a group. -/
abbrev Laws.group {X : Type*} {op : X → X → X} {e : X} {inv : X → X} (h : Laws op e inv) :
    Group X where
  mul := op
  one := e
  inv := inv
  mul_assoc := h.assoc
  one_mul := h.one_op
  mul_one := h.op_one
  inv_mul_cancel := h.inv_op

/-- `(g, h)(g', h') = (g g', h h')`. -/
def pairMul {G H : Type*} [Group G] [Group H] (p q : G × H) : G × H := (p.1 * q.1, p.2 * q.2)

/-- Entry by entry multiplication of families. -/
def familyMul {I : Type*} {G : I → Type*} [∀ i, Group (G i)] (f g : ∀ i, G i) : ∀ i, G i :=
  fun i => f i * g i

theorem pair_laws (G H : Type*) [Group G] [Group H] :
    Laws (pairMul (G := G) (H := H)) (1, 1) fun p => (p.1⁻¹, p.2⁻¹) where
  assoc _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_op _ := Prod.ext (one_mul _) (one_mul _)
  op_one _ := Prod.ext (mul_one _) (mul_one _)
  op_inv _ := Prod.ext (mul_inv_cancel _) (mul_inv_cancel _)
  inv_op _ := Prod.ext (inv_mul_cancel _) (inv_mul_cancel _)

theorem family_laws {I : Type*} (G : I → Type*) [∀ i, Group (G i)] :
    Laws (familyMul (G := G)) (fun _ => 1) fun f i => (f i)⁻¹ where
  assoc _ _ _ := funext fun _ => mul_assoc _ _ _
  one_op _ := funext fun _ => one_mul _
  op_one _ := funext fun _ => mul_one _
  op_inv _ := funext fun _ => mul_inv_cancel _
  inv_op _ := funext fun _ => inv_mul_cancel _

/-- Certifies `grp.products.direct-product.proof-check-axioms`: the componentwise multiplication on
`G × H`, and on `n`-tuples, satisfies the group laws with the componentwise identity and inverse; and
the group so obtained is the product group of Mathlib. -/
theorem product_is_group :
    (∀ (G H : Type*) [Group G] [Group H],
      ∃ laws : Laws (pairMul (G := G) (H := H)) (1, 1) fun p => (p.1⁻¹, p.2⁻¹),
        laws.group = (inferInstance : Group (G × H))) ∧
    (∀ (n : ℕ) (G : Fin n → Type*) [∀ i, Group (G i)],
      ∃ laws : Laws (familyMul (G := G)) (fun _ => 1) fun f i => (f i)⁻¹,
        laws.group = (inferInstance : Group (∀ i, G i))) :=
  ⟨fun G H _ _ => ⟨pair_laws G H, Group.ext rfl⟩,
    fun _ G _ => ⟨family_laws G, Group.ext rfl⟩⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.GroupLaws
