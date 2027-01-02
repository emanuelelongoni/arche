import Arche.Lessons.GroupProofs.ProductsDirect3.Shared
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Coset.Basic

set_option autoImplicit false

/-!
# The cosets of a coordinate subgroup are the rows (or the columns) of the product
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.CosetsAreRows

open Arche.Lessons.GroupProofs.ProductsDirect3.Shared
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H]

/-- The row `G × {y}`. -/
def row (y : H) : Set (G × H) := {p | p.2 = y}

/-- The column `{x} × H`. -/
def column (x : G) : Set (G × H) := {p | p.1 = x}

/-- `(x, y)(G × 1) = G × {y}`: `x g` runs through `G`. -/
theorem left_coset_row (x : G) (y : H) :
    (x, y) • (leftFactor G H : Set (G × H)) = row y := by
  ext p
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact mul_one y
  · intro hp
    exact ⟨(x⁻¹ * p.1, 1), ⟨_, rfl⟩, Prod.ext (mul_inv_cancel_left x p.1) ((mul_one y).trans hp.symm)⟩

theorem right_coset_row (x : G) (y : H) :
    MulOpposite.op (x, y) • (leftFactor G H : Set (G × H)) = row y := by
  ext p
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact one_mul y
  · intro hp
    exact ⟨(p.1 * x⁻¹, 1), ⟨_, rfl⟩, Prod.ext (inv_mul_cancel_right p.1 x) ((one_mul y).trans hp.symm)⟩

theorem left_coset_column (x : G) (y : H) :
    (x, y) • (rightFactor G H : Set (G × H)) = column x := by
  ext p
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact mul_one x
  · intro hp
    exact ⟨(1, y⁻¹ * p.2), ⟨_, rfl⟩, Prod.ext ((mul_one x).trans hp.symm) (mul_inv_cancel_left y p.2)⟩

theorem right_coset_column (x : G) (y : H) :
    MulOpposite.op (x, y) • (rightFactor G H : Set (G × H)) = column x := by
  ext p
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact one_mul x
  · intro hp
    exact ⟨(1, p.2 * y⁻¹), ⟨_, rfl⟩, Prod.ext ((one_mul x).trans hp.symm) (inv_mul_cancel_right p.2 y)⟩

omit [Group H] in
theorem row_injective : Function.Injective (row : H → Set (G × H)) := fun y y' e =>
  show ((1, y) : G × H) ∈ row y' from e ▸ rfl

omit [Group G] in
theorem column_injective : Function.Injective (column : G → Set (G × H)) := fun x x' e =>
  show ((x, 1) : G × H) ∈ column x' from e ▸ rfl

/-- Left and right cosets agree, so the subgroup is normal. -/
instance leftFactor_normal : (leftFactor G H).Normal :=
  normal_of_eq_cosets _ fun p => (left_coset_row p.1 p.2).trans (right_coset_row p.1 p.2).symm

instance rightFactor_normal : (rightFactor G H).Normal :=
  normal_of_eq_cosets _ fun p => (left_coset_column p.1 p.2).trans (right_coset_column p.1 p.2).symm

/-- Two elements of the group give the same element of the quotient exactly when their cosets are
the same set. -/
theorem mk_eq_iff {K : Type*} [Group K] (N : Subgroup K) (p q : K) :
    (p : K ⧸ N) = q ↔ p • (N : Set K) = q • (N : Set K) := by
  rw [QuotientGroup.eq, leftCoset_eq_iff]

/-- The bijection between the labels and the cosets of `G × 1`, a homomorphism because the row of
`y` times the row of `y'` is the row of `y y'`. -/
noncomputable def rowIso : H ≃* (G × H) ⧸ leftFactor G H :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun y => (((1, y) : G × H) : (G × H) ⧸ leftFactor G H)) fun y y' => by
      rw [← QuotientGroup.mk_mul, Prod.mk_mul_mk, one_mul])
    ⟨fun y y' e => by
      have := (mk_eq_iff _ _ _).1 e
      rw [left_coset_row, left_coset_row] at this
      exact row_injective this,
    fun c => by
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective c
      exact ⟨p.2, (mk_eq_iff _ _ _).2
        ((left_coset_row 1 p.2).trans (left_coset_row p.1 p.2).symm)⟩⟩

noncomputable def columnIso : G ≃* (G × H) ⧸ rightFactor G H :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x => (((x, 1) : G × H) : (G × H) ⧸ rightFactor G H)) fun x x' => by
      rw [← QuotientGroup.mk_mul, Prod.mk_mul_mk, one_mul])
    ⟨fun x x' e => by
      have := (mk_eq_iff _ _ _).1 e
      rw [left_coset_column, left_coset_column] at this
      exact column_injective this,
    fun c => by
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective c
      exact ⟨p.1, (mk_eq_iff _ _ _).2
        ((left_coset_column p.1 1).trans (left_coset_column p.1 p.2).symm)⟩⟩

/-- Certifies `grp.products.factors-in-product.proof-cosets-are-rows`: the left and the right coset
of `(x, y)` by `G × 1` are the row `G × {y}`, those by `1 × H` the column `{x} × H`; both subgroups
are normal; and the quotients are `H` and `G` through the remaining coordinate. -/
theorem coordinate_factor_quotients (G H : Type*) [Group G] [Group H] :
    (∀ (x : G) (y : H), (x, y) • (leftFactor G H : Set (G × H)) = row y ∧
      MulOpposite.op (x, y) • (leftFactor G H : Set (G × H)) = row y) ∧
    (∀ (x : G) (y : H), (x, y) • (rightFactor G H : Set (G × H)) = column x ∧
      MulOpposite.op (x, y) • (rightFactor G H : Set (G × H)) = column x) ∧
    (∃ _ : (leftFactor G H).Normal,
      ∃ e : (G × H) ⧸ leftFactor G H ≃* H, ∀ p : G × H, e p = p.2) ∧
    (∃ _ : (rightFactor G H).Normal,
      ∃ e : (G × H) ⧸ rightFactor G H ≃* G, ∀ p : G × H, e p = p.1) := by
  refine ⟨fun x y => ⟨left_coset_row x y, right_coset_row x y⟩,
    fun x y => ⟨left_coset_column x y, right_coset_column x y⟩,
    ⟨inferInstance, rowIso.symm, fun p => ?_⟩, ⟨inferInstance, columnIso.symm, fun p => ?_⟩⟩
  · exact (MulEquiv.symm_apply_eq _).2
      ((mk_eq_iff _ _ _).2 ((left_coset_row p.1 p.2).trans (left_coset_row 1 p.2).symm))
  · exact (MulEquiv.symm_apply_eq _).2
      ((mk_eq_iff _ _ _).2 ((left_coset_column p.1 p.2).trans (left_coset_column p.1 1).symm))

end Arche.Lessons.GroupProofs.ProductsDirect3.CosetsAreRows
