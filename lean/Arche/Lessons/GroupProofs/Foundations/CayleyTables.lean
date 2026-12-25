import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# The multiplication table of a finite group

A list `g₁, …, gₙ` of all the elements of `G`, each once, is a bijection `g : Fin n ≃ G`; its
existence says that `G` is finite. The table has the product `gᵢ gⱼ` in row `i` and column `j`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CayleyTables

variable {G : Type*} [Group G] {n : ℕ}

/-- The table of `G` for the list `g`: the entry in row `i` and column `j` is `gᵢ gⱼ`. -/
def table (g : Fin n ≃ G) (i j : Fin n) : G := g i * g j

/-- `grp.foundations.cayley-table-identity.proof`: there is exactly one row and column labelled by
the identity; by the two identity laws that row repeats the column labels and that column repeats the
row labels. -/
theorem identity_row_and_column (g : Fin n ≃ G) :
    (∃! k, g k = 1) ∧
      ∀ k, g k = 1 → (∀ j, table g k j = g j) ∧ ∀ i, table g i k = g i := by
  refine ⟨⟨g.symm 1, g.apply_symm_apply 1, fun k hk => by rw [← hk, g.symm_apply_apply]⟩, ?_⟩
  intro k hk
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [table, hk, one_mul]
  · rw [table, hk, mul_one]

/-- Left translation by `a`, with inverse left translation by `a⁻¹`. -/
def leftTranslation (a : G) : G ≃ G where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := by change a⁻¹ * (a * x) = x; rw [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv x := by change a * (a⁻¹ * x) = x; rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Right translation by `a`, with inverse right translation by `a⁻¹`. -/
def rightTranslation (a : G) : G ≃ G where
  toFun x := x * a
  invFun x := x * a⁻¹
  left_inv x := by change x * a * a⁻¹ = x; rw [mul_assoc, mul_inv_cancel, mul_one]
  right_inv x := by change x * a⁻¹ * a = x; rw [mul_assoc, inv_mul_cancel, mul_one]

/-- `grp.foundations.cayley-table-latin.proof`: row `i` lists the images of all elements under left
translation by `gᵢ` and column `j` the images under right translation by `gⱼ`. Both maps are
bijections, so each element stands exactly once in each row and in each column. -/
theorem latin_square (g : Fin n ≃ G) :
    (∀ (i : Fin n) (x : G), ∃! j, table g i j = x) ∧
      ∀ (j : Fin n) (x : G), ∃! i, table g i j = x := by
  constructor
  · intro i x
    exact (g.trans (leftTranslation (g i))).bijective.existsUnique x
  · intro j x
    exact (g.trans (rightTranslation (g j))).bijective.existsUnique x

/-- `grp.foundations.cayley-table-symmetric.proof`: the entries in positions `(i, j)` and `(j, i)`
agree exactly when `gᵢ` and `gⱼ` commute, and symmetry says this for every pair. The first part is
for a given list, the second says that some list gives a symmetric table exactly when `G` is
abelian. -/
theorem symmetric_iff_abelian (G : Type*) [Group G] [Finite G] :
    (∀ (n : ℕ) (g : Fin n ≃ G),
        (∀ i j, table g i j = table g j i) ↔ ∀ x y : G, x * y = y * x) ∧
      ((∃ (n : ℕ) (g : Fin n ≃ G), ∀ i j, table g i j = table g j i) ↔
        ∀ x y : G, x * y = y * x) := by
  have key : ∀ (n : ℕ) (g : Fin n ≃ G),
      (∀ i j, table g i j = table g j i) ↔ ∀ x y : G, x * y = y * x := by
    intro n g
    have cell : ∀ i j, table g i j = table g j i ↔ g i * g j = g j * g i := fun _ _ => Iff.rfl
    constructor
    · intro h x y
      have := (cell (g.symm x) (g.symm y)).1 (h _ _)
      rwa [g.apply_symm_apply, g.apply_symm_apply] at this
    · intro h i j
      exact (cell i j).2 (h _ _)
  refine ⟨key, fun ⟨n, g, h⟩ => (key n g).1 h, fun h => ?_⟩
  exact ⟨Nat.card G, (Finite.equivFin G).symm, (key _ _).2 h⟩

end Arche.Lessons.GroupProofs.Foundations.CayleyTables
