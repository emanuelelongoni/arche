import Arche.Developments.ThereAndBack.Claim2
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Field.Basic

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim6

open CategoryTheory Arche.Lessons.Category.ConcreteCategories Claim2

universe u

/-!
Certificate for the claim `m6` of `dev.cat.iso.concrete.there-and-back`, "The same, for whom?". Mathlib's
`f ≫ g` is the prose `g ∘ f`, first `f` and then `g`.
-/

/-! ### Matrices -/

/-- The objects are the numbers `1, 2, 3, …`. -/
structure Size where
  n : ℕ
  pos : 0 < n

/-- An arrow from `m` to `n` is a real matrix with `n` rows and `m` columns, and composing is
multiplying: first `M` and then `N` is `N * M`. -/
instance : Category Size where
  Hom m n := Matrix (Fin n.n) (Fin m.n) ℝ
  id m := (1 : Matrix (Fin m.n) (Fin m.n) ℝ)
  comp M N := N * M
  id_comp M := Matrix.mul_one M
  comp_id M := Matrix.one_mul M
  assoc M N L := (Matrix.mul_assoc L N M).symm

/-- An isomorphism has as many rows as columns. -/
theorem same_size {m n : Size} (e : m ≅ n) : m = n := by
  let M : Matrix (Fin n.n) (Fin m.n) ℝ := e.hom
  let N : Matrix (Fin m.n) (Fin n.n) ℝ := e.inv
  have h1 : N * M = 1 := e.hom_inv_id
  have h2 : M * N = 1 := e.inv_hom_id
  have := Matrix.square_of_invertible M N h2 h1
  rw [Fintype.card_fin, Fintype.card_fin] at this
  cases m; cases n; cases this; rfl

/-- The isomorphisms from `n` to `n` are the invertible matrices. -/
theorem invertible {n : Size} (M : Matrix (Fin n.n) (Fin n.n) ℝ) :
    IsIso (show n ⟶ n from M) ↔ ∃ N : Matrix (Fin n.n) (Fin n.n) ℝ, M * N = 1 ∧ N * M = 1 :=
  ⟨fun ⟨N, h1, h2⟩ => ⟨N, h2, h1⟩, fun ⟨N, h1, h2⟩ => ⟨N, h2, h1⟩⟩

/-! ### Orders -/

/-- The objects of the category of a relation `r`. -/
structure Thin {P : Type u} (_r : P → P → Prop) where
  ob : P

/-- One arrow from `a` to `b` if `r a b`, and no others. This is a category if `r` is reflexive and
transitive. -/
instance {P : Type u} (r : P → P → Prop) [Std.Refl r] [IsTrans P r] : Category (Thin r) where
  Hom a b := PLift (r a.ob b.ob)
  id a := ⟨refl a.ob⟩
  comp f g := ⟨_root_.trans f.down g.down⟩

/-- Two objects are isomorphic if and only if there are arrows both ways. -/
theorem thin_iff {P : Type u} (r : P → P → Prop) [Std.Refl r] [IsTrans P r] (a b : Thin r) :
    Nonempty (a ≅ b) ↔ r a.ob b.ob ∧ r b.ob a.ob :=
  ⟨fun ⟨e⟩ => ⟨e.hom.down, e.inv.down⟩,
    fun h => ⟨⟨⟨h.1⟩, ⟨h.2⟩, Subsingleton.elim (α := PLift _) _ _,
      Subsingleton.elim (α := PLift _) _ _⟩⟩⟩

/-- For the integers and divisibility `b = a` or `b = -a`. -/
theorem dvd_iff (a b : ℤ) : (a ∣ b ∧ b ∣ a) ↔ b = a ∨ b = -a := by
  rw [← Int.natAbs_eq_natAbs_iff, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
  exact ⟨fun h => Nat.dvd_antisymm h.2 h.1, fun h => h ▸ ⟨dvd_rfl, dvd_rfl⟩⟩

/-! ### Sets -/

/-- All maps are allowed. -/
theorem allMaps {Ob : Type*} (U : Ob → Type*) : IsConcrete U fun _ _ _ => True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- The claim `m6`. -/
theorem certificate :
    -- numbers and matrices
    (∀ m n : Size, Nonempty (m ≅ n) → m = n) ∧
    (∀ (n : Size) (M : Matrix (Fin n.n) (Fin n.n) ℝ), IsIso (show n ⟶ n from M) ↔ IsUnit M) ∧
    -- the category of a preorder
    (∀ (P : Type*) [Preorder P] (a b : Thin fun x y : P => x ≤ y),
      Nonempty (a ≅ b) ↔ a.ob ≤ b.ob ∧ b.ob ≤ a.ob) ∧
    (∀ a b : Thin fun x y : ℤ => x ∣ y, Nonempty (a ≅ b) ↔ b.ob = a.ob ∨ b.ob = -a.ob) ∧
    -- sets and maps
    (∀ (A B : Obj (allMaps fun X : Type u => X)) (f : A ⟶ B),
      IsIso f ↔ Function.Bijective f.fn) := by
  refine ⟨fun m n ⟨e⟩ => same_size e, fun n M => ?_, fun P _ a b => thin_iff _ a b,
    fun a b => (thin_iff _ a b).trans (dvd_iff _ _),
    fun A B f => Claim2.isIso_iff_bijective f fun _ _ _ => trivial⟩
  rw [invertible, isUnit_iff_exists]

end Arche.Developments.ThereAndBack.Claim6
