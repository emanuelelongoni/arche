import Mathlib

/-! Blocks, primitive actions, two-transitive actions and products of subgroups, as the atoms on
primitive actions and on Iwasawa's criterion define them. -/

namespace Arche.Lessons.CertFour.LinIwasawa.Shared

open MulAction
open scoped Pointwise

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- A block: a nonempty subset each of whose translates is equal to it or disjoint from it. -/
def Block (B : Set X) : Prop := B.Nonempty ∧ ∀ g : G, g • B = B ∨ (g • B) ∩ B = ∅

variable (X) in
/-- `G` is transitive on `X`. -/
def Transitive : Prop := ∀ x y : X, ∃ g : G, g • x = y

variable (X) in
/-- A primitive action: transitive on at least two points, and the blocks are exactly the
singletons and the full set. -/
structure Primitive : Prop where
  two : ∃ x y : X, x ≠ y
  trans : Transitive G X
  blocks : ∀ B : Set X, Block G B ↔ (∃ x, B = {x}) ∨ B = Set.univ

variable (X) in
/-- A two-transitive action: at least two points, and any ordered pair of distinct points goes to
any other. -/
def TwoTransitive : Prop :=
  (∃ x y : X, x ≠ y) ∧
    ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y'

variable (X) in
/-- The kernel of the action: the elements that fix every point. -/
def kernel : Subgroup G := (toPermHom G X).ker

variable {G}

theorem mem_kernel {g : G} : g ∈ kernel G X ↔ ∀ x : X, g • x = x := by
  simp [kernel, MonoidHom.mem_ker, Equiv.ext_iff]

instance : (kernel G X).Normal := by unfold kernel; infer_instance

/-- The subgroup `N` is transitive on `X`. -/
def SubTransitive (N : Subgroup G) (X : Type*) [MulAction G X] : Prop :=
  ∀ x y : X, ∃ n ∈ N, n • x = y

/-- `A` is contained in `S` and normal in it. -/
def NormalIn (A S : Subgroup G) : Prop := A ≤ S ∧ ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A

/-- The conjugates of `A` generate the group. -/
def ConjugatesGenerate (A : Subgroup G) : Prop :=
  Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹} = ⊤

/-- Singletons and the full set are blocks. -/
theorem block_trivial (G : Type*) {X : Type*} [Group G] [MulAction G X] [Nonempty X] {B : Set X}
    (h : (∃ x, B = {x}) ∨ B = Set.univ) : Block G B := by
  rcases h with ⟨x, rfl⟩ | rfl
  · refine ⟨Set.singleton_nonempty x, fun g => ?_⟩
    rw [Set.smul_set_singleton]
    by_cases h : g • x = x
    · exact Or.inl (by rw [h])
    · exact Or.inr (by simpa using fun e => h e.symm)
  · exact ⟨Set.univ_nonempty, fun g => Or.inl Set.smul_set_univ⟩

/-- A block that meets its translate is equal to it. -/
theorem Block.eq_of_mem {B : Set X} (hB : Block G B) {g : G} {y : X} (h1 : y ∈ g • B)
    (h2 : y ∈ B) : g • B = B :=
  (hB.2 g).resolve_right fun h => (h ▸ (⟨h1, h2⟩ : y ∈ (g • B) ∩ B) : y ∈ (∅ : Set X))

end Arche.Lessons.CertFour.LinIwasawa.Shared
