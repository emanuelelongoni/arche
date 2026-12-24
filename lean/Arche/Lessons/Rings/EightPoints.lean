import Mathlib

namespace Arche.EightPoints

abbrev Block := Finset ℕ

def X : Block := {1, 2, 3, 4, 5, 6, 7, 8}
def pairs : Finset Block := {{2, 3}, {2, 4}, {2, 5}}
def lower : Finset Block := insert {2} pairs
def core : Block := {1, 2, 3, 4, 5}
def upper : Finset Block :=
  {core, insert 7 core, insert 8 core, insert 7 (insert 8 core), X}
def family : Finset Block := lower ∪ upper

set_option maxRecDepth 4000

theorem inventory : family.card = 9 ∧ X ∈ family ∧
    (∀ A ∈ family, A ⊆ X) ∧ pairs ⊆ family := by decide

theorem binary {A B : Block} (ha : A ∈ family) (hb : B ∈ family) : A ∩ B ∈ family := by
  have ll : ∀ a ∈ lower, ∀ b ∈ lower, a ∩ b ∈ lower := by decide
  have lu : ∀ a ∈ lower, ∀ b ∈ upper, a ⊆ b := by decide
  have uu : ∀ a ∈ upper, ∀ b ∈ upper, a ∩ b ∈ upper := by decide
  rcases Finset.mem_union.mp ha with a | a <;> rcases Finset.mem_union.mp hb with b | b
  · exact Finset.mem_union.mpr (.inl (ll A a B b))
  · rwa [Finset.inter_eq_left.mpr (lu A a B b)]
  · rwa [Finset.inter_eq_right.mpr (lu B b A a)]
  · exact Finset.mem_union.mpr (.inr (uu A a B b))

def common (S : Finset Block) : Block := X.filter fun x => ∀ A ∈ S, x ∈ A

theorem empty : common ∅ = X := by simp [common]

theorem closed (S : Finset Block) (hs : S ⊆ family) : common S ∈ family := by
  induction S using Finset.induction_on with
  | empty => rw [empty]; exact inventory.2.1
  | @insert A S _ ih =>
    have e : common (insert A S) = A ∩ common S := by
      ext x
      simp [common]
      tauto
    rw [e]
    exact binary (hs (Finset.mem_insert_self _ _))
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))

theorem intersections (S : Set Block) (hs : S ⊆ ↑family) :
    ∃ B ∈ family, ∀ x, x ∈ B ↔ x ∈ X ∧ ∀ A ∈ S, x ∈ A := by
  have hf := family.finite_toSet.subset hs
  have ht : hf.toFinset ⊆ family := fun _ h => hs (hf.mem_toFinset.mp h)
  exact ⟨_, closed _ ht, by simp [common]⟩

def bounds : Finset Block := family.filter fun B => ∀ A ∈ pairs, A ⊆ B

theorem computation : common pairs = {2} ∧ pairs.biUnion id = {2, 3, 4, 5} ∧
    bounds = upper ∧ common bounds = core ∧
    pairs.biUnion id ∉ family ∧ pairs.biUnion id ⊂ core ∧
    1 ∈ core ∧ 1 ∉ pairs.biUnion id := by decide

theorem meetJoin :
    ({2} : Block) ∈ family ∧ (∀ A ∈ pairs, ({2} : Block) ⊆ A) ∧
    (∀ B ∈ family, (∀ A ∈ pairs, B ⊆ A) → B ⊆ ({2} : Block)) ∧
    core ∈ family ∧ (∀ A ∈ pairs, A ⊆ core) ∧
    (∀ B ∈ family, (∀ A ∈ pairs, A ⊆ B) → core ⊆ B) := by decide

theorem exampleFamily :
    family.card = 9 ∧ X ∈ family ∧ (∀ A ∈ family, A ⊆ X) ∧ pairs ⊆ family ∧
    common ∅ = X ∧
    (∀ S : Set Block, S ⊆ ↑family →
      ∃ B ∈ family, ∀ x, x ∈ B ↔ x ∈ X ∧ ∀ A ∈ S, x ∈ A) ∧
    common pairs = {2} ∧ pairs.biUnion id = {2, 3, 4, 5} ∧ bounds = upper ∧
    common bounds = core ∧ pairs.biUnion id ∉ family ∧ pairs.biUnion id ⊂ core ∧
    1 ∈ core ∧ 1 ∉ pairs.biUnion id ∧
    ({2} : Block) ∈ family ∧ (∀ A ∈ pairs, ({2} : Block) ⊆ A) ∧
    (∀ B ∈ family, (∀ A ∈ pairs, B ⊆ A) → B ⊆ ({2} : Block)) ∧
    core ∈ family ∧ (∀ A ∈ pairs, A ⊆ core) ∧
    (∀ B ∈ family, (∀ A ∈ pairs, A ⊆ B) → core ⊆ B) := by
  obtain ⟨size, top, subsets, sub⟩ := inventory
  obtain ⟨meet, union, ub, cap, outside, strict, one, missing⟩ := computation
  exact ⟨size, top, subsets, sub, empty, intersections, meet, union, ub, cap,
    outside, strict, one, missing, meetJoin⟩

end Arche.EightPoints
