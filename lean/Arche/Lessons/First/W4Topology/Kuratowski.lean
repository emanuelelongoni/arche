import Mathlib.Topology.Closure
import Mathlib.Tactic

/-!
# Kuratowski's rules for closure

Certificate for `top.nearness.kuratowski.proof`. The topology is built from the operation `c`:
a set is open if `c` leaves its complement alone. From Mathlib only the fact that the closure is
the smallest closed set around a set is used, which the prose takes from `top.nearness.touching`.
-/

namespace Arche.Lessons.First.W4Topology.Kuratowski

open Set Topology

universe u

/-- The rules (K1) to (K4). -/
structure Rules {X : Type u} (c : Set X → Set X) : Prop where
  k1 : c ∅ = ∅
  k2 : ∀ A, A ⊆ c A
  k3 : ∀ A, c (c A) = c A
  k4 : ∀ A B, c (A ∪ B) = c A ∪ c B

variable {X : Type u}

/-- Step 1: the closure of a topological space satisfies the rules. -/
theorem rules_closure [TopologicalSpace X] : Rules (closure : Set X → Set X) where
  k1 := subset_empty_iff.1 (closure_minimal Subset.rfl isClosed_empty)
  k2 _ := subset_closure
  k3 _ := Subset.antisymm (closure_minimal Subset.rfl isClosed_closure) subset_closure
  k4 A B := by
    apply Subset.antisymm
    · exact closure_minimal (union_subset_union subset_closure subset_closure)
        (isClosed_closure.union isClosed_closure)
    · exact union_subset
        (closure_minimal (subset_union_left.trans subset_closure) isClosed_closure)
        (closure_minimal (subset_union_right.trans subset_closure) isClosed_closure)

/-- Step 2: the operation respects inclusion. -/
theorem Rules.mono {c : Set X → Set X} (h : Rules c) {A B : Set X} (hAB : A ⊆ B) :
    c A ⊆ c B := by
  have hB : c B = c A ∪ c B := by rw [← h.k4, union_eq_self_of_subset_left hAB]
  rw [hB]
  exact subset_union_left

/-- Step 3: an intersection of fixed sets is fixed. -/
theorem Rules.fixed_sInter {c : Set X → Set X} (h : Rules c) (S : Set (Set X))
    (hS : ∀ F ∈ S, c F = F) : c (⋂₀ S) = ⋂₀ S := by
  apply Subset.antisymm _ (h.k2 _)
  apply subset_sInter
  intro F hF
  have := h.mono (sInter_subset_of_mem hF)
  rwa [hS F hF] at this

/-- Step 3: the complements of the fixed sets form a topology. -/
@[instance_reducible] def Rules.topology {c : Set X → Set X} (h : Rules c) : TopologicalSpace X where
  IsOpen U := c Uᶜ = Uᶜ
  isOpen_univ := by rw [compl_univ, h.k1]
  isOpen_inter U V hU hV := by rw [compl_inter, h.k4, hU, hV]
  isOpen_sUnion S hS := by
    rw [compl_sUnion]
    apply h.fixed_sInter
    rintro _ ⟨U, hU, rfl⟩
    exact hS U hU

/-- Step 3: the closed sets of this topology are the fixed sets. -/
theorem Rules.closed_iff {c : Set X → Set X} (h : Rules c) (F : Set X) :
    IsClosed[h.topology] F ↔ c F = F := by
  rw [← @isOpen_compl_iff X F h.topology]
  change c Fᶜᶜ = Fᶜᶜ ↔ _
  rw [compl_compl]

/-- Step 4: the closure in this topology is `c`. -/
theorem Rules.closure_eq {c : Set X → Set X} (h : Rules c) (A : Set X) :
    @closure X h.topology A = c A := by
  let _ := h.topology
  apply Subset.antisymm
  · exact closure_minimal (h.k2 A) ((h.closed_iff _).2 (h.k3 A))
  · have hF : c (closure A) = closure A := (h.closed_iff _).1 isClosed_closure
    rw [← hF]
    exact h.mono subset_closure

/-- In any space a set is closed exactly if it is its own closure. -/
theorem closed_iff_closure (t : TopologicalSpace X) (F : Set X) :
    IsClosed[t] F ↔ @closure X t F = F :=
  ⟨fun h => Subset.antisymm (closure_minimal Subset.rfl h) subset_closure,
    fun h => h ▸ isClosed_closure⟩

/-- Step 5: a topology is determined by its closures. -/
theorem determined (s t : TopologicalSpace X)
    (h : ∀ A, @closure X s A = @closure X t A) : s = t := by
  have closed : ∀ F, IsClosed[s] F ↔ IsClosed[t] F := fun F => by
    rw [closed_iff_closure s, closed_iff_closure t, h]
  apply TopologicalSpace.ext
  funext U
  apply propext
  have := closed Uᶜ
  rwa [@isClosed_compl_iff X s, @isClosed_compl_iff X t] at this

/-- Certifies `top.nearness.kuratowski.proof`, parts (a) and (b). -/
theorem kuratowski :
    (∀ (X : Type u) [TopologicalSpace X], Rules (closure : Set X → Set X)) ∧
    ∀ (X : Type u) (c : Set X → Set X), Rules c →
      (∃! t : TopologicalSpace X, ∀ A, @closure X t A = c A) ∧
      ∀ t : TopologicalSpace X, (∀ A, @closure X t A = c A) →
        ∀ F, IsClosed[t] F ↔ c F = F := by
  refine ⟨fun _ _ => rules_closure, fun X c h => ⟨⟨h.topology, h.closure_eq, ?_⟩, ?_⟩⟩
  · intro t ht
    exact determined t h.topology fun A => (ht A).trans (h.closure_eq A).symm
  · intro t ht F
    rw [closed_iff_closure t, ht]

end Arche.Lessons.First.W4Topology.Kuratowski
