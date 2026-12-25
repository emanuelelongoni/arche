import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Arche.Developments.WhoIsResponsible.Claim2

/-!
Certificate for the claim `m2` of
`dev.grp.order.algebraic-closure-operator.who-is-responsible`, stated at the atom "Too much to hope for".
-/

/-- A set of natural numbers is closed if it is finite or contains all numbers. -/
def Closed (C : Set ℕ) : Prop := C.Finite ∨ C = Set.univ

/-- The closure of `A`: the intersection of all closed sets that contain `A`. -/
def closure (A : Set ℕ) : Set ℕ := ⋂₀ {C | Closed C ∧ A ⊆ C}

/-- The even numbers. -/
def evens : Set ℕ := {n | ∃ k, n = 2 * k}

/-- The set `{0, 2, 4, …, 2n}`. -/
def firstEvens (n : ℕ) : Set ℕ := {m | ∃ k ≤ n, m = 2 * k}

theorem closed_sInter (𝓖 : Set (Set ℕ)) (h : ∀ C ∈ 𝓖, Closed C) : Closed (⋂₀ 𝓖) := by
  by_cases all : ∀ C ∈ 𝓖, C = Set.univ
  · exact .inr (Set.sInter_eq_univ.2 all)
  · push Not at all
    obtain ⟨C, hC, hne⟩ := all
    exact .inl (((h C hC).resolve_right hne).subset (Set.sInter_subset_of_mem hC))

theorem evens_infinite : ¬ evens.Finite := fun h =>
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
    (fun a b (h : 2 * a = 2 * b) => by omega) (fun k => (⟨k, rfl⟩ : 2 * k ∈ evens)) h

theorem firstEvens_finite (n : ℕ) : (firstEvens n).Finite := by
  refine (Set.finite_le_nat (2 * n)).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  exact Nat.mul_le_mul_left 2 hk

theorem iUnion_firstEvens : ⋃ n, firstEvens n = evens := by
  ext m
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, k, _, e⟩ => ⟨k, e⟩, fun ⟨k, e⟩ => ⟨k, k, le_rfl, e⟩⟩

theorem one_notMem : 1 ∉ evens := fun ⟨_, _⟩ => by omega

/-- The claim `m2`. -/
theorem certificate :
    -- intersections of closed sets are closed, and `ℕ` is the intersection of no sets
    ((∀ 𝓖 : Set (Set ℕ), (∀ C ∈ 𝓖, Closed C) → Closed (⋂₀ 𝓖)) ∧ ⋂₀ (∅ : Set (Set ℕ)) = Set.univ) ∧
    -- so the closure of a set is the smallest closed set that contains it
    (∀ A, IsLeast {C | Closed C ∧ A ⊆ C} (closure A)) ∧
    -- the closure of the set of even numbers is `ℕ`
    closure evens = Set.univ ∧
    -- `1` is in it and lies in the closure of no finite set of even numbers
    (1 ∈ closure evens ∧ ∀ F ⊆ evens, F.Finite → 1 ∉ closure F) ∧
    -- `{0}`, `{0, 2}`, `{0, 2, 4}`, … are closed, each lies in the next, and the union is not closed
    (firstEvens 0 = {0} ∧ firstEvens 1 = {0, 2} ∧ firstEvens 2 = {0, 2, 4}) ∧
    (∀ n, Closed (firstEvens n) ∧ firstEvens n ⊆ firstEvens (n + 1)) ∧
    ¬ Closed (⋃ n, firstEvens n) := by
  have all : closure evens = Set.univ := Set.sInter_eq_univ.2 fun C hC =>
    hC.1.resolve_left fun h => evens_infinite (h.subset hC.2)
  refine ⟨⟨closed_sInter, Set.sInter_empty⟩, fun A => ⟨⟨closed_sInter _ fun _ h => h.1,
    Set.subset_sInter fun _ h => h.2⟩, fun _ h => Set.sInter_subset_of_mem h⟩, all,
    ⟨all ▸ Set.mem_univ 1, fun F hF fF h => one_notMem (hF (h F ⟨.inl fF, subset_rfl⟩))⟩,
    ⟨?_, ?_, ?_⟩, fun n => ⟨.inl (firstEvens_finite n), ?_⟩, ?_⟩
  · ext m
    exact ⟨fun ⟨k, hk, e⟩ => show m = 0 by omega, fun h => ⟨0, le_rfl, h⟩⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk, e⟩ => by omega, fun h => ⟨m / 2, by omega, by omega⟩⟩
  · ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk, e⟩ => by omega, fun h => ⟨m / 2, by omega, by omega⟩⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rw [iUnion_firstEvens]
    rintro (h | h)
    · exact evens_infinite h
    · exact one_notMem (h ▸ Set.mem_univ 1)

end Arche.Developments.WhoIsResponsible.Claim2
