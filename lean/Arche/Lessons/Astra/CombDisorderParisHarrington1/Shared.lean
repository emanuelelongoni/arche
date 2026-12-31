import Arche.Lessons.Next.N7Ramsey.Infinite

/-! Regressive functions on finite subsets. All tests are restricted to the specified domain. -/

noncomputable section
namespace Arche.Lessons.Astra.CombDisorderParisHarrington1.Shared

open Finset
open scoped Classical
open Arche.Lessons.Next.N7Ramsey.Infinite (Large large_sets)
open Arche.Lessons.Astra.CombDisorderParisHarrington1

/-- The extra convention on the empty set does not affect positive arities. -/
def first (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0

def last (S : Finset ℕ) := if h : S.Nonempty then S.max' h else 0

variable {S T : Finset ℕ} {a r : ℕ}

lemma first_mem (h : S.Nonempty) : first S ∈ S := by
  rw [first, dite_eq_left h]
  exact min'_mem S h

lemma first_le (ha : a ∈ S) : first S ≤ a := by
  rw [first, dite_eq_left (show S.Nonempty from ⟨_, ha⟩)]
  exact min'_le _ _ ha

lemma lt_of_erase (ha : a ∈ S.erase (first S)) : first S < a := by
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact lt_of_le_of_ne (first_le mem) ne.symm

lemma first_of_lower (ha : a ∈ S) (lo : ∀ b ∈ S, a ≤ b) : first S = a :=
  le_antisymm (first_le ha) (lo _ (first_mem ⟨_, ha⟩))

lemma first_insert (lo : ∀ b ∈ S, a < b) : first (insert a S) = a := by
  apply first_of_lower (mem_insert_self _ _)
  intro b hb
  rcases mem_insert.mp hb with rfl | h
  · exact le_rfl
  · exact (lo b h).le

lemma last_insert (hi : ∀ b ∈ S, b < a) : last (insert a S) = a := by
  let h : (insert a S : Finset ℕ).Nonempty := ⟨a, mem_insert_self _ _⟩
  rw [last, dite_eq_left h]
  apply le_antisymm _ (le_max' _ _ (mem_insert_self a S))
  apply max'_le
  intro b hb
  rcases mem_insert.mp hb with rfl | hb
  · exact le_rfl
  · exact (hi b hb).le

/-- On a nonempty set this says precisely that the value lies between 0 and the minimum. -/
def Regressive (X : Set ℕ) (r : ℕ) (f : Finset ℕ → ℕ) : Prop :=
  ∀ S : Finset ℕ, (S : Set ℕ) ⊆ X → S.card = r → ∀ a ∈ S, f S ≤ a

def Agree (X : Set ℕ) (r : ℕ) (f : Finset ℕ → ℕ) : Prop :=
  ∀ S T : Finset ℕ, (S : Set ℕ) ⊆ X → (T : Set ℕ) ⊆ X →
    S.card = r → T.card = r → first S = first T → f S = f T

lemma Agree.mono {X Y : Set ℕ} {f : Finset ℕ → ℕ} (h : Agree X r f) (hy : Y ⊆ X) :
    Agree Y r f :=
  fun S T hs ht => h S T (hs.trans hy) (ht.trans hy)

lemma agree_one (X : Set ℕ) (f : Finset ℕ → ℕ) : Agree X 1 f := by
  intro S T _ _ hs ht e
  obtain ⟨a,rfl⟩ := card_eq_one.mp hs
  obtain ⟨b,rfl⟩ := card_eq_one.mp ht
  have sing (x : ℕ) : first {x} = x := mem_singleton.mp (first_mem (singleton_nonempty x))
  rw [sing, sing] at e
  rw [e]

example : Regressive (Set.Icc 1 4) 2 first := fun _ _ _ _ hx => first_le hx
example : first {2, 4} = 2 := first_insert (by simp)

end Arche.Lessons.Astra.CombDisorderParisHarrington1.Shared
