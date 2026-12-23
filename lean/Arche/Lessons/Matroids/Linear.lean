import Mathlib

namespace Arche.Lessons.Matroids.Linear
open Finset
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

def Largest (I : Finset E → Prop) (X A : Finset E) :=
  A ⊆ X ∧ I A ∧ ∀ B, B ⊆ X → I B → B.card ≤ A.card

open Module Submodule
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (v : E → V)

def Free (A : Finset E) := LinearIndepOn K v (A : Set E)
def space (A : Finset E) := span K (v '' (A : Set E))

omit [DecidableEq E] in
lemma dimension {A : Finset E} (a : Free K v A) :
    finrank K (space K v A) = A.card := by
  have k := finrank_span_eq_card (show LinearIndependent K (fun x : A => v x) from a)
  have eq : Set.range (fun x : A => v x) = v '' (A : Set E) := by
    ext z
    simp
  rw [eq, Fintype.card_coe] at k
  exact k

lemma outside {A : Finset E} (a : Free K v A) {x : E} (hx : v x ∉ space K v A) :
    x ∉ A ∧ Free K v (insert x A) := by
  refine ⟨fun xa => hx (subset_span (Set.mem_image_of_mem v xa)), ?_⟩
  unfold Free at *
  rw [coe_insert]
  exact a.insert hx

lemma rules : Rules (Free K v) := by
  constructor
  · simp [Free]
  · intro A B ab b
    exact LinearIndepOn.mono b (coe_subset.mpr ab)
  · intro A B a b lt
    have out : ∃ x ∈ B, v x ∉ space K v A := by
      by_contra! no
      have sub : space K v B ≤ space K v A := span_le.mpr (by
        rintro _ ⟨x,hx,rfl⟩
        exact no x hx)
      have : FiniteDimensional K (space K v A) := by
        unfold space
        exact FiniteDimensional.span_of_finite K ((finite_toSet A).image v)
      have k := Submodule.finrank_mono sub
      rw [dimension K v b, dimension K v a] at k
      exact lt.not_ge k
    obtain ⟨x,xb,hx⟩ := out
    obtain ⟨xa,i⟩ := outside K v a hx
    exact ⟨x,mem_sdiff.mpr ⟨xb,xa⟩,i⟩

/-- comb.matroids.linear.proof -/
theorem vectorMatroid : Rules (Free K v) ∧ ∀ X A, Largest (Free K v) X A →
    A.card = finrank K (space K v X) := by
  refine ⟨rules K v, ?_⟩
  rintro X A ⟨ax,a,m⟩
  have spans : space K v X ≤ space K v A := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    by_contra out
    obtain ⟨xa,i⟩ := outside K v a out
    have := m _ (insert_subset hx ax) i
    simp [xa] at this
  have eq := le_antisymm spans (span_mono (Set.image_mono (coe_subset.mpr ax)))
  rw [eq, dimension K v a]

end Arche.Lessons.Matroids.Linear
