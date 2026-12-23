import Arche.Lessons.Learning.Shatter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Families of subsets of a finite set

The passage between a family of sets inside a finite set `S` and a finite family of finite sets,
the number of small subsets, and the remark in `prob.learning.sauer` that the bound is sharp.
-/

namespace Arche.Lessons.Learning.SharedA

open Finset Shatter

variable {X : Type*}

/-- Every subset of `T` is `A ∩ T` for a member `A` of a finite family of finite sets. -/
def Cuts [DecidableEq X] (𝒜 : Finset (Finset X)) (T : Finset X) : Prop :=
  ∀ B ⊆ T, ∃ A ∈ 𝒜, A ∩ T = B

/-- The number of the subsets with at most `d` elements. -/
theorem card_small (S : Finset X) (d : ℕ) :
    #{A ∈ S.powerset | #A ≤ d} = ∑ i ∈ range (d + 1), (#S).choose i := by
  classical
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (d + 1))]
  · refine sum_congr rfl fun i hi => ?_
    rw [← card_powersetCard]
    congr 1
    ext A
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.1 hi
    constructor
    · rintro ⟨⟨h, _⟩, e⟩
      exact ⟨h, e⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨h, by omega⟩, e⟩
  · intro A hA
    simp only [coe_filter, Set.mem_ofPred_eq] at hA
    simp only [coe_range, Set.mem_Iio]
    omega

open Classical in
/-- The members of a family inside `S`, as finite sets. -/
noncomputable def members (F : Set (Set X)) (S : Finset X) : Finset (Finset X) :=
  {A ∈ S.powerset | (A : Set X) ∈ F}

theorem mem_members {F : Set (Set X)} {S A : Finset X} :
    A ∈ members F S ↔ A ⊆ S ∧ (A : Set X) ∈ F := by
  simp [members]

theorem card_members {F : Set (Set X)} {S : Finset X} (hF : ∀ A ∈ F, A ⊆ (S : Set X)) :
    #(members F S) = F.ncard := by
  classical
  have e : F = (fun A : Finset X => (A : Set X)) '' (members F S : Set (Finset X)) := by
    ext A
    constructor
    · intro hA
      obtain ⟨A', rfl⟩ := (S.finite_toSet.subset (hF A hA)).exists_finset_coe
      exact ⟨A', mem_coe.2 (mem_members.2 ⟨coe_subset.1 (hF _ hA), hA⟩), rfl⟩
    · rintro ⟨A', hA, rfl⟩
      exact (mem_members.1 (mem_coe.1 hA)).2
  conv_rhs => rw [e]
  rw [Set.ncard_image_of_injective _ coe_injective, Set.ncard_coe_finset]

theorem Cuts.shatters [DecidableEq X] {F : Set (Set X)} {S T : Finset X}
    (h : Cuts (members F S) T) : Shatters F T := by
  intro B hB
  obtain ⟨B', rfl⟩ := (T.finite_toSet.subset hB).exists_finset_coe
  obtain ⟨A, hA, e⟩ := h B' (coe_subset.1 hB)
  exact ⟨A, (mem_members.1 hA).2, by rw [← coe_inter, e]⟩

/-- The remark in `prob.learning.sauer`: the family of all subsets with at most `d` elements has
exactly as many members as the bound says, and shatters no set with `d + 1` elements. -/
theorem sharp (S : Finset X) (d : ℕ) :
    ∃ F : Set (Set X), (∀ A ∈ F, A ⊆ (S : Set X)) ∧
      F.ncard = ∑ i ∈ range (d + 1), (#S).choose i ∧
      ∀ T : Finset X, #T = d + 1 → ¬ Shatters F T := by
  classical
  refine ⟨(fun A : Finset X => (A : Set X)) '' ↑({A ∈ S.powerset | #A ≤ d} : Finset (Finset X)),
    ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact coe_subset.2 (mem_powerset.1 (mem_filter.1 (mem_coe.1 hA)).1)
  · rw [Set.ncard_image_of_injective _ coe_injective, Set.ncard_coe_finset, card_small]
  · intro T hT h
    obtain ⟨_, ⟨A, hA, rfl⟩, e⟩ := h T subset_rfl
    have h1 : T ⊆ A := coe_subset.1 (Set.inter_eq_right.1 e)
    have h2 := card_le_card h1
    have h3 := (mem_filter.1 (mem_coe.1 hA)).2
    omega

end Arche.Lessons.Learning.SharedA
