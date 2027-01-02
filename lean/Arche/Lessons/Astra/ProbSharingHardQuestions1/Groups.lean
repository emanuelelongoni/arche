import Arche.Lessons.Astra.ProbSharingHardQuestions1.Shared

/-! Minimal groups, recovery by summation and the antichain after deleting one person. -/

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Groups

open Arche.Lessons.FiniteChance Space Entropy Finset Gain Shared
open scoped Classical
noncomputable section

variable {P Ω G : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [AddCommGroup G] [Fintype G]

variable {Γ : Rule P}

omit [DecidableEq P] in
theorem member (A : GroupIndex Γ) : Nonempty (↥A.val) := by
  have ne : A.val ≠ ∅ := by
    intro e
    have := A.property.1
    rw [e] at this
    exact Γ.empty this
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp ne
  exact ⟨⟨i,hi⟩⟩

omit [DecidableEq P] in
theorem contained (B : Finset P) (hB : Γ.allowed B) :
    ∃ A : GroupIndex Γ, A.val ⊆ B := by
  let F := B.powerset.filter Γ.allowed
  have h : B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hB⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image F Finset.card ⟨B,h⟩
  obtain ⟨ab,hallowed⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp ab
  refine ⟨⟨A,hallowed,?_⟩,sub⟩
  intro C hc hw
  exact (card_lt_card hc).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hc.1.trans sub),hw⟩))

omit [DecidableEq P] in
theorem missing (A : GroupIndex Γ) (B : Finset P) (hB : ¬ Γ.allowed B) :
    ∃ q : ↥A.val, q.val ∉ B := by
  have hn : ¬ A.val ⊆ B := fun h => hB (Γ.upward h A.property.1)
  obtain ⟨q,hq,out⟩ := not_subset.mp hn
  exact ⟨⟨q,hq⟩,out⟩

omit [Fintype G] [Fintype Ω] [DecidableEq P] in
theorem add_back {S : Ω → G} (z : Outcome Γ S) (A : GroupIndex Γ) :
    (∑ i : ↥A.val, shares Γ S i.val z ⟨A,i.property⟩) = secret Γ S z :=
  (z.2 A).property

theorem recovery {S : Ω → G} (μ : Law (Outcome Γ S)) (B : Finset P) (hb : Γ.allowed B) :
    C μ (secret Γ S) (view (shares Γ S) B) = 0 := by
  obtain ⟨A,hA⟩ := contained B hb
  apply sub_eq_zero.mpr
  apply same
  intro u v
  refine ⟨fun h => (Prod.mk.inj h).2,fun h => Prod.ext ?_ h⟩
  change secret Γ S u = secret Γ S v
  rw [← add_back u A,← add_back v A]
  refine sum_congr rfl fun i _ => ?_
  exact congrFun ((view_eq _ _ _ _).mp h i.val (hA i.property)) ⟨A,i.property⟩

/-- An inclusion after removing i is already an inclusion before removal,
since both sets contained i. Minimality turns that inclusion into equality. -/
theorem bound (Γ : Rule P) (i : P) :
    Fintype.card (At Γ i) ≤ (Fintype.card P - 1).choose ((Fintype.card P - 1) / 2) := by
  let drop : At Γ i → Finset {j : P // j ≠ i} :=
    fun A => A.val.val.subtype (· ≠ i)
  have reflect {A B : At Γ i} (h : drop A ⊆ drop B) : A = B := by
    have sub : A.val.val ⊆ B.val.val := by
      intro j hj
      by_cases ji : j = i
      · exact ji.symm ▸ B.property
      · exact mem_subtype.mp (h (show (⟨j,ji⟩ : {j : P // j ≠ i}) ∈ drop A from
          mem_subtype.mpr hj))
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.Subset.antisymm sub (by
      by_contra he
      exact B.val.property.2 _ ⟨sub,he⟩ A.val.property.1)
  have inj : Function.Injective drop := fun _ _ e => reflect e.subset
  have anti : IsAntichain (· ⊆ ·) (↑(univ.image drop) : Set (Finset {j : P // j ≠ i})) := by
    intro C hC D hD hne h
    obtain ⟨A,_,rfl⟩ := mem_image.mp hC
    obtain ⟨B,_,rfl⟩ := mem_image.mp hD
    exact hne (congrArg drop (reflect h))
  have card : Fintype.card {j : P // j ≠ i} = Fintype.card P - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  simpa only [card_image_of_injective _ inj,card_univ,card] using anti.sperner

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Groups
