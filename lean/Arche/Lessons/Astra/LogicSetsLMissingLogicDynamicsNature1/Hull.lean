import Arche.Lessons.ModelsOfSetTheory.Reflection

namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Hull

open ZFSet FirstOrder Language Structure Cardinal
open Arche.Lessons.ModelsOfSetTheory

universe u

/-- A collapse of a substructure containing a transitive T pointwise fixes
both those points and any subset of T belonging to the substructure. -/
lemma fixed {N M T x : ZFSet.{u}} {f : N → ZFSet.{u}} (hf : Collapse.IsCollapse N M f)
    (ht : T.IsTransitive) (h : T ⊆ N) (hx : x ⊆ T) (e : x ∈ N) :
    f ⟨x,e⟩ = x := by
  have eq := Collapse.step4 hf
  have ff := Collapse.step5 eq ht h
  ext w
  rw [eq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (ff y.val (hx hy)).symm ▸ hy
  · intro hw
    exact ⟨⟨w,h (hx hw)⟩,hw,ff w (hx hw)⟩

/-- Generalize the countable construction in Reflection to a prescribed
infinite size, keeping the given subset of the transitive parameter. -/
theorem down {A T x : ZFSet.{u}} [Infinite T] (ha : A.IsTransitive)
    (ht : T.IsTransitive) (hta : T ⊆ A) (hx : x ⊆ T) (hxa : x ∈ A) :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧ #M = #T ∧ x ∈ M ∧
      ∀ σ : Language.set.Sentence, M ⊨ σ ↔ A ⊨ σ := by
  let j : T → A := fun y => ⟨y.val,hta y.property⟩
  have ij : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun a : A => a.val) e)
  let D : Set A := insert ⟨x,hxa⟩ (Set.range j)
  have d : #D ≤ #T := mk_insert_le.trans (by
    have eq : #(Set.range j) = #T := by simpa using mk_range_eq_of_injective ij
    rw [eq,mk_add_one_eq])
  have hs : Countable Language.set.Symbols := by
    have : ∀ n, Countable (Language.set.Relations n) := fun n ↦ Finite.to_countable
    have : ∀ n, Countable (Language.set.Functions n) := fun n ↦ inferInstanceAs (Countable Empty)
    exact inferInstanceAs (Countable ((Σ n, Language.set.Functions n) ⊕ Σ n, Language.set.Relations n))
  obtain ⟨S,hD,hS⟩ := exists_elementarySubstructure_card_eq Language.set (M := A) D (#T)
    (aleph0_le_mk T) (by simpa using d)
    (by
      have h : Language.set.card ≤ ℵ₀ := Cardinal.mk_le_aleph0 (α := Language.set.Symbols)
      exact (show lift Language.set.card ≤ ℵ₀ by simpa using Cardinal.lift_le.{u+1}.mpr h).trans
        (by simp))
    (by simpa using mk_le_of_injective ij)
  let val : S → ZFSet.{u} := fun y => y.val.val
  let N := ZFSet.range val
  have mem (z : S) : val z ∈ N := mem_range.mpr ⟨z,rfl⟩
  have tn : T ⊆ N := by
    intro y hy
    exact mem ⟨j ⟨y,hy⟩,hD (Set.mem_insert_of_mem _ (Set.mem_range_self _))⟩
  have xn : x ∈ N := mem ⟨⟨x,hxa⟩,hD (Set.mem_insert _ _)⟩
  have sep : Collapse.Separated N := by
    intro a ha' b hb' ne
    obtain ⟨s,rfl⟩ := mem_range.mp ha'
    obtain ⟨t,rfl⟩ := mem_range.mp hb'
    have extST := set.realize_extensionality.mp
      ((S.realize_sentence _).mpr ha.realize_extensionality) s t
    by_contra bad
    refine ne (congrArg val (extST fun z => ?_))
    change val z ∈ val s ↔ val z ∈ val t
    by_contra b
    exact bad ⟨val z,mem z,by tauto⟩
  obtain ⟨⟨M,⟨f,hf⟩,_⟩,_,_⟩ := Collapse.collapse N sep
  let g : S → M := fun z => ⟨f ⟨val z,mem z⟩,(hf.image _).mpr ⟨_,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b e
      have h : (⟨val a,mem a⟩ : N) = ⟨val b,mem b⟩ := hf.injective (congrArg Subtype.val e)
      exact Subtype.ext (Subtype.ext (congrArg (fun y : N => y.val) h))
    · rintro ⟨w,hw⟩
      obtain ⟨y,rfl⟩ := (hf.image _).mp hw
      obtain ⟨z,hz⟩ := mem_range.mp y.property
      exact ⟨z,Subtype.ext (congrArg f (Subtype.ext hz))⟩
  let E : S ≃[Language.set] M :=
    { Equiv.ofBijective g bij with
      map_fun' := fun {n} F => by cases F
      map_rel' := by
        rintro _ ⟨⟩ a
        exact (hf.mem_iff _ _).symm }
  refine ⟨M,hf.transitive,(Cardinal.mk_congr E.toEquiv).symm.trans ?_,
    (hf.image _).mpr ⟨_,fixed hf ht tn hx xn⟩,fun σ =>
      (StrongHomClass.realize_sentence E σ).symm.trans (S.realize_sentence σ)⟩
  simpa using hS

end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Hull
