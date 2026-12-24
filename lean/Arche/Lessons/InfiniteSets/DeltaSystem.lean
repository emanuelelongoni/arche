import Mathlib

namespace Arche.Lessons.InfiniteSets.DeltaSystem

open Set
variable {α : Type*}

def HasCore (F : Set (Set α)) :=
  ∃ G ⊆ F, ¬ G.Countable ∧ ∃ R : Set α, R.Finite ∧ G.Pairwise (fun A B => A ∩ B = R)

lemma uniformSize (F : Set (Set α)) (hu : ¬ F.Countable) :
    ∃ n : ℕ, ¬ {A ∈ F | A.ncard = n}.Countable := by
  by_contra! h
  apply hu
  apply (countable_iUnion h).mono
  exact fun A ha => mem_iUnion.mpr ⟨A.ncard,ha,rfl⟩

lemma sparse (F : Set (Set α)) (hu : ¬ F.Countable)
    (hf : ∀ A ∈ F, A.Finite) (hne : ∀ A ∈ F, A.Nonempty)
    (thin : ∀ x : α, {A ∈ F | x ∈ A}.Countable) : HasCore F := by
  let D := {G : Set (Set α) | G ⊆ F ∧ G.Pairwise Disjoint}
  have bound : ∀ c ⊆ D, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ U ∈ D, ∀ B ∈ c, B ⊆ U := by
    intro c hc chain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun B hb => subset_sUnion_of_mem hb⟩
    · exact sUnion_subset fun B hb => (hc hb).1
    · exact (pairwise_sUnion chain.directedOn).mpr fun B hb => (hc hb).2
  obtain ⟨G,_,hg⟩ := zorn_subset_nonempty D bound ∅ (by simp [D])
  obtain ⟨sub,pw⟩ := hg.prop
  have hits (A : Set α) (ha : A ∈ F) : ∃ x ∈ ⋃₀ G, x ∈ A := by
    by_contra! miss
    have extG : insert A G ∈ D := by
      refine ⟨insert_subset ha sub, pairwise_insert.mpr ⟨pw,?_⟩⟩
      intro B hb _
      have d : Disjoint A B := disjoint_left.mpr fun x hx hy =>
        miss x (mem_sUnion.mpr ⟨B,hb,hy⟩) hx
      exact ⟨d,d.symm⟩
    have ag : A ∈ G := hg.le_of_ge extG (subset_insert _ _) (mem_insert _ _)
    obtain ⟨x,hx⟩ := hne A ha
    exact miss x (mem_sUnion.mpr ⟨A,ag,hx⟩) hx
  have large : ¬ G.Countable := by
    intro cg
    have cu := cg.sUnion (fun A ha => (hf A (sub ha)).countable)
    apply hu
    apply (cu.biUnion (fun x _ => thin x)).mono
    intro A ha
    obtain ⟨x,hx,hxa⟩ := hits A ha
    exact mem_iUnion₂.mpr ⟨x,hx,ha,hxa⟩
  exact ⟨G,sub,large,∅,finite_empty,fun _ ha _ hb ne =>
    disjoint_iff_inter_eq_empty.mp (pw ha hb ne)⟩

lemma uniformCore (n : ℕ) (F : Set (Set α)) (hu : ¬ F.Countable)
    (hf : ∀ A ∈ F, A.Finite) (size : ∀ A ∈ F, A.ncard = n) : HasCore F := by
  induction n generalizing F with
  | zero =>
    exfalso
    apply hu
    exact (countable_singleton ∅).mono fun A ha =>
      mem_singleton_iff.mpr ((ncard_eq_zero (hf A ha)).mp (size A ha))
  | succ n ih =>
    by_cases pop : ∃ x : α, ¬ {A ∈ F | x ∈ A}.Countable
    · obtain ⟨x,hx⟩ := pop
      let H := {A ∈ F | x ∈ A}
      let del := fun A : Set α => A \ {x}
      let add := fun A : Set α => insert x A
      have back (A : Set α) (ha : A ∈ H) : add (del A) = A := by
        have := ha.2
        ext y
        simp [add,del]
        grind
      have big : ¬ (del '' H).Countable := by
        intro c
        apply hx
        apply (c.image add).mono
        exact fun A ha => ⟨_,mem_image_of_mem del ha,back A ha⟩
      have fin : ∀ B ∈ del '' H, B.Finite := by
        rintro _ ⟨A,ha,rfl⟩
        exact (hf A ha.1).subset sdiff_subset
      have sz : ∀ B ∈ del '' H, B.ncard = n := by
        rintro _ ⟨A,ha,rfl⟩
        simp [del,ncard_sdiff_singleton_of_mem ha.2,size A ha.1]
      obtain ⟨G,sub,large,R,fr,pw⟩ := ih _ big fin sz
      have undo (A : Set α) (ha : A ∈ G) : del (add A) = A := by
        obtain ⟨B,hb,rfl⟩ := sub ha
        rw [back B hb]
      refine ⟨add '' G, ?_, ?_, insert x R, fr.insert x, ?_⟩
      · rintro _ ⟨A,ha,rfl⟩
        obtain ⟨B,hb,rfl⟩ := sub ha
        rw [back B hb]
        exact hb.1
      · intro c
        apply large
        apply (c.image del).mono
        exact fun A ha => ⟨_,mem_image_of_mem add ha,undo A ha⟩
      · rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ ne
        rw [← pw ha hb (fun e => ne (congrArg add e))]
        ext y
        simp [add, or_and_left]
    · push Not at pop
      exact sparse F hu hf (fun A ha => (ncard_pos (hf A ha)).mp (by rw [size A ha]; omega)) pop

/-- set.size.delta-system.proof. Thin by size, then use deletion or Zorn's lemma. -/
theorem deltaSystem (F : Set (Set α)) (hu : ¬ F.Countable)
    (hf : ∀ A ∈ F, A.Finite) : HasCore F := by
  obtain ⟨n,h⟩ := uniformSize F hu
  obtain ⟨G,sub,rest⟩ := uniformCore n _ h (fun A ha => hf A ha.1) (fun _ ha => ha.2)
  exact ⟨G,fun _ ha => (sub ha).1,rest⟩

end Arche.Lessons.InfiniteSets.DeltaSystem
