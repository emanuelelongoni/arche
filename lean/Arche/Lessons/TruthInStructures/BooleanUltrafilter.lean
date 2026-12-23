import Mathlib
namespace Arche.Lessons.TruthInStructures.BooleanUltrafilter

variable {B : Type*} [BooleanAlgebra B]
structure Proper (s : Set B) : Prop where
  one : ⊤ ∈ s
  zero : ⊥ ∉ s
  meet : ∀ {a b}, a ∈ s → b ∈ s → a ⊓ b ∈ s
  up : ∀ {a b}, a ∈ s → a ≤ b → b ∈ s

structure Ultra (s : Set B) : Prop extends Proper s where
  either : ∀ a, a ∈ s ∨ aᶜ ∈ s

lemma exclusive {s : Set B} (h : Proper s) {a : B} (m : a ∈ s) (n : aᶜ ∈ s) :
    False := h.zero (by simpa using h.meet m n)

lemma maximal {s : Set B} (h : Proper s) :
    ∃ t, s ⊆ t ∧ Maximal Proper t := by
  refine zorn_subset_nonempty {t | Proper t} ?_ s h
  intro c hc chain ne
  obtain ⟨u,hu⟩ := ne
  have good : ∀ t ∈ c, Proper t := fun _ ht => hc ht
  refine ⟨⋃₀ c, ⟨Set.mem_sUnion.mpr ⟨u,hu,(good _ hu).one⟩, ?_, ?_, ?_⟩,
    fun _ ht => Set.subset_sUnion_of_mem ht⟩
  · rintro ⟨t,ht,m⟩
    exact (good _ ht).zero m
  · rintro a b ⟨t,ht,m⟩ ⟨v,hv,n⟩
    rcases chain.total ht hv with l|l
    · exact ⟨v,hv,(good _ hv).meet (l m) n⟩
    · exact ⟨t,ht,(good _ ht).meet m (l n)⟩
  · rintro a b ⟨t,ht,m⟩ l
    exact ⟨t,ht,(good _ ht).up m l⟩

/-- logic.models.boolean-ultrafilter.proof, steps 1 and 2. -/
theorem extend {s : Set B} (h : Proper s) : ∃ t, s ⊆ t ∧ Ultra t := by
  obtain ⟨t,i,p,m⟩ := maximal h
  refine ⟨t,i,p,fun a => ?_⟩
  by_cases ha : a ∈ t
  · exact Or.inl ha
  right
  let G := {x : B | ∃ f ∈ t, a ⊓ f ≤ x}
  have j : t ⊆ G := fun x hx => ⟨x,hx,inf_le_right⟩
  have ag : a ∈ G := ⟨⊤,p.one,inf_le_left⟩
  have zero : ⊥ ∈ G := by
    by_contra z
    apply ha
    refine m (show Proper G from ⟨j p.one,z,?_,?_⟩) j ag
    · rintro x y ⟨f,hf,l⟩ ⟨g,hg,r⟩
      exact ⟨_,p.meet hf hg,le_inf
        ((inf_le_inf_left a inf_le_left).trans l)
        ((inf_le_inf_left a inf_le_right).trans r)⟩
    · rintro x y ⟨f,hf,l⟩ r
      exact ⟨f,hf,l.trans r⟩
  obtain ⟨f,hf,l⟩ := zero
  exact p.up hf (le_compl_iff_disjoint_left.mpr (disjoint_iff_inf_le.mpr l))

/-- logic.models.boolean-ultrafilter.proof, step 3. -/
theorem separate {a b : B} (h : ¬ a ≤ b) : ∃ t, Ultra t ∧ a ∈ t ∧ b ∉ t := by
  have nz : ¬ a ⊓ bᶜ ≤ ⊥ := by
    intro l
    apply h
    simpa using (le_compl_iff_disjoint_left.mpr
      (disjoint_iff_inf_le.mpr l).symm)
  have f : Proper (Set.Ici (a ⊓ bᶜ)) :=
    ⟨le_top,nz,fun x y => le_inf x y,fun x l => le_trans x l⟩
  obtain ⟨t,i,u⟩ := extend f
  exact ⟨t,u,i inf_le_left,fun m => exclusive u.toProper m (i inf_le_right)⟩


/-- logic.models.boolean-ultrafilter.proof, extension and separation. -/
theorem ultrafilter (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    (∀ s : Set B, Proper s → ∃ t, s ⊆ t ∧ Ultra t) ∧
    (∀ a b : B, ¬ a ≤ b → ∃ t, Ultra t ∧ a ∈ t ∧ b ∉ t) :=
  ⟨fun _ h => extend h,fun _ _ h => separate h⟩

end Arche.Lessons.TruthInStructures.BooleanUltrafilter
