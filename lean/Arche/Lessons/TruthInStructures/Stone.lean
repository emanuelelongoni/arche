import Mathlib
namespace Arche.Lessons.TruthInStructures.Stone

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

def Point (B : Type*) [BooleanAlgebra B] := {s : Set B // Ultra s}
def basic (a : B) : Set (Point B) := {x | a ∈ x.val}

lemma meet (a b : B) : basic (a ⊓ b) = basic a ∩ basic b := by
  ext x
  exact ⟨fun m => ⟨x.property.up m inf_le_left,x.property.up m inf_le_right⟩,
    fun m => x.property.meet m.1 m.2⟩

lemma complB (a : B) : basic aᶜ = (basic a)ᶜ := by
  ext x
  exact ⟨fun n m => exclusive x.property.toProper m n,
    fun m => (x.property.either a).resolve_left m⟩

lemma joinB (a b : B) : basic (a ⊔ b) = basic a ∪ basic b := by
  apply compl_injective
  rw [← complB,compl_sup,meet,complB,complB,Set.compl_union]

lemma inj : Function.Injective (basic (B := B)) := by
  have reflect {a b : B} (e : basic a = basic b) : a ≤ b := by
    by_contra h
    obtain ⟨t,u,m,n⟩ := separate h
    exact n (show (⟨t,u⟩ : Point B) ∈ basic b by rw [← e]; exact m)
  exact fun _ _ e => le_antisymm (reflect e) (reflect e.symm)

instance topology : TopologicalSpace (Point B) where
  IsOpen U := ∀ x ∈ U, ∃ a : B, x ∈ basic a ∧ basic a ⊆ U
  isOpen_univ := fun x _ => ⟨⊤,x.property.one,Set.subset_univ _⟩
  isOpen_inter := by
    intro U V l r x m
    obtain ⟨a,p,i⟩ := l x m.1
    obtain ⟨b,q,j⟩ := r x m.2
    exact ⟨a ⊓ b,by rw [meet]; exact ⟨p,q⟩,by rw [meet]; exact Set.inter_subset_inter i j⟩
  isOpen_sUnion := by
    rintro U l x ⟨V,m,n⟩
    obtain ⟨a,p,i⟩ := l V m x n
    exact ⟨a,p,i.trans (Set.subset_sUnion_of_mem m)⟩

lemma opened (a : B) : IsOpen (basic a) := fun _ m => ⟨a,m,Set.Subset.rfl⟩

lemma haus : T2Space (Point B) := by
  rw [t2Space_iff]
  intro x y ne
  have diff : ∃ a, a ∈ x.val ∧ a ∉ y.val := by
    by_contra! h
    apply ne
    apply Subtype.ext
    ext a
    refine ⟨h a,fun m => ?_⟩
    exact (x.property.either a).resolve_right fun n =>
      exclusive y.property.toProper m (h _ n)
  obtain ⟨a,m,n⟩ := diff
  exact ⟨_,_,opened a,opened aᶜ,m,by rw [complB]; exact n,
    by rw [complB]; exact disjoint_compl_right⟩

lemma finiteJoin {I : Type*} (f : I → B) (s : Finset I) :
    basic (s.sup f) = ⋃ i ∈ s, basic (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty,Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact Set.eq_empty_of_forall_notMem fun x => x.property.zero
  | insert i s hi ih => simp [Finset.sup_insert,joinB,ih]

lemma compact : CompactSpace (Point B) := by
  classical
  apply isCompact_univ_iff.mp
  rw [isCompact_iff_finite_subcover]
  intro I U op cover
  have refineAt (x : Point B) : ∃ i a, x ∈ basic a ∧ basic a ⊆ U i := by
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
    exact ⟨i,op i x m⟩
  choose i f mem sub using refineAt
  by_contra bad
  have nz (s : Finset (Point B)) : ¬ (s.sup f)ᶜ ≤ ⊥ := by
    intro l
    have e : s.sup f = ⊤ := by simpa using compl_le_compl l
    apply bad
    refine ⟨s.image i,fun x _ => ?_⟩
    have m : x ∈ basic (s.sup f) := by rw [e]; exact x.property.one
    rw [finiteJoin] at m
    obtain ⟨y,hy,r⟩ := Set.mem_iUnion₂.mp m
    exact Set.mem_iUnion₂.mpr ⟨i y,Finset.mem_image_of_mem _ hy,sub y r⟩
  let G := {b : B | ∃ s : Finset (Point B), (s.sup f)ᶜ ≤ b}
  have proper : Proper G := by
    refine ⟨⟨∅,le_top⟩,fun ⟨s,l⟩ => nz s l,?_,?_⟩
    · rintro a b ⟨s,h⟩ ⟨t,k⟩
      exact ⟨s ∪ t,by rw [Finset.sup_union,compl_sup]; exact inf_le_inf h k⟩
    · rintro a b ⟨s,h⟩ l
      exact ⟨s,h.trans l⟩
  obtain ⟨t,j,u⟩ := extend proper
  let x : Point B := ⟨t,u⟩
  exact exclusive u.toProper (show f x ∈ t from mem x) (j ⟨{x},by simp⟩)

lemma clopens (C : Set (Point B)) : IsClopen C ↔ ∃ a, basic a = C := by
  classical
  constructor
  · intro h
    let : CompactSpace (Point B) := compact
    have localBase (x : C) : ∃ a, x.val ∈ basic a ∧ basic a ⊆ C :=
      h.isOpen x.val x.property
    choose f m sub using localBase
    obtain ⟨s,r⟩ := isCompact_iff_finite_subcover.mp h.isClosed.isCompact
      (fun x => basic (f x)) (fun _ => opened _) (fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x,hx⟩,m _⟩)
    exact ⟨s.sup f,by rw [finiteJoin]; exact Set.Subset.antisymm (Set.iUnion₂_subset fun x _ => sub x) r⟩
  · rintro ⟨a,rfl⟩
    exact ⟨isOpen_compl_iff.mp (by rw [← complB]; exact opened _),opened a⟩

/-- logic.models.stone.proof: operation-preserving bijection onto the clopens. -/
theorem stone (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    CompactSpace (Point B) ∧ T2Space (Point B) ∧
    Function.Injective (basic (B := B)) ∧
    (∀ C : Set (Point B), IsClopen C ↔ ∃ a, basic a = C) ∧
    (∀ a b : B, basic (a ⊓ b) = basic a ∩ basic b) ∧
    (∀ a : B, basic aᶜ = (basic a)ᶜ) ∧
    (∀ a b : B, basic (a ⊔ b) = basic a ∪ basic b) :=
  ⟨compact,haus,inj,clopens,meet,complB,joinB⟩

end Arche.Lessons.TruthInStructures.Stone
