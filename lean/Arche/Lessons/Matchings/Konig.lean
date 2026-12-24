import Mathlib

namespace Arche.Lessons.Matchings.Konig
open Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]
abbrev Edges (A B : Type) := Finset (A × B)
def Match (E : A → B → Prop) (M : Edges A B) :=
  (∀ p ∈ M, E p.1 p.2) ∧ Set.InjOn Prod.fst (M : Set (A × B)) ∧ Set.InjOn Prod.snd (M : Set (A × B))
def Cover (E : A → B → Prop) (L : Finset A) (R : Finset B) :=
  ∀ a b, E a b → a ∈ L ∨ b ∈ R
variable {E : A → B → Prop} {M : Edges A B} {L : Finset A} {R : Finset B}

omit [Fintype A] [Fintype B] in
lemma weak (m : Match E M) (c : Cover E L R) : M.card ≤ L.card + R.card := by
  let P := fun p : A × B => p.1 ∈ L
  rw [← card_filter_add_card_filter_not (s := M) P]
  apply Nat.add_le_add
  · exact card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
      (m.2.1.mono (filter_subset _ _))
  · exact card_le_card_of_injOn Prod.snd (fun p h =>
      (c _ _ (m.1 p (mem_filter.mp h).1)).resolve_left (mem_filter.mp h).2)
      (m.2.2.mono (filter_subset _ _))

def Tight (E : A → B → Prop) := ∃ M L R, Match E M ∧ Cover E L R ∧
  M.card = L.card + R.card

lemma side (c : Cover E L R)
    (minim : ∀ X Y, Cover E X Y → L.card + R.card ≤ X.card + Y.card) :
    ∃ f : ↥L → B, Function.Injective f ∧ ∀ x : ↥L, E x (f x) ∧ f x ∉ R := by
  let N := fun x : ↥L => univ.filter fun y => E x y ∧ y ∉ R
  suffices ∀ s : Finset ↥L, s.card ≤ (s.biUnion N).card by
    simpa [N] using (all_card_le_biUnion_card_iff_existsInjective' N).mp this
  intro s
  let S := s.image (fun x => x.val)
  have sub : S ⊆ L := by
    intro x h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    exact z.property
  have hc : Cover E (L \ S) (R ∪ s.biUnion N) := by
    intro x y e
    by_cases h : y ∈ R
    · exact Or.inr (mem_union_left _ h)
    by_cases i : x ∈ S
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp i
      exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨z,hz, by simp [N,e,h]⟩))
    exact Or.inl (mem_sdiff.mpr ⟨(c x y e).resolve_right h,i⟩)
  have bound := (minim _ _ hc).trans (Nat.add_le_add_left (card_union_le _ _) _)
  rw [card_sdiff_of_subset sub] at bound
  have h := card_le_card sub
  have hs : S.card = s.card := card_image_of_injective _ Subtype.val_injective
  omega

/-- comb.order.konig.proof-by-halls-theorem -/
lemma hallWitness (E : A → B → Prop) : Tight E := by
  obtain ⟨⟨L,R⟩,hc,hmin⟩ := exists_min_image
    (univ.filter fun p : Finset A × Finset B => Cover E p.1 p.2)
    (fun p => p.1.card + p.2.card)
    ⟨(univ,∅), mem_filter.mpr ⟨mem_univ _,fun a _ _ => Or.inl (mem_univ a)⟩⟩
  have c : Cover E L R := (mem_filter.mp hc).2
  have minimal : ∀ X Y, Cover E X Y → L.card + R.card ≤ X.card + Y.card :=
    fun X Y h => hmin (X,Y) (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨f,fi,hf⟩ := side c minimal
  obtain ⟨g,gi,hg⟩ := side (E := fun b a => E a b) (L := R) (R := L)
    (fun b a e => (c a b e).symm) (fun X Y h => by
      simpa [add_comm] using minimal Y X (fun a b e => (h b a e).symm))
  let U := L.attach.image fun a => (a.val, f a)
  let V := R.attach.image fun b => (g b, b.val)
  have hu : ∀ p ∈ U, E p.1 p.2 ∧ p.1 ∈ L ∧ p.2 ∉ R := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact ⟨(hf a).1,a.property,(hf a).2⟩
  have hv : ∀ p ∈ V, E p.1 p.2 ∧ p.1 ∉ L ∧ p.2 ∈ R := by
    intro p hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact ⟨(hg b).1,(hg b).2,b.property⟩
  refine ⟨U ∪ V,L,R,⟨?_,?_,?_⟩,c,?_⟩
  · intro p h
    exact (mem_union.mp h).elim (fun i => (hu p i).1) (fun i => (hv p i).1)
  · intro p hp q hq e
    rcases mem_union.mp hp with i|i <;> rcases mem_union.mp hq with j|j
    · obtain ⟨a,_,rfl⟩ := mem_image.mp i
      obtain ⟨b,_,rfl⟩ := mem_image.mp j
      rw [show a = b from Subtype.ext e]
    · exact ((hv q j).2.1 (e ▸ (hu p i).2.1)).elim
    · exact ((hv p i).2.1 (e.symm ▸ (hu q j).2.1)).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp i
      obtain ⟨b,_,rfl⟩ := mem_image.mp j
      rw [gi e]
  · intro p hp q hq e
    rcases mem_union.mp hp with i|i <;> rcases mem_union.mp hq with j|j
    · obtain ⟨a,_,rfl⟩ := mem_image.mp i
      obtain ⟨b,_,rfl⟩ := mem_image.mp j
      rw [fi e]
    · exact ((hu p i).2.2 (e.symm ▸ (hv q j).2.2)).elim
    · exact ((hu q j).2.2 (e ▸ (hv p i).2.2)).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp i
      obtain ⟨b,_,rfl⟩ := mem_image.mp j
      rw [show a = b from Subtype.ext e]
  · rw [card_union_of_disjoint (disjoint_left.mpr fun p i j => (hv p j).2.1 (hu p i).2.1)]
    unfold U V
    rw [card_image_of_injective _ (fun a b e => Subtype.ext (congrArg Prod.fst e)),
      card_image_of_injective _ (fun a b e => Subtype.ext (congrArg Prod.snd e)),
      card_attach, card_attach]

def Free (N : Edges A B) (a : A) := ∀ p ∈ N, p.1 ≠ a

-- A path carries its flipped matching. Only edges still present can be removed.
inductive Path (E : A → B → Prop) (M : Edges A B) : A → Edges A B → Prop
| start {a} : Free M a → Path E M a M
| step {a N b x} : Path E M a N → E a b → (x,b) ∈ M → (x,b) ∈ N →
    Path E M x (insert (a,b) (N.erase (x,b)))

omit [Fintype A] [Fintype B] in
lemma extend {N : Edges A B} {a : A} {b : B} (m : Match E N)
    (f : Free N a) (g : ∀ p ∈ N, p.2 ≠ b) (e : E a b) :
    Match E (insert (a,b) N) := by
  refine ⟨?_,?_,?_⟩
  · intro p h
    rcases mem_insert.mp h with rfl|i
    · exact e
    exact m.1 _ i
  · intro p hp q hq h
    rcases mem_insert.mp hp with rfl|i <;> rcases mem_insert.mp hq with rfl|j
    · rfl
    · exact (f _ j h.symm).elim
    · exact (f _ i h).elim
    exact m.2.1 i j h
  · intro p hp q hq h
    rcases mem_insert.mp hp with rfl|i <;> rcases mem_insert.mp hq with rfl|j
    · rfl
    · exact (g _ j h.symm).elim
    · exact (g _ i h).elim
    exact m.2.2 i j h

def Z (E : A → B → Prop) (M : Edges A B) (a : A) := ∃ N, Path E M a N

omit [Fintype A] [Fintype B] in
lemma flip {a : A} {N : Edges A B} (m : Match E M) (h : Path E M a N) :
    Match E N ∧ Free N a ∧ N.card = M.card ∧
    (∀ p ∈ N, ∃ q ∈ M, q.2 = p.2) ∧ (∀ p ∈ M, p ∉ N → Z E M p.1) := by
  induction h with
  | start f => exact ⟨m,f,rfl,fun p i => ⟨p,i,rfl⟩,fun p i j => (j i).elim⟩
  | @step a N b x path e i j ih =>
    obtain ⟨n,f,num,right,left⟩ := ih
    have sub := erase_subset (x,b) N
    have ne : x ≠ a := f _ j
    have fresh : (a,b) ∉ N.erase (x,b) := fun h => f _ (sub h) rfl
    refine ⟨extend ⟨fun p hp => n.1 p (sub hp),n.2.1.mono sub,n.2.2.mono sub⟩
      (fun p hp => f p (sub hp)) (fun p hp eq =>
        (mem_erase.mp hp).1 (n.2.2 (sub hp) j eq)) e,?_,?_,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|u
      · exact ne.symm
      exact fun eq => (mem_erase.mp u).1 (n.2.1 (sub u) j eq)
    · rw [card_insert_of_notMem fresh,card_erase_add_one j,num]
    · intro p hp
      rcases mem_insert.mp hp with rfl|u
      · exact ⟨_,i,rfl⟩
      exact right _ (sub u)
    · intro p hp hn
      by_cases eq : p = (x,b)
      · subst p
        exact ⟨_,Path.step path e i j⟩
      exact left p hp (fun u => hn (mem_insert_of_mem (mem_erase.mpr ⟨eq,u⟩)))


/-- comb.order.konig.proof-by-alternating-paths -/
lemma pathWitness (E : A → B → Prop) : Tight E := by
  obtain ⟨M,hm,hmax⟩ := exists_max_image (univ.filter (Match E)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Match,Set.InjOn]⟩⟩
  have m := (mem_filter.mp hm).2
  let L := univ.filter fun a => ¬ Z E M a
  let R := univ.filter fun b => ∃ a, Z E M a ∧ E a b
  have hit : ∀ b ∈ R, ∃ x, (x,b) ∈ M ∧ Z E M x := by
    intro b hb
    obtain ⟨a,⟨N,path⟩,e⟩ := (mem_filter.mp hb).2
    obtain ⟨n,f,num,right,left⟩ := flip m path
    by_cases h : ∃ x, (x,b) ∈ M
    · obtain ⟨x,i⟩ := h
      by_cases j : (x,b) ∈ N
      · exact ⟨x,i,_,Path.step path e i j⟩
      exact ⟨x,i,left _ i j⟩
    have g : ∀ p ∈ N, p.2 ≠ b := by
      intro p hp eq
      obtain ⟨⟨x,y⟩,i,r⟩ := right p hp
      have : y = b := r.trans eq
      subst y
      exact h ⟨x,i⟩
    have bound := hmax _ (mem_filter.mpr ⟨mem_univ _,extend n f g e⟩)
    rw [card_insert_of_notMem (fun i => f _ i rfl),num] at bound
    omega
  have c : Cover E L R := by
    intro a b e
    by_cases h : Z E M a
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,a,h,e⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨M,L,R,m,c,le_antisymm (weak m c) ?_⟩
  rw [← card_filter_add_card_filter_not (s := M) (fun p => ¬ Z E M p.1)]
  apply Nat.add_le_add
  · apply card_le_card_of_surjOn Prod.fst
    intro a ha
    have h := (mem_filter.mp ha).2
    have nf : ¬ Free M a := fun f => h ⟨_,Path.start f⟩
    unfold Free at nf
    push Not at nf
    obtain ⟨p,hp,eq⟩ := nf
    subst a
    exact ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩
  · apply card_le_card_of_surjOn Prod.snd
    intro b hb
    obtain ⟨x,i,z⟩ := hit b hb
    exact ⟨(x,b),mem_filter.mpr ⟨i,not_not.mpr z⟩,rfl⟩


def Extrema (E : A → B → Prop) := ∃ M L R, Match E M ∧ Cover E L R ∧
  M.card = L.card + R.card ∧ (∀ N, Match E N → N.card ≤ M.card) ∧
  ∀ X Y, Cover E X Y → L.card + R.card ≤ X.card + Y.card

omit [Fintype A] [Fintype B] in
lemma optimal (h : Tight E) : Extrema E := by
  obtain ⟨M,L,R,m,c,eq⟩ := h
  exact ⟨M,L,R,m,c,eq,fun _ n => (weak n c).trans_eq eq.symm,
    fun _ _ d => eq.ge.trans (weak m d)⟩

/-- comb.order.konig.proof-by-halls-theorem -/
theorem byHall (E : A → B → Prop) : Extrema E := optimal (hallWitness E)

/-- comb.order.konig.proof-by-alternating-paths -/
theorem byPaths (E : A → B → Prop) : Extrema E := optimal (pathWitness E)

end Arche.Lessons.Matchings.Konig
