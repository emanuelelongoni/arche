import Mathlib

namespace Arche.Lessons.InfiniteSets.Square

open Set Function
open scoped Classical
variable {X Y : Type*}

private abbrev Graph (X : Type*) := Set (X × X × X)
private def dom (G : Graph X) := Prod.fst '' G
private def good (G : Graph X) :=
  (dom G).Infinite ∧ InjOn Prod.fst G ∧ InjOn Prod.snd G ∧
  Prod.snd '' G = dom G ×ˢ dom G

private def graph {s : Set X} (e : s ≃ s × s) : Graph X :=
  range fun a => (a.val,(e a).1.val,(e a).2.val)

private lemma domain {s : Set X} (e : s ≃ s × s) : dom (graph e) = s := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩; exact a.property
  · intro h; exact ⟨_,⟨⟨x,h⟩,rfl⟩,rfl⟩

private lemma valid {s : Set X} (hs : s.Infinite) (e : s ≃ s × s) : good (graph e) := by
  unfold good
  rw [domain]
  refine ⟨hs,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    cases (show a = b from Subtype.ext h); rfl
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    have eq : e a = e b := Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))
    cases e.injective eq; rfl
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨_,⟨a,rfl⟩,h⟩
      cases h; exact ⟨(e a).1.property,(e a).2.property⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨a,ha⟩ := e.surjective (⟨x,hx⟩,⟨y,hy⟩)
      exact ⟨_,⟨a,rfl⟩,by simp [ha]⟩

private lemma chains (C : Set (Graph X)) (sub : C ⊆ {G | good G})
    (lin : IsChain (· ⊆ ·) C) (ne : C.Nonempty) : good (⋃₀ C) := by
  have two {a b} (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : ∃ G ∈ C, a ∈ G ∧ b ∈ G := by
    obtain ⟨G,hG,u⟩ := mem_sUnion.mp ha
    obtain ⟨H,hH,v⟩ := mem_sUnion.mp hb
    rcases lin.total hG hH with l|l
    · exact ⟨H,hH,l u,v⟩
    · exact ⟨G,hG,u,l v⟩
  obtain ⟨D,hD⟩ := ne
  have ok : ∀ G ∈ C, good G := fun _ h => sub h
  refine ⟨(ok D hD).1.mono (image_mono (subset_sUnion_of_mem hD)),?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨G,hG,u,v⟩ := two ha hb
    exact (ok G hG).2.1 u v
  · intro a ha b hb
    obtain ⟨G,hG,u,v⟩ := two ha hb
    exact (ok G hG).2.2.1 u v
  · apply Subset.antisymm
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨G,hG,u⟩ := mem_sUnion.mp ha
      have m : a.2 ∈ dom G ×ˢ dom G := (ok G hG).2.2.2 ▸ mem_image_of_mem Prod.snd u
      have l : dom G ⊆ dom (⋃₀ C) := image_mono (subset_sUnion_of_mem hG)
      exact ⟨l m.1,l m.2⟩
    · rintro ⟨x,y⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
      obtain ⟨G,hG,u,v⟩ := two ha hb
      apply image_mono (f := Prod.snd) (subset_sUnion_of_mem hG)
      rw [(ok G hG).2.2.2]
      exact ⟨⟨_,u,rfl⟩,⟨_,v,rfl⟩⟩

private lemma maximal [Infinite X] : ∃ G : Graph X, Maximal good G := by
  let i := Infinite.natEmbedding X
  have hr := infinite_range_of_injective i.injective
  have := infinite_coe_iff.mpr hr
  have : Countable (range i) := (countable_range i).to_subtype
  obtain ⟨e⟩ : Nonempty (range i ≃ range i × range i) := nonempty_equiv_of_countable
  obtain ⟨G,_,h⟩ := zorn_subset_nonempty {H : Graph X | good H}
    (fun C s l n => ⟨_,chains C s l n,fun _ h => subset_sUnion_of_mem h⟩) _ (valid hr e)
  exact ⟨G,h⟩

private lemma twice [Infinite X] (e : X ≃ X × X) : Nonempty (X ⊕ X ≃ X) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne X
  let j : X ⊕ X → X × X := Sum.elim (fun x => (x,a)) (fun x => (x,b))
  have ij : Injective j := by
    rintro (x|x) (y|y) t <;> simp [j,h,Ne.symm h] at t ⊢ <;> assumption
  exact Embedding.antisymm (Embedding.trans ⟨j,ij⟩ e.symm.toEmbedding) Embedding.inl

private lemma extend [Infinite X] (e : X ≃ X × X) (k : X ≃ Y) :
    ∃ E : X ⊕ Y ≃ (X ⊕ Y) × (X ⊕ Y), ∀ x,
      E (.inl x) = (.inl (e x).1,.inl (e x).2) := by
  obtain ⟨d⟩ := twice e
  let triple := (Equiv.sumCongr (Equiv.refl X) d).trans d
  let yz := e.trans (Equiv.prodCongr (Equiv.refl X) k)
  let zy := e.trans (Equiv.prodCongr k (Equiv.refl X))
  let zz := e.trans (Equiv.prodCongr k k)
  let rest := (k.symm.trans triple.symm).trans (Equiv.sumCongr yz (Equiv.sumCongr zy zz))
  let split := (Equiv.sumProdDistrib X Y (X ⊕ Y)).trans
    ((Equiv.sumCongr (Equiv.prodSumDistrib X X Y) (Equiv.prodSumDistrib Y X Y)).trans
      (Equiv.sumAssoc _ _ _))
  exact ⟨(Equiv.sumCongr e rest).trans split.symm,fun _ => rfl⟩

private lemma full [Infinite X] : Nonempty (X ≃ X × X) := by
  obtain ⟨G,hG⟩ := maximal (X := X)
  obtain ⟨inf,one,two,onto⟩ := hG.1
  let s := dom G
  have : Infinite s := infinite_coe_iff.mpr inf
  let a : G ≃ s := one.bijOn_image.equiv _
  have snd : BijOn Prod.snd G (s ×ˢ s) := onto ▸ two.bijOn_image
  let b := snd.equiv _
  let e := (a.symm.trans b).trans (Equiv.Set.prod s s)
  have size : Nonempty (s ≃ X) := by
    rcases Embedding.total (↥(sᶜ : Set X)) s with ⟨⟨j⟩⟩|⟨⟨j⟩⟩
    · obtain ⟨d⟩ := twice e
      exact Embedding.antisymm (Embedding.subtype _)
        (((Equiv.Set.sumCompl s).symm.toEmbedding.trans
          ((Embedding.refl _).sumMap j)).trans d.toEmbedding)
    · let i : s ↪ X := j.trans (Embedding.subtype _)
      let t := range i
      have dis : Disjoint s t := by
        apply Set.disjoint_left.mpr
        rintro _ hx ⟨x,rfl⟩
        exact (j x).property hx
      obtain ⟨E,hE⟩ := extend e (Equiv.ofInjective i i.injective)
      let u := (Equiv.Set.union dis).symm
      let F := (u.symm.trans E).trans (Equiv.prodCongr u u)
      have old : G ⊆ graph F := by
        intro p hp
        let z : G := ⟨p,hp⟩
        refine ⟨u (.inl (a z)),?_⟩
        have eq : F (u (.inl (a z))) = (u (.inl (e (a z)).1),u (.inl (e (a z)).2)) := by
          simp [F,hE]
        dsimp only
        rw [eq]
        simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,u,Equiv.Set.union_symm_apply_left]
        rfl
      have back := hG.2 (valid (inf.mono (subset_union_left (t := t))) F) old
      have l : s ∪ t ⊆ s := by rw [← domain F]; exact image_mono back
      obtain ⟨x,hx⟩ := inf.nonempty
      let y : s := ⟨x,hx⟩
      exact ((j y).property (l (Or.inr (mem_range_self y)))).elim
  obtain ⟨k⟩ := size
  exact ⟨(k.symm.trans e).trans (Equiv.prodCongr k k)⟩

private lemma finiteSets [Infinite X] (e : X ≃ X × X) : Nonempty (Finset X ≃ X) := by
  have powers (n : ℕ) : Nonempty ((Fin (n+1) → X) ≃ X) := by
    induction n with
    | zero => exact ⟨Equiv.funUnique (Fin 1) X⟩
    | succ n ih =>
      obtain ⟨d⟩ := ih
      exact ⟨((Fin.consEquiv (fun _ : Fin (n+2) => X)).symm.trans
        (Equiv.prodCongr (Equiv.refl _) d)).trans e.symm⟩
  let p (n) := (powers n).some
  let W := Σ n : ℕ, Fin (n+1) → X
  let j : W ↪ X := ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaEquivProd ℕ X)).toEmbedding.trans
    (((Infinite.natEmbedding X).prodMap (Embedding.refl X)).trans e.symm.toEmbedding)
  let terms : W ⊕ Unit → Finset X := Sum.elim (fun w => (List.ofFn w.2).toFinset) (fun _ => ∅)
  have onto : Surjective terms := by
    intro s
    suffices ∀ l : List X, ∃ w, terms w = l.toFinset by simpa using this s.toList
    intro l
    cases l with
    | nil => exact ⟨.inr (),rfl⟩
    | cons x l => exact ⟨.inl ⟨l.length,(x::l).get⟩,by simp [terms]⟩
  obtain ⟨d⟩ := twice e
  let u : Unit ↪ X := ⟨fun _ => Classical.arbitrary X,fun _ _ _ => Subsingleton.elim _ _⟩
  exact Embedding.antisymm (((Embedding.ofSurjective terms onto).trans
    (j.sumMap u)).trans d.toEmbedding) ⟨fun x => {x},by intro x y h; simpa using h⟩

/-- set.size.square.proof — maximal graphs, three new rectangles and the finite powers. -/
theorem square [Infinite X] :
    Nonempty (X × X ≃ X) ∧ ((Y ↪ X) → Nonempty (X ⊕ Y ≃ X) ∧
    (Nonempty Y → Nonempty (X × Y ≃ X))) ∧ Nonempty (Finset X ≃ X) := by
  obtain ⟨e⟩ := full (X := X)
  obtain ⟨d⟩ := twice e
  have sum (i : Y ↪ X) := Embedding.antisymm (((Embedding.refl X).sumMap i).trans d.toEmbedding) Embedding.inl
  have prod (i : Y ↪ X) (h : Nonempty Y) : Nonempty (X × Y ≃ X) :=
    Embedding.antisymm (((Embedding.refl X).prodMap i).trans e.symm.toEmbedding)
      ⟨fun x => (x,h.some),fun _ _ t => congrArg Prod.fst t⟩
  exact ⟨⟨e.symm⟩,fun i => ⟨sum i,prod i⟩,finiteSets e⟩

end Arche.Lessons.InfiniteSets.Square
