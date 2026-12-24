import Mathlib

namespace Arche.Lessons.TruthInStructures.Colouring

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
universe u

private theorem assemble {L : FirstOrder.Language.{u,0}} {I : Type u}
    (p : I → L.Sentence)
    (h : ∀ s : Finset I, IsSatisfiable (p '' (s : Set I) : L.Theory)) :
    IsSatisfiable (Set.range p : L.Theory) := by
  classical
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro t ht
  choose f hf using fun a : t => (show ∃ i, p i = a.val from ht a.property)
  apply (h (t.attach.image f)).mono
  intro a ha
  exact ⟨f ⟨a,ha⟩, Finset.mem_image.mpr ⟨⟨a,ha⟩, Finset.mem_attach _ _,rfl⟩, hf ⟨a,ha⟩⟩

variable {V : Type u} {k : ℕ} (E : V → V → Prop)
abbrev Edge := {x : V × V // E x.1 x.2}
def Local (k : ℕ) := ∀ s : Finset V, ∃ f : s → Fin k,
  ∀ x y : s, E x y → f x ≠ f y

private theorem finiteEdges (hk : 1 ≤ k) (h : Local E k) (s : Finset (Edge E)) :
    ∃ f : V → Fin k, ∀ e ∈ s, f e.val.1 ≠ f e.val.2 := by
  classical
  let t := s.image (fun e => e.val.1) ∪ s.image (fun e => e.val.2)
  obtain ⟨g,hg⟩ := h t
  refine ⟨fun v => if hv : v ∈ t then g ⟨v,hv⟩ else ⟨0,hk⟩, ?_⟩
  intro e he
  have a : e.val.1 ∈ t := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have b : e.val.2 ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  simp only [a,b, dite_true]
  exact hg _ _ e.property

/-- logic.models.colouring.proof-by-tychonoff -/
theorem product (hk : 1 ≤ k) (h : Local E k) :
    ∃ f : V → Fin k, ∀ x y, E x y → f x ≠ f y := by
  let X := fun e : Edge E => {f : V → Fin k | f e.val.1 ≠ f e.val.2}
  have closed : ∀ e, IsClosed (X e) := fun e =>
    IsClosed.preimage (f := fun f : V → Fin k => (f e.val.1, f e.val.2))
      (t := {p : Fin k × Fin k | p.1 ≠ p.2}) (by fun_prop) (isClosed_discrete _)
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty closed (by
    intro s
    obtain ⟨f,hf⟩ := finiteEdges E hk h s
    exact ⟨f, Set.mem_iInter₂.mpr hf⟩)
  exact ⟨f,fun x y he => Set.mem_iInter.mp hf ⟨(x,y),he⟩⟩

def lang (V : Type u) (k : ℕ) : FirstOrder.Language.{u,0} :=
  ⟨fun _ => V, fun _ => Fin k⟩

def lit (v : V) (j : Fin k) : (lang V k).Sentence :=
  .rel (l := 1) j (fun _ => .func (l := 0) v Fin.elim0)

abbrev Clause (k : ℕ) := V ⊕ Edge E × Fin k

noncomputable def sentence : Clause E k → (lang V k).Sentence
  | .inl v => Formula.iSup fun j : Fin k =>
      Formula.iInf fun i : Fin k => if i = j then lit v i else (lit v i).not
  | .inr (e,j) => (lit e.val.1 j ⊓ lit e.val.2 j).not

private theorem one (M : Type*) [(lang V k).Structure M] (v : V) :
    M ⊨ sentence E (k := k) (.inl v) ↔
      ∃ j : Fin k, ∀ i : Fin k, M ⊨ lit v i ↔ i = j := by
  unfold Sentence.Realize
  simp only [sentence, Formula.realize_iSup, Formula.realize_iInf]
  apply exists_congr
  intro j
  apply forall_congr'
  intro i
  split <;> simp_all [Formula.realize_not]

/-- logic.models.colouring.proof-by-compactness -/
theorem logical (hk : 1 ≤ k) (h : Local E k) :
    ∃ f : V → Fin k, ∀ x y, E x y → f x ≠ f y := by
  classical
  have sat := assemble (sentence E (k := k)) (by
    intro s
    let edges := s.biUnion fun c => Sum.elim (fun _ => ∅) (fun p => {p.1}) c
    obtain ⟨f,hf⟩ := finiteEdges E hk h edges
    let : NeZero k := ⟨by omega⟩
    let : (lang V k).Structure (Fin k) :=
      { funMap := fun v _ => f v
        RelMap := fun {n} i x => if hn : 0 < n then i = x ⟨0,hn⟩ else False }
    have litVal (v : V) (i : Fin k) : Fin k ⊨ lit v i ↔ i = f v := Iff.rfl
    have modl : Fin k ⊨ (sentence E '' (s : Set (Clause E k)) : (lang V k).Theory) := by
      constructor
      rintro _ ⟨v | ⟨e,j⟩, hc,rfl⟩
      · exact (one E _ v).mpr ⟨f v,litVal v⟩
      · rw [sentence, Sentence.realize_not, Sentence.realize_inf,litVal,litVal]
        exact fun hj => hf e (Finset.mem_biUnion.mpr ⟨_,hc,Finset.mem_singleton_self _⟩)
          (hj.1.symm.trans hj.2)
    exact Model.isSatisfiable (Fin k))
  let M := sat.some
  have holds (c : Clause E k) : M ⊨ sentence E c :=
    realize_sentence_of_mem (Set.range (sentence E)) ⟨c,rfl⟩
  choose f hf using fun v => (one E M v).mp (holds (.inl v))
  refine ⟨f, fun x y he eq => ?_⟩
  have edge := holds (.inr (⟨(x,y),he⟩,f x))
  rw [sentence, Sentence.realize_not, Sentence.realize_inf] at edge
  exact edge ⟨(hf x _).mpr rfl,(hf y _).mpr eq⟩

end Arche.Lessons.TruthInStructures.Colouring
