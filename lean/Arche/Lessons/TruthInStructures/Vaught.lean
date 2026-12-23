import Mathlib

namespace Arche.Lessons.TruthInStructures.Vaught
open FirstOrder FirstOrder.Language Cardinal
universe u v w

/-- logic.models.vaught.proof, step 1. Transport the two countermodels separately. -/
theorem test {L : FirstOrder.Language.{u,v}} {T : L.Theory} (κ : Cardinal.{w})
    (large : ℵ₀ ≤ κ) (size : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (sat : T.IsSatisfiable) (inf : ∀ M : Theory.ModelType.{u,v,max u v} T, Infinite M)
    (cat : κ.Categorical T) : T.IsComplete := by
  refine ⟨sat, fun φ => ?_⟩
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  by_contra! ⟨⟨A, ha⟩, B, hb⟩
  rw [Sentence.realize_not, Classical.not_not] at hb
  have := inf A
  have := inf B
  obtain ⟨C, ac, hc⟩ := exists_elementarilyEquivalent_card_eq L A κ large size
  obtain ⟨D, bd, hd⟩ := exists_elementarilyEquivalent_card_eq L B κ large size
  obtain ⟨e⟩ := cat (ac.toModel T) (bd.toModel T) hc hd
  have truth := (bd.realize_sentence φ).mp hb
  exact ha ((ac.realize_sentence φ).mpr ((StrongHomClass.realize_sentence e φ).mpr truth))

set_option backward.isDefEq.respectTransparency false in
/-- logic.models.vaught.proof, dense orders. -/
theorem dense : Language.order.dlo.IsComplete := by
  refine test.{0,0,0} ℵ₀ le_rfl (by simp [one_le_aleph0]) ?_ ?_ aleph0_categorical_dlo
  · let : Language.order.Structure ℚ := orderStructure ℚ
    exact ⟨Theory.ModelType.of _ ℚ⟩
  · intro M
    infer_instance

open scoped Classical
noncomputable section
variable {k l : ℕ}
abbrev Sent := Language.graph.Sentence
abbrev Vars (l : ℕ) := Empty ⊕ Fin l
def distinct (l : ℕ) : Language.graph.Formula (Vars l) :=
  Formula.iInf fun i : Fin l => Formula.iInf fun j : Fin l =>
    if i = j then ⊤ else
      (Term.equal (.var (Sum.inr i)) (.var (Sum.inr j))).not

def wanted (b : Fin l → Bool) (i : Fin l) :
    Language.graph.Formula (Vars l ⊕ Unit) :=
  let x : Language.graph.Term (Vars l ⊕ Unit) := .var (Sum.inr ())
  let y : Language.graph.Term (Vars l ⊕ Unit) := .var (Sum.inl (Sum.inr i))
  let edge := adj.formula₂ x y
  (x.equal y).not ⊓ (if b i then edge else edge.not)

def request (b : Fin l → Bool) : Sent :=
  Formula.iAlls (Fin l) ((distinct l).imp (Formula.iExs Unit (Formula.iInf (wanted b))))

def TrueIn {V : Type} (G : SimpleGraph V) (φ : Sent) : Prop :=
  let _ := G.structure
  V ⊨ φ

lemma meaning {V : Type} (G : SimpleGraph V) (b : Fin l → Bool) :
    TrueIn G (request b) ↔ ∀ a : Fin l ↪ V,
      ∃ x : V, ∀ i, x ≠ a i ∧ (G.Adj x (a i) ↔ b i = true) := by
  let _ := G.structure
  have inj (v : Vars l → V) : (distinct l).Realize v ↔ Function.Injective (v ∘ Sum.inr) := by
    simp only [distinct, Formula.realize_iInf]
    constructor
    · intro h i j eq
      by_contra ne
      have hh := h i j
      simp [ne, Formula.Realize] at hh
      exact hh eq
    · intro h i j
      split
      · simp [Formula.Realize]
      · rename_i ne
        exact fun e => ne (h e)
  have single (v : Vars l ⊕ Unit → V) (i : Fin l) :
      (wanted b i).Realize v ↔ v (.inr ()) ≠ v (.inl (.inr i)) ∧
        (G.Adj (v (.inr ())) (v (.inl (.inr i))) ↔ b i = true) := by
    cases hb : b i <;> simp [wanted, hb, Formula.Realize] <;> rfl
  change (request b).Realize V ↔ _
  unfold request
  change Formula.Realize _ (default : Empty → V) ↔ _
  simp only [Formula.realize_iAlls, Formula.realize_imp, inj, Formula.realize_iExs,
    Formula.realize_iInf, single]
  constructor
  · intro h a
    obtain ⟨x,hx⟩ := h a a.injective
    exact ⟨x (),hx⟩
  · intro h v hv
    obtain ⟨x,hx⟩ := h ⟨v,hv⟩
    exact ⟨fun _ => x,hx⟩
def eps (k : ℕ) : Sent :=
  BoundedFormula.iInf fun j : Fin (k+1) =>
    BoundedFormula.iInf fun b : Fin j.val → Bool => request b

lemma eps_iff {V : Type} (G : SimpleGraph V) :
    TrueIn G (eps k) ↔ ∀ l ≤ k, ∀ b : Fin l → Bool, TrueIn G (request b) := by
  let _ := G.structure
  simp only [TrueIn, eps, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iInf]
  exact ⟨fun h l hl => h ⟨l,by omega⟩, fun h j => h j.val (by omega)⟩

def T : Language.graph.Theory := Theory.simpleGraph ∪ Set.range eps

-- The extension property in the equivalent form of a prescribed neighbourhood on s.
def Extend {A : Type} (G : SimpleGraph A) :=
  ∀ s : Finset A, ∀ b : A → Prop, ∃ x ∉ s, ∀ y ∈ s, G.Adj x y ↔ b y

lemma model {A : Type} (G : SimpleGraph A) :
    (let _ := G.structure; A ⊨ T) ↔ Extend G := by
  let _ := G.structure
  rw [show T = Theory.simpleGraph ∪ Set.range eps from rfl, Theory.model_union_iff]
  constructor
  · intro h s b
    let e := (Fintype.equivFin ↥s).symm
    let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
    let l := Fintype.card ↥s
    have h2 := h.2
    have hh := Theory.realize_sentence_of_mem (Set.range eps) (M := A) (Set.mem_range_self l)
    obtain ⟨x,hx⟩ := (meaning G _).mp ((eps_iff G).mp hh l le_rfl
      (fun i => decide (b (a i)))) a
    refine ⟨x, fun m => ?_, fun y m => ?_⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨x,m⟩
      exact (hx i).1 (congrArg Subtype.val hi).symm
    · obtain ⟨i,hi⟩ := e.surjective ⟨y,m⟩
      have eq : a i = y := congrArg Subtype.val hi
      simpa [eq] using (hx i).2
  · intro h
    refine ⟨inferInstance, ⟨?_⟩⟩
    rintro _ ⟨k,rfl⟩
    apply (eps_iff G).mpr
    intro l _ b
    apply (meaning G _).mpr
    intro a
    obtain ⟨x,fresh,hx⟩ := h (Finset.univ.image a) (fun y => ∃ i, a i = y ∧ b i = true)
    refine ⟨x, fun i => ?_⟩
    have m := Finset.mem_image_of_mem a (Finset.mem_univ i)
    exact ⟨fun eq => fresh (eq.symm ▸ m), (hx _ m).trans
      ⟨fun ⟨j,hj,hb⟩ => a.injective hj ▸ hb, fun hb => ⟨i,rfl,hb⟩⟩⟩

open Order
variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
abbrev Part (G : SimpleGraph A) (H : SimpleGraph B) :=
  {s : Finset (A × B) // ∀ p ∈ s, ∀ q ∈ s,
    (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)}

def forth (h : Extend H) (a : A) : Order.Cofinal (Part G H) where
  carrier := {s | ∃ b, (a,b) ∈ s.val}
  isCofinal s := by
    by_cases m : ∃ b, (a,b) ∈ s.val
    · exact ⟨s,m,le_rfl⟩
    obtain ⟨b,hb,adjacent⟩ := h (s.val.image Prod.snd)
      (fun y => ∃ p ∈ s.val, p.2 = y ∧ G.Adj a p.1)
    have step (p : A × B) (hp : p ∈ s.val) :
        (a = p.1 ↔ b = p.2) ∧ (G.Adj a p.1 ↔ H.Adj b p.2) := by
      have u := Finset.mem_image_of_mem Prod.snd hp
      refine ⟨iff_of_false (fun e => m ⟨p.2, e.symm ▸ hp⟩)
        (fun e => hb (e.symm ▸ u)), ?_⟩
      rw [adjacent _ u]
      exact ⟨fun z => ⟨p,hp,rfl,z⟩,fun ⟨q,hq,e,z⟩ => (s.property q hq p hp).1.mpr e ▸ z⟩
    refine ⟨⟨insert (a,b) s.val, ?_⟩, ⟨b,Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩
    intro p hp q hq
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · simp
    · exact step q hq
    · simpa only [eq_comm, SimpleGraph.adj_comm] using step p hp
    · exact s.property p hp q hq

def rev (s : Part G H) : Part H G := by
  refine ⟨s.val.image Prod.swap, ?_⟩
  intro p hp q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨(s.property _ hu _ hv).1.symm,(s.property _ hu _ hv).2.symm⟩

def back (g : Extend G) (b : B) : Order.Cofinal (Part G H) where
  carrier := {s | ∃ a, (a,b) ∈ s.val}
  isCofinal s := by
    obtain ⟨t,⟨a,ha⟩,le⟩ := (forth g b).isCofinal (rev s)
    refine ⟨rev t, ⟨a, Finset.mem_image.mpr ⟨(b,a),ha,rfl⟩⟩, ?_⟩
    intro p hp
    exact Finset.mem_image.mpr ⟨p.swap, le (Finset.mem_image_of_mem _ hp),rfl⟩

lemma uniqueGraph [Countable A] [Countable B] (g : Extend G) (h : Extend H) :
    ∃ e : A ≃ B, ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y) := by
  let D : A ⊕ B → Order.Cofinal (Part G H) := Sum.elim (forth h) (back g)
  let z : Part G H := ⟨∅,by simp⟩
  let _ := Encodable.ofCountable (A ⊕ B)
  let I := idealOfCofinals z D
  have total (x : A) : ∃ y, ∃ s ∈ I, (x,y) ∈ s.val := by
    obtain ⟨s,⟨y,m⟩,hs⟩ := cofinal_meets_idealOfCofinals z D (.inl x)
    exact ⟨y,s,hs,m⟩
  choose f witness using total
  have agree (x : A) (y : B) (t : Part G H) (ht : t ∈ I) (m : (x,y) ∈ t.val) :
      f x = y := by
    obtain ⟨s,hs,n⟩ := witness x
    obtain ⟨u,_,su,tu⟩ := I.directed _ hs _ ht
    exact (u.property _ (su n) _ (tu m)).1.mp rfl
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨s,⟨x,m⟩,hs⟩ := cofinal_meets_idealOfCofinals z D (.inr y)
    exact ⟨x,agree x y s hs m⟩
  have pair (x y : A) : (x = y ↔ f x = f y) ∧ (G.Adj x y ↔ H.Adj (f x) (f y)) := by
    obtain ⟨s,hs,n⟩ := witness x
    obtain ⟨t,ht,m⟩ := witness y
    obtain ⟨u,_,su,tu⟩ := I.directed _ hs _ ht
    exact u.property _ (su n) _ (tu m)
  exact ⟨_root_.Equiv.ofBijective f ⟨fun x y => (pair x y).1.mpr,onto⟩,fun x y => (pair x y).2⟩

lemma interpreted (M : T.ModelType.{0,0,0}) :
    let _ : M ⊨ Theory.simpleGraph := Theory.Model.mono M.is_model Set.subset_union_left
    Extend (simpleGraphOfStructure M) := by
  let _ : M ⊨ Theory.simpleGraph := Theory.Model.mono M.is_model Set.subset_union_left
  apply (model _).mp
  dsimp only
  rw [structure_simpleGraphOfStructure]
  exact M.is_model

lemma graphComplete (sat : T.IsSatisfiable) : T.IsComplete := by
  refine test.{0,0,0} ℵ₀ le_rfl ?_ sat ?_ ?_
  · have : Finite (Σ i, Language.graph.Relations i) := by
      exact Finite.of_surjective (fun _ : Unit => (⟨2, adj⟩ : Σ i, Language.graph.Relations i))
        (by rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩)
    have : IsEmpty (Σ i, Language.graph.Functions i) := ⟨fun x => nomatch x.2⟩
    simp [Language.card]
    rw [← Cardinal.mk_sigma]
    exact (lt_aleph0_of_finite _).le
  · intro M
    apply Infinite.of_not_fintype
    intro h
    obtain ⟨x,hx,_⟩ := interpreted M Finset.univ (fun _ => False)
    exact hx (Finset.mem_univ _)
  · intro M N hm hn
    obtain ⟨_⟩ := denumerable_iff.mpr hm
    obtain ⟨_⟩ := denumerable_iff.mpr hn
    obtain ⟨e,he⟩ := uniqueGraph (interpreted M) (interpreted N)
    refine ⟨⟨e,(fun f => nomatch f),?_⟩⟩
    rintro _ ⟨⟩ x
    have eq : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
    have eq' : ![e (x 0),e (x 1)] = e ∘ x := by ext i; fin_cases i <;> rfl
    have u := (he (x 0) (x 1)).symm
    simp only [simpleGraphOfStructure_adj, eq, eq'] at u
    exact u

def binary : SimpleGraph ℕ where
  Adj i j := (i < j ∧ i ∈ j.bitIndices) ∨ (j < i ∧ j ∈ i.bitIndices)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

lemma binaryExtend : Extend binary := by
  intro s b
  let m := s.sup id + 1
  let L := (insert m (s.filter b)).sort (· ≤ ·)
  let x := (L.map (fun i => 2 ^ i)).sum
  have bits : x.bitIndices = L := Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort _)
  have mx : m ≤ x := (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.two_pow_le_of_mem_bitIndices (by rw [bits]; simp [L]))
  have lt (i) (hi : i ∈ s) : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine ⟨x, fun hx => (lt x hx).not_ge mx, fun i hi => ?_⟩
  have ix := (lt i hi).trans_le mx
  change (x < i ∧ x ∈ i.bitIndices ∨ i < x ∧ i ∈ x.bitIndices) ↔ _
  rw [bits]
  simp [ix,ix.not_gt,L,(lt i hi).ne,hi]

/-- logic.models.vaught.proof, the graph extension theory is complete. -/
theorem graphs : T.IsComplete := by
  apply graphComplete
  let _ := binary.structure
  have : ℕ ⊨ T := (model binary).mpr binaryExtend
  exact Theory.Model.isSatisfiable ℕ

end
/-- logic.models.vaught.proof, the criterion and both applications. -/
theorem certificate :
    (∀ {L : FirstOrder.Language.{u,v}} {S : L.Theory} (κ : Cardinal.{w}),
      ℵ₀ ≤ κ → Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ →
      S.IsSatisfiable → (∀ M : Theory.ModelType.{u,v,max u v} S, Infinite M) →
      κ.Categorical S → S.IsComplete) ∧ Language.order.dlo.IsComplete ∧ T.IsComplete :=
  ⟨@test, dense, graphs⟩

end Arche.Lessons.TruthInStructures.Vaught
