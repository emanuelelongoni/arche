import Arche.Lessons.TypesOfModels.Shared

/-! Parts (a) and (c) of `logic.types.type.proof`: compactness realises types. -/

namespace Arche.Lessons.TypesOfModels.Realising
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared
universe u v w w'
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory}

/-- logic.types.type.proof, step 1: constants for the variables, then compactness. -/
theorem compact {β : Type w} {K : Type*} (g : K → L.Formula β)
    (h : ∀ t : Finset K, ∃ (M : Type w') (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (a : β → M), ∀ k ∈ t, (g k).Realize a) :
    ∃ (M : Theory.ModelType.{u,v,max u v w} T) (a : β → M), ∀ k, (g k).Realize a := by
  classical
  have sat : ((L.lhomWithConstants β).onTheory T ∪
      Set.range fun k => Formula.equivSentence (g k)).IsSatisfiable := by
    rw [isSatisfiable_iff_isFinitelySatisfiable]
    intro s hs
    obtain ⟨t,ht⟩ : ∃ t : Finset K, ∀ σ ∈ s, σ ∉ (L.lhomWithConstants β).onTheory T →
        ∃ k ∈ t, Formula.equivSentence (g k) = σ := by
      have pick (σ : s) : ∃ t : Finset K, σ.val ∉ (L.lhomWithConstants β).onTheory T →
          ∃ k ∈ t, Formula.equivSentence (g k) = σ := by
        rcases hs σ.property with m|⟨k,hk⟩
        · exact ⟨∅,fun n => (n m).elim⟩
        · exact ⟨{k},fun _ => ⟨k,by simp,hk⟩⟩
      choose c hc using pick
      refine ⟨Finset.univ.biUnion c, fun σ m n => ?_⟩
      obtain ⟨k,hk,e⟩ := hc ⟨σ,m⟩ n
      exact ⟨k,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hk⟩,e⟩
    obtain ⟨M,_,_,_,a,ha⟩ := h t
    let := constantsOn.structure a
    have all : M ⊨ (L.lhomWithConstants β).onTheory T :=
      (LHom.onTheory_model _ _).2 inferInstance
    have : M ⊨ (s : L[[β]].Theory) := ⟨fun σ m => by
      by_cases n : σ ∈ (L.lhomWithConstants β).onTheory T
      · exact all.realize_of_mem _ n
      · obtain ⟨k,hk,rfl⟩ := ht σ m n
        exact (Formula.realize_equivSentence M _).mpr (ha k hk)⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := sat
  refine ⟨(N.subtheoryModel Set.subset_union_left).reduct (L.lhomWithConstants β),
    fun i => (show N from (L.con i : N)), fun k => ?_⟩
  let := (L.lhomWithConstants β).reduct N
  exact (Formula.realize_equivSentence N (g k)).mp (N.is_model.realize_of_mem _ (.inr ⟨k,rfl⟩))

/-- logic.types.type (a), for any family of variables. -/
theorem ofFinite {α : Type} {p : Set (L.Formula α)}
    (h : ∀ s : Finset (L.Formula α), (s : Set (L.Formula α)) ⊆ p →
      IsType T (s : Set (L.Formula α))) : IsType T p := by
  classical
  obtain ⟨M,a,ha⟩ := compact (T := T) (fun φ : p => φ.val) (fun t => by
    obtain ⟨M,a,ha⟩ := h (t.map (Function.Embedding.subtype _)) (by simp)
    exact ⟨M,inferInstance,inferInstance,inferInstance,a,fun k hk => ha _ (by simp [hk])⟩)
  exact isType_of_realises (a := a) fun φ hφ => ha ⟨φ,hφ⟩

section
variable {M : Type w} [L.Structure M]

/-- logic.types.type.proof, step 3: `T_A` is complete, so each finite part of a type over `A`
has a solution in `M`. -/
theorem finitePart {α : Type} [Finite α] {A : Set M} {p : Set (L[[A]].Formula α)}
    (h : IsType (theoryOver L A) p) (s : Finset (L[[A]].Formula α))
    (hs : (s : Set _) ⊆ p) : ∃ b : α → M, ∀ φ ∈ s, φ.Realize b := by
  obtain ⟨N,a,ha⟩ := h
  let σ : L[[A]].Sentence := ((s.toList.foldr (· ⊓ ·) ⊤ : L[[A]].Formula α).relabel
    (Sum.inr : α → Empty ⊕ α)).iExs α
  have eval {P : Type _} [L[[A]].Structure P] : P ⊨ σ ↔ ∃ b : α → P, ∀ φ ∈ s, φ.Realize b := by
    simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel]
    simp only [Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList,
      Sum.elim_comp_inr]
  have eval' : M ⊨ σ ↔ ∃ b : α → M, ∀ φ ∈ s, φ.Realize b := by
    simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel]
    simp only [Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList,
      Sum.elim_comp_inr]
  by_contra n
  have neg : σ.not ∈ theoryOver L A := by
    change M ⊨ σ.not
    rw [Sentence.realize_not, eval']; exact n
  have := N.is_model.realize_of_mem _ neg
  rw [Sentence.realize_not] at this
  exact this (eval.mpr ⟨a,fun φ hφ => ha φ (hs hφ)⟩)

/-- The types over `A` are the sets of formulas that `M` satisfies finitely. -/
theorem over_iff [Nonempty M] {α : Type} [Finite α] {A : Set M} {p : Set (L[[A]].Formula α)} :
    IsType (theoryOver L A) p ↔ ∀ s : Finset (L[[A]].Formula α), (s : Set _) ⊆ p →
      ∃ b : α → M, ∀ φ ∈ s, φ.Realize b :=
  ⟨finitePart, fun h => ofFinite fun s hs =>
    let ⟨_,hb⟩ := h s hs
    isType_of_realises (M := M) hb⟩

/-- logic.types.type (c): one elementary extension realises all types over all subsets of `M`. -/
theorem extension (L : FirstOrder.Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    ∃ (N : Type max u v w) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ∀ (A : Set M) (n : ℕ) (p : Set (L[[A]].Formula (Fin n))),
        IsType (theoryOver L A) p → RealisedAlong f p := by
  classical
  let I := Σ (A : Set M) (n : ℕ), {p : Set (L[[A]].Formula (Fin n)) // IsType (theoryOver L A) p}
  let J := Σ i : I, Fin i.2.1
  let K := {φ : L.Formula M // φ.Realize id} ⊕ Σ i : I, i.2.2.val
  let g : K → L.Formula (M ⊕ J) := Sum.elim (fun φ => φ.val.relabel Sum.inl)
    fun k => (vars k.2.val).relabel (Sum.map (↑) fun j => ⟨k.1,j⟩)
  obtain ⟨N,a,ha⟩ := compact (T := (∅ : L.Theory)) g (by
    intro t
    have sol (i : I) : ∃ b : Fin i.2.1 → M, ∀ φ : i.2.2.val, Sum.inr ⟨i,φ⟩ ∈ t →
        φ.val.Realize b := by
      obtain ⟨b,hb⟩ := finitePart i.2.2.property
        ((t.preimage (fun φ : i.2.2.val => (Sum.inr ⟨i,φ⟩ : K))
          (fun x _ y _ e => eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)).map (Function.Embedding.subtype _)) (by simp)
      exact ⟨b,fun φ hφ => hb φ
        (Finset.mem_map.mpr ⟨φ,Finset.mem_preimage.mpr hφ,rfl⟩)⟩
    choose b hb using sol
    refine ⟨M,inferInstance,inferInstance,inferInstance,Sum.elim id fun j => b j.1 j.2,?_⟩
    rintro (φ|⟨i,φ⟩) hk
    · simp only [g, Sum.elim_inl, Formula.realize_relabel]
      exact φ.property
    · simp only [g, Sum.elim_inr, Formula.realize_relabel, Sum.elim_comp_map]
      exact (vars_set _ _).mp (hb i φ hk))
  refine ⟨N,inferInstance,⟨fun m => a (.inl m), fun n φ x => ?_⟩, fun A n p hp => ?_⟩
  · have pass (ψ : L.Formula (Fin n)) (h : ψ.Realize x) :
        ψ.Realize ((fun m => a (.inl m)) ∘ x) := by
      have := ha (.inl ⟨ψ.relabel x, by rwa [Formula.realize_relabel, Function.id_comp]⟩)
      simp only [g, Sum.elim_inl, Formula.realize_relabel] at this
      exact this
    refine ⟨fun h => ?_, pass φ⟩
    by_contra n
    exact pass φ.not n h
  · refine ⟨fun j => a (.inr ⟨⟨A,n,p,hp⟩,j⟩), fun φ hφ => ?_⟩
    have := ha (.inr ⟨⟨A,n,p,hp⟩,⟨φ,hφ⟩⟩)
    simp only [g, Sum.elim_inr, Formula.realize_relabel] at this
    convert this using 1
    ext (_|_) <;> rfl
end
end Arche.Lessons.TypesOfModels.Realising
