import Mathlib

namespace Arche.Lessons.TruthInStructures.LowenheimSkolem

-- Formula induction adapted from Mathlib/ModelTheory/ElementaryMaps.lean.
-- Copyright (c) 2022 Aaron Anderson. Apache 2.0.
open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open FirstOrder.Language.Substructure FirstOrder.Language.Theory
universe u
variable {L : FirstOrder.Language.{u,u}} {M N : Type u} [L.Structure M] [L.Structure N]

private theorem inductionTest (f : M ↪[L] N)
    (htv :
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → M) (a : N),
        φ.Realize default (Fin.snoc (f ∘ x) a : _ → N) →
          ∃ b : M, φ.Realize default (Fin.snoc (f ∘ x) (f b) : _ → N)) :
    ∀ {n} (φ : L.Formula (Fin n)) (x : Fin n → M), φ.Realize (f ∘ x) ↔ φ.Realize x := by
  suffices h : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (xs : Fin n → M),
      φ.Realize (f ∘ default) (f ∘ xs) ↔ φ.Realize default xs by
    intro n φ x
    exact φ.realize_relabel_sumInr.symm.trans (_root_.trans (h n _ _) φ.realize_relabel_sumInr)
  refine fun n φ => φ.recOn ?_ ?_ ?_ ?_ ?_
  · exact fun {_} _ => Iff.rfl
  · intros
    simp [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
  · intro _ _ R ts xs
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    simp_rw [← Function.comp_apply (f := (f : M → N)),
      ← Function.comp_apply (f := Term.realize (Sum.elim default xs)),
      ← Function.comp_apply (f := (f : M → N) ∘ Term.realize (Sum.elim default xs))]
    rw [Function.comp_assoc, f.map_rel]
  · intro _ _ _ ih1 ih2 _
    simp [ih1, ih2]
  · intro n φ ih xs
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a => ?_, ?_⟩
    · rw [← ih, Fin.comp_snoc]
      exact h (f a)
    · contrapose!
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := htv n φ.not xs a (by
          rw [BoundedFormula.realize_not, ← Unique.eq_default (f ∘ default)]
          exact ha)
      refine ⟨b, fun h => hb (Eq.mp ?_ ((ih _).2 h))⟩
      rw [Unique.eq_default (f ∘ default), Fin.comp_snoc]


def Meets (A : Set M) (L : FirstOrder.Language.{u,u}) [L.Structure M] : Prop :=
  ∀ n (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → M), (∀ i, x i ∈ A) →
    ∀ a : M, φ.Realize default (Fin.snoc x a) →
      ∃ b ∈ A, φ.Realize default (Fin.snoc x b)

private theorem test {A : Set M} (h : Meets A L) :
    ∃ S : L.ElementarySubstructure M, (S : Set M) = A := by
  have closed {n} (f : L.Functions n) (x : Fin n → M) (hx : ∀ i, x i ∈ A) :
      funMap f x ∈ A := by
    let φ : L.BoundedFormula Empty (n+1) :=
      .equal (.var (.inr (Fin.last n))) (.func f fun i => .var (.inr i.castSucc))
    have eval (a : M) : φ.Realize default (Fin.snoc x a) ↔ a = funMap f x := by
      simp [φ, BoundedFormula.Realize, Term.realize]
    obtain ⟨b,hb,eq⟩ := h n φ x hx _ ((eval _).mpr rfl)
    exact (eval b).mp eq ▸ hb
  let S : L.Substructure M := ⟨A,closed⟩
  have elem : S.IsElementary := by
    apply inductionTest S.subtype
    intro n φ x a ha
    obtain ⟨b,hb,eq⟩ := h n φ (S.subtype ∘ x) (fun i => (x i).property) a ha
    exact ⟨⟨b,hb⟩,eq⟩
  exact ⟨⟨S,elem⟩,rfl⟩

variable [Nonempty M]
def stages (L : FirstOrder.Language.{u,u}) [L.Structure M] (B : Set M) : ℕ → Set M
  | 0 => B
  | n+1 => stages L B n ∪ {a | ∃ (k : ℕ) (φ : L.BoundedFormula Empty (k+1)) (x : Fin k → M),
      (∀ i, x i ∈ stages L B n) ∧ (∃ b, φ.Realize default (Fin.snoc x b)) ∧
      a = Classical.epsilon (fun b => φ.Realize default (Fin.snoc x b))}

private theorem meetStages (B : Set M) : Meets (⋃ n, stages L B n) L := by
  have mono : Monotone (stages L B) :=
    monotone_nat_of_le_succ fun i => by rw [stages]; exact Set.subset_union_left
  intro k φ x hx a ha
  choose t ht using fun i => Set.mem_iUnion.mp (hx i)
  let n := Finset.univ.sup t
  have allIn (i) : x i ∈ stages L B n :=
    mono (Finset.le_sup (f := t) (Finset.mem_univ i)) (ht i)
  refine ⟨_,Set.mem_iUnion.mpr ⟨n+1, ?_⟩,Classical.epsilon_spec (p := fun b => φ.Realize default (Fin.snoc x b)) ⟨a,ha⟩⟩
  rw [stages]
  exact .inr ⟨k,φ,x,allIn,⟨a,ha⟩,rfl⟩

/-- logic.models.lowenheim-skolem.proof (a), by a countable union of witness stages. -/
theorem down (A : Set M) (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) (hl : L.card ≤ κ)
    (ha : #A ≤ κ) (hm : κ ≤ #M) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧ #S = κ := by
  obtain ⟨f⟩ := (show Nonempty (κ.out ↪ M) from (show #κ.out ≤ #M by simpa))
  let B := A ∪ Set.range f
  have size : #B = κ := by
    have hr : #(Set.range f) = κ := by rw [mk_range_eq f f.injective,mk_out]
    apply le_antisymm
    · exact (mk_union_le _ _).trans (by rw [hr,add_comm,add_eq_max hi]; exact max_le le_rfl ha)
    · exact hr.ge.trans (mk_le_mk_of_subset Set.subset_union_right)
  obtain ⟨S,hs⟩ := test (meetStages (L := L) B)
  have lower : B ⊆ S := by rw [hs]; exact Set.subset_iUnion (stages L B) 0
  let C := closure (L.sum L.skolem₁) B
  have upper (n) : stages L B n ⊆ C := by
    induction n with
    | zero => exact subset_closure
    | succ n ih =>
      rw [stages]
      rintro a (ha' | ⟨k,φ,x,hx,_,rfl⟩)
      · exact ih ha'
      · exact C.fun_mem (LHom.sumInr.onFunction φ) x (fun i => ih (hx i))
  refine ⟨S,Set.subset_union_left.trans lower,le_antisymm ?_
    (size.ge.trans (mk_le_mk_of_subset lower))⟩
  have sub : (S : Set M) ⊆ C := by rw [hs]; exact Set.iUnion_subset upper
  apply (mk_le_mk_of_subset sub).trans
  have bound := lift_card_closure_le (L := L.sum L.skolem₁) (s := B)
  simp only [lift_id,size,add_eq_max hi] at bound
  exact bound.trans (max_le hi (max_le le_rfl (card_functions_sum_skolem₁_le.trans (max_le hi hl))))

/-- logic.models.lowenheim-skolem.proof (b), by the diagram and distinct new constants. -/
theorem up [Infinite M] (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) (hl : L.card ≤ κ)
    (hm : #M ≤ κ) :
    ∃ P : Bundled L.Structure, Nonempty (M ↪ₑ[L] P) ∧ #P = κ := by
  let D := L.elementaryDiagram M
  let J := (Set.univ : Set κ.out)
  let inc := L[[M]].lhomWithConstants κ.out
  have sat : IsSatisfiable (inc.onTheory D ∪ L[[M]].distinctConstantsTheory J) := by
    rw [distinctConstantsTheory_eq_iUnion, Set.union_iUnion, isSatisfiable_directed_union_iff]
    · intro t
      apply isSatisfiable_union_distinctConstantsTheory_of_card_le D _ M
      exact (lift_le_aleph0.2 (finset_card_lt_aleph0 _).le).trans
        (aleph0_le_lift.2 (aleph0_le_mk M))
    · apply Monotone.directed_le
      refine monotone_const.union (monotone_distinctConstantsTheory.comp ?_)
      simp only [Finset.coe_map, Function.Embedding.coe_subtype]
      exact Monotone.comp (g := Set.image ((↑) : J → κ.out)) (f := ((↑) : Finset J → Set J))
        Set.monotone_image fun _ _ => Finset.coe_subset.2
  obtain ⟨Q⟩ := sat
  have distinct : Q ⊨ L[[M]].distinctConstantsTheory J := Q.is_model.mono Set.subset_union_right
  have large := card_le_of_model_distinctConstantsTheory L[[M]] J Q
  simp only [J,mk_univ,mk_out,lift_id] at large
  let R := (Q.is_model.mono (Set.subset_union_left (s := inc.onTheory D))).bundled.reduct inc
  have lang : L[[M]].card ≤ κ := by
    rw [card_withConstants,lift_id,lift_id]
    exact (add_le_add hl hm).trans (by rw [add_eq_max hi,max_self])
  obtain ⟨S,_,size⟩ := down (L := L[[M]]) (∅ : Set R) κ hi lang (by simp) large
  let := (L.lhomWithConstants M).reduct S
  have : S ⊨ L.elementaryDiagram M := (S.theory_model_iff D).mpr R.is_model
  exact ⟨Bundled.of S,⟨ElementaryEmbedding.ofModelsElementaryDiagram L M S⟩,size⟩

/-- logic.models.lowenheim-skolem.proof, the countable-language consequence. -/
theorem spectrum [Infinite M] (T : L.Theory) (h : M ⊨ T) (hl : L.card ≤ ℵ₀)
    (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) :
    ∃ P : Bundled L.Structure, P ⊨ T ∧ #P = κ := by
  rcases le_total κ #M with small | large
  · obtain ⟨S,_,size⟩ := down (∅ : Set M) κ hi (hl.trans hi) (by simp) small
    exact ⟨Bundled.of S,(S.theory_model_iff T).mpr h,size⟩
  · obtain ⟨P,⟨f⟩,size⟩ := up κ hi (hl.trans hi) large
    exact ⟨P,(f.theory_model_iff T).mp h,size⟩

end Arche.Lessons.TruthInStructures.LowenheimSkolem
