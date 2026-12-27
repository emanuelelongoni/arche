import Arche.Lessons.Astra.SeriesGroupsWithOperators1.Shared
import Arche.Lessons.GroupSeries.OperatorJordanHolder

namespace Arche.Lessons.Astra.SeriesGroupsWithOperators1.Flag

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.OperatorJordanHolder
open Shared Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

noncomputable def tailSpan (K : Type*) [Field K] [Module K V] (v : Fin n → V) (i : ℕ) :=
  span K (v '' {j | i ≤ j.val})

lemma last (v : Fin n → V) : groupOf (tailSpan K v n) = ⊥ := by
  have e : {j : Fin n | n ≤ j.val} = ∅ := by ext j; simp
  simp [tailSpan,e,groupOf]

lemma covers {v : Fin n → V} (h : LinearIndependent K v) (i : Fin n) :
    CovBy (tailSpan K v (i.val+1)) (tailSpan K v i.val) := by
  have e : {j : Fin n | i.val ≤ j.val} = insert i {j | i.val+1 ≤ j.val} := by
    ext j
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff]
    omega
  unfold tailSpan
  rw [e,Set.image_insert_eq,span_insert]
  exact covBy_span_singleton_sup (h.notMem_span_image (by simp))

lemma simple {v : Fin n → V} (h : LinearIndependent K v) (i : Fin n) :
    OpSimpleFactor (scalar K V) (groupOf (tailSpan K v i.val))
      (groupOf (tailSpan K v (i.val+1))) := by
  have c := covers h i
  refine ⟨inferInstance,c.lt,fun X l u _ hx => ?_⟩
  let N := moduleOf X hx
  have low : tailSpan K v (i.val+1) ≤ N := l
  have high : N ≤ tailSpan K v i.val := u
  rcases low.eq_or_lt with e|e
  · exact .inl (congrArg groupOf e.symm)
  exact .inr (congrArg groupOf (high.eq_or_lt.resolve_right (c.2 e)))

noncomputable def flag (b : Module.Basis (Fin n) K V) : Series (Multiplicative V) where
  length := n
  term i := groupOf (tailSpan K b i.val)
  first := by simp [tailSpan,b.span_eq,groupOf]
  last := last b
  step i := (covers b.linearIndependent i).le

lemma composition (b : Module.Basis (Fin n) K V) :
    IsOpComposition (scalar K V) (flag b) :=
  ⟨⟨fun _ => inferInstance,fun _ => admissible _⟩,simple b.linearIndependent⟩

lemma boundList {m : ℕ} (b : Module.Basis (Fin n) K V) {v : Fin m → V}
    (h : LinearIndependent K v) : m ≤ n := by
  let terms (i : Fin (m+2)) : Subgroup (Multiplicative V) :=
    if i.val = 0 then ⊤ else groupOf (tailSpan K v (i.val-1))
  let T : Series (Multiplicative V) := {
    length := m+1
    term := terms
    first := by simp [terms]
    last := by simp [terms,last]
    step := by
      intro i
      cases i using Fin.cases with
      | zero => simp [terms]
      | succ j =>
        simp only [terms,Fin.val_succ,Fin.val_castSucc,Nat.add_sub_cancel,
          Nat.succ_ne_zero,ite_false]
        exact (covers h j).le }
  have ht : IsOpSeries (scalar K V) T := by
    refine ⟨fun _ => inferInstance,?_⟩
    intro i
    change Admissible _ (terms i)
    unfold terms
    split
    · exact fun _ _ _ => trivial
    exact admissible _
  let f : Fin m → {i : Fin T.length // T.term i.succ ≠ T.term i.castSucc} :=
    fun j => ⟨j.succ,by
      change terms j.succ.succ ≠ terms j.succ.castSucc
      simp only [terms,Fin.val_succ,Fin.val_castSucc,Nat.add_sub_cancel,
        Nat.succ_ne_zero,ite_false]
      exact (simple h j).2.1.ne⟩
  have inj : Function.Injective f := fun _ _ e => Fin.succ_injective _ (congrArg Subtype.val e)
  have := (Nat.card_le_card_of_injective f inj).trans (bound _ _ (composition b) ht)
  rwa [Nat.card_fin] at this

theorem certificate (b : Module.Basis (Fin n) K V) :
    IsOpComposition (scalar K V) (flag b) ∧ (flag b).length = n ∧
    (∀ S : Series (Multiplicative V), IsOpComposition (scalar K V) S → S.length = n) ∧
    (∀ {ι : Type*}, Module.Basis ι K V → Finite ι ∧ Nat.card ι = n) := by
  have length (S : Series (Multiplicative V)) (hs : IsOpComposition (scalar K V) S) :
      S.length = n := length_eq (jordan_holder _ _ hs (composition b))
  refine ⟨composition b,rfl,length,?_⟩
  intro ι d
  have fin : Finite ι := by
    by_contra! h
    let j : Fin (n+1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    have := boundList b (d.linearIndependent.comp j j.injective)
    omega
  let e := Finite.equivFin ι
  exact ⟨fin,length _ (composition (d.reindex e))⟩

end Arche.Lessons.Astra.SeriesGroupsWithOperators1.Flag
