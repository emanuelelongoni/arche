import Mathlib

namespace Arche.Lessons.TruthInStructures.Nonstandard

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

private theorem extendTheory {L : FirstOrder.Language.{0,0}} (T : L.Theory)
    (p : ℕ → L.Sentence)
    (h : ∀ n : ℕ, ∃ M : ModelType.{0,0,0} T, ∀ i ≤ n, M ⊨ p i) :
    (T ∪ Set.range p : L.Theory).IsSatisfiable := by
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro s hs
  have bound : ∃ n : ℕ, ∀ φ ∈ s, φ ∈ T ∨ ∃ i ≤ n, p i = φ := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨n, hn⟩ := ih (fun _ hx => hs (Finset.mem_insert_of_mem hx))
      have ha : a ∈ T ∨ ∃ i, p i = a := hs (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, a ∈ T ∨ ∃ i ≤ m, p i = a := by
        rcases ha with ha | ⟨i,rfl⟩
        · exact ⟨0,.inl ha⟩
        · exact ⟨i,.inr ⟨i,le_rfl,rfl⟩⟩
      refine ⟨max m n, fun φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hx
      · exact hm.imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_left hi,e⟩
      · exact (hn φ hx).imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_right hi,e⟩
  obtain ⟨n, hn⟩ := bound
  obtain ⟨M, hM⟩ := h n
  have inst : M ⊨ (s : L.Theory) := by
    constructor
    intro φ hφ
    rcases hn φ hφ with ht | ⟨i,hi,rfl⟩
    · exact realize_sentence_of_mem T ht
    · exact hM i hi
  exact ⟨ModelType.of _ M⟩

open Cardinal FirstOrder.Language.Structure

abbrev L : FirstOrder.Language.{0,0} :=
  ⟨fun n => Fin (if n = 0 ∨ n = 2 then 2 else 0), fun n => Fin (if n = 2 then 1 else 0)⟩

instance : L.Structure ℕ where
  funMap := fun {n} f x => if hn : 2 ≤ n then
    if f.val = 0 then x ⟨0,by omega⟩ + x ⟨1,hn⟩ else x ⟨0,by omega⟩ * x ⟨1,hn⟩
    else f.val
  RelMap := fun {n} _ x => if hn : 2 ≤ n then x ⟨0,by omega⟩ < x ⟨1,hn⟩ else False

def ltSym : L.Relations 2 := ⟨0,by decide⟩
def zeroT {α : Type} : L.Term α := .func (l := 0) ⟨0,by decide⟩ Fin.elim0
def nextT {α : Type} (t : L.Term α) : L.Term α :=
  .func (l := 2) ⟨0,by decide⟩ ![t,.func (l := 0) ⟨1,by decide⟩ Fin.elim0]
def num : ℕ → L.Term Empty
  | 0 => zeroT
  | n+1 => nextT (num n)

variable (M : Type) [L.Structure M]
def val (n : ℕ) : M := (num n).realize default
def succ (x : M) : M := funMap (L := L) (n := 2) ⟨0,by decide⟩
  ![x,funMap (L := L) (n := 0) ⟨1,by decide⟩ Fin.elim0]
def less (x y : M) := RelMap ltSym ![x,y]
abbrev inc := L.lhomWithConstants Unit
def beyond (n : ℕ) : L[[Unit]].Sentence :=
  (inc.onRelation ltSym).formula ![inc.onTerm (num n),(L.con ()).term]

private theorem eval (n : ℕ) : val ℕ n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem meaning [L[[Unit]].Structure M] [inc.IsExpansionOn M] (n : ℕ) :
    M ⊨ beyond n ↔ less M (val M n) (L.con () : M) := by
  rw [beyond,Sentence.Realize,Formula.realize_rel,inc.map_onRelation]
  unfold less val
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i
  · exact inc.realize_onTerm _ _
  · simp

/-- logic.models.nonstandard.proof (a), compactness then downward Löwenheim–Skolem. -/
theorem existsModel : ∃ P : ModelType.{0,0,0} (L.completeTheory ℕ),
    #P = ℵ₀ ∧ (P ≅[L] ℕ) ∧ ∃ c : P, ∀ n, less P (val P n) c := by
  let T := inc.onTheory (L.completeTheory ℕ)
  have sat := extendTheory T beyond (by
    intro n
    let : (constantsOn Unit).Structure ℕ := constantsOn.structure (fun _ => n+1)
    have : ℕ ⊨ T := (inc.onTheory_model _).mpr inferInstance
    refine ⟨ModelType.of T ℕ,fun i hi => (meaning ℕ i).mpr ?_⟩
    rw [eval]
    exact Nat.lt_succ_of_le hi)
  let Q := sat.some
  let : L.Structure Q := inc.reduct Q
  have ht : Q ⊨ T := Model.mono Q.is_model Set.subset_union_left
  have hq : Q ⊨ L.completeTheory ℕ := (inc.onTheory_model _).mp ht
  have eq : Q ≅[L] ℕ := elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory ℕ Q)
  have inf : Infinite Q := (model_infiniteTheory_iff L).mp
    (eq.theory_model_iff.mpr (inferInstance : ℕ ⊨ L.infiniteTheory))
  have small : L.card ≤ ℵ₀ := by
    unfold FirstOrder.Language.card Symbols L
    exact mk_le_aleph0
  have small' : L[[Unit]].card ≤ ℵ₀ := by
    rw [card_withConstants,lift_id,lift_id]
    exact (add_le_add small (mk_le_aleph0 (α := Unit))).trans (by simp)
  obtain ⟨S,_,size⟩ := exists_elementarySubstructure_card_eq L[[Unit]] (∅ : Set Q)
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa) (by simp)
  let := inc.reduct S
  have hs : S ⊨ L.completeTheory ℕ := (inc.onTheory_model _).mp ((S.theory_model_iff T).mpr ht)
  have se : S ≅[L] ℕ := elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory ℕ S)
  refine ⟨ModelType.of _ S,by simpa using size,se, (L.con () : S),fun n => (meaning S n).mp ?_⟩
  exact (S.realize_sentence _).mpr (realize_sentence_of_mem (T ∪ Set.range beyond) (.inr ⟨n,rfl⟩))

abbrev Params (n : ℕ) := Empty ⊕ Fin n
abbrev PredF (n : ℕ) := L.Formula (Params n ⊕ Unit)
variable {n : ℕ}
def holds (φ : PredF n) (b : Fin n → M) (x : M) :=
  φ.Realize (Sum.elim (Sum.elim default b) (fun _ => x))

noncomputable def schema (φ : PredF n) : L.Sentence :=
  let base : L.Formula (Params n) := φ.subst (Sum.elim Term.var (fun _ => zeroT))
  let step : PredF n := φ.subst (fun a => nextOrVar a)
  (Formula.imp (base ⊓ (Formula.imp φ step).iAlls Unit) (φ.iAlls Unit)).iAlls (Fin n)
where
  nextOrVar (a : Params n ⊕ Unit) : L.Term (Params n ⊕ Unit) :=
    match a with
    | .inl p => .var (.inl p)
    | .inr u => nextT (.var (.inr u))

private theorem evalNext {α : Type} (x : α → M) (t : L.Term α) :
    (nextT t).realize x = succ M (t.realize x) := by
  unfold nextT succ
  rw [Term.realize_func]
  congr 1
  funext i
  fin_cases i
  · rfl
  · change funMap (L := L) (n := 0) ⟨1,by decide⟩
      (fun i => (Fin.elim0 i : L.Term α).realize x) =
      funMap (L := L) (n := 0) ⟨1,by decide⟩ (Fin.elim0 : Fin 0 → M)
    congr 1
    funext j
    exact Fin.elim0 j

private theorem compareEval (i j : ℕ) :
    M ⊨ ltSym.formula ![num i,num j] ↔ less M (val M i) (val M j) := by
  rw [Sentence.Realize,Formula.realize_rel]
  unfold less val
  apply iff_of_eq
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem inductionMeaning (φ : PredF n) :
    M ⊨ schema φ ↔ ∀ b : Fin n → M, holds M φ b (val M 0) ∧
      (∀ x, holds M φ b x → holds M φ b (succ M x)) → ∀ x, holds M φ b x := by
  simp only [schema,Sentence.Realize,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_inf,holds]
  simp only [Formula.Realize,BoundedFormula.realize_subst]
  apply forall_congr'
  intro b
  apply imp_congr
  · apply and_congr
    · apply iff_of_eq
      congr 1
      funext a
      cases a with
      | inl => rfl
      | inr =>
        simp only [Sum.elim_inr,val,num,zeroT,Term.realize_func]
        congr 1
        funext j
        exact Fin.elim0 j
    · have step (x : M) :
          (fun a => (schema.nextOrVar (n := n) a).realize
            (Sum.elim (Sum.elim default b) (fun _ => x))) =
            Sum.elim (Sum.elim default b) (fun _ => succ M x) := by
        funext a
        cases a with
        | inl => rfl
        | inr => exact evalNext M _ _
      constructor
      · intro h x hx
        rw [← step]
        exact h (fun _ => x) hx
      · intro h i
        have e : i = fun _ => i () := by funext u; cases u; rfl
        rw [e,step]
        exact h (i ())
  · exact ⟨fun h x => h (fun _ => x),fun h i => h (i ())⟩

/-- logic.models.nonstandard.proof (b), transfer of induction with parameters. -/
theorem overspill (eq : M ≅[L] ℕ) (c : M) (hc : ∀ i, less M (val M i) c)
    (φ : PredF n) (b : Fin n → M) (h : ∀ i, holds M φ b (val M i)) :
    ∃ d, d ∉ Set.range (val M) ∧ holds M φ b d := by
  by_contra! bad
  have standard : ℕ ⊨ schema φ := (inductionMeaning ℕ φ).mpr fun p hp =>
    Nat.rec hp.1 hp.2
  have ind := (inductionMeaning M φ).mp ((elementarilyEquivalent_iff.mp eq _).mpr standard)
  have closed (x) (hx : holds M φ b x) : holds M φ b (succ M x) := by
    obtain ⟨i,rfl⟩ : x ∈ Set.range (val M) := by by_contra he; exact bad x he hx
    simpa only [val,num,evalNext] using h (i+1)
  have yes := ind b ⟨h 0,closed⟩ c
  apply bad c _ yes
  rintro ⟨i,rfl⟩
  let p := ltSym.formula ![num i,num i]
  have no : ¬ ℕ ⊨ p := fun hp => Nat.lt_irrefl (val ℕ i) ((compareEval ℕ i i).mp hp)
  exact no ((elementarilyEquivalent_iff.mp eq p).mp ((compareEval M i i).mpr (hc i)))

/-- logic.models.nonstandard.proof, undefinability of the standard cut. -/
theorem undefinable (eq : M ≅[L] ℕ) (c : M) (hc : ∀ i, less M (val M i) c)
    (φ : PredF n) (b : Fin n → M) :
    ¬ ∀ x, holds M φ b x ↔ x ∈ Set.range (val M) := by
  intro defn
  obtain ⟨d,hd,hφ⟩ := overspill M eq c hc φ b (fun i => (defn _).mpr ⟨i,rfl⟩)
  exact hd ((defn d).mp hφ)

/-- logic.models.nonstandard.proof, the numerals identify an ordered copy of ℕ. -/
theorem numeralCopy (eq : M ≅[L] ℕ) :
    Function.Injective (val M) ∧ ∀ i j, less M (val M i) (val M j) ↔ i < j := by
  have cmp (i j) : less M (val M i) (val M j) ↔ i < j := by
    rw [← compareEval,elementarilyEquivalent_iff.mp eq _,compareEval,eval,eval]
    rfl
  refine ⟨?_,cmp⟩
  intro i j e
  apply le_antisymm
  · by_contra! h
    have a := (cmp j i).mpr h
    rw [e] at a
    exact (lt_irrefl j) ((cmp j j).mp a)
  · by_contra! h
    have a := (cmp i j).mpr h
    rw [e] at a
    exact (lt_irrefl j) ((cmp j j).mp a)

end Arche.Lessons.TruthInStructures.Nonstandard
