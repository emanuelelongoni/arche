import Mathlib.ModelTheory.Topology.Types
import Mathlib.ModelTheory.DirectLimit
import Mathlib.Tactic

/-! Common definitions for the certificates of the cluster `logic-types`, and lemmas on them. -/

namespace Arche.Lessons.TypesOfModels.Shared
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
universe u v w
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory} {α : Type}

/-- The tuple `a` realises the set `p` of formulas. -/
def Realises {α : Type*} {M : Type*} [L.Structure M] (p : Set (L.Formula α)) (a : α → M) : Prop :=
  ∀ φ ∈ p, φ.Realize a

/-- `M` omits `p`. -/
def Omits (M : Type*) [L.Structure M] (p : Set (L.Formula α)) : Prop :=
  ¬ ∃ a : α → M, Realises p a

/-- `p` is a type of `T`: some model of `T` has a tuple that realises it. -/
def IsType (T : L.Theory) (p : Set (L.Formula α)) : Prop :=
  ∃ (M : Theory.ModelType.{u,v,max u v} T) (a : α → M), Realises p a

/-- A type is complete if it contains each formula or its negation. -/
def IsComplete (T : L.Theory) (p : Set (L.Formula α)) : Prop :=
  IsType T p ∧ ∀ φ : L.Formula α, φ ∈ p ∨ φ.not ∈ p

/-- A set of formulas is isolated if one consistent formula implies all of it in all models. -/
def Isolated (T : L.Theory) (p : Set (L.Formula α)) : Prop :=
  ∃ φ : L.Formula α, IsType T {φ} ∧
    ∀ ψ ∈ p, ∀ (M : Theory.ModelType.{u,v,max u v} T) (a : α → M), φ.Realize a → ψ.Realize a

/-- The type of a tuple. -/
def tp (L : FirstOrder.Language.{u,v}) {α : Type*} {M : Type*} [L.Structure M] (a : α → M) :
    Set (L.Formula α) := {φ | φ.Realize a}

/-- The space `S_n(T)`, with the points and the topology of Mathlib. -/
abbrev Sn (T : L.Theory) (n : ℕ) := T.CompleteType (Fin n)

/-- The formulas of a point of the space of types. -/
def forms (p : T.CompleteType α) : Set (L.Formula α) := {φ | Formula.equivSentence φ ∈ p}

/-- The theory `T_A` of `M` with constants for the elements of `A`. -/
abbrev theoryOver (L : FirstOrder.Language.{u,v}) {M : Type*} [L.Structure M] (A : Set M) :
    L[[A]].Theory := L[[A]].completeTheory M

/-- Each complete `1`-type over a finite subset is realised. -/
def OmegaSaturated (L : FirstOrder.Language.{u,v}) (M : Type*) [L.Structure M] : Prop :=
  ∀ A : Set M, A.Finite → ∀ p : Set (L[[A]].Formula (Fin 1)), IsComplete (theoryOver L A) p →
    ∃ a : Fin 1 → M, Realises p a

section
variable {M : Type w} [L.Structure M] [Nonempty M]

/-- A set of formulas with a common solution in a model of any size is a type. -/
lemma isType_of_realises [M ⊨ T] {p : Set (L.Formula α)} {a : α → M} (h : Realises p a) :
    IsType T p := by
  let := constantsOn.structure a
  have m : M ⊨ (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' p := by
    refine ((LHom.onTheory_model _ _).2 inferInstance).union ⟨?_⟩
    rintro _ ⟨φ,hφ,rfl⟩
    exact (Formula.realize_equivSentence M φ).mpr (h φ hφ)
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := (L.lhomWithConstants α).onTheory T ∪
    Formula.equivSentence '' p) M
  refine ⟨(N.subtheoryModel Set.subset_union_left).reduct (L.lhomWithConstants α),
    fun i => (show N from (L.con i : N)), fun φ hφ => ?_⟩
  let := (L.lhomWithConstants α).reduct N
  exact (Formula.realize_equivSentence N φ).mp
    (N.is_model.realize_of_mem _ (.inr ⟨φ,hφ,rfl⟩))

lemma isComplete_tp [M ⊨ T] (a : α → M) : IsComplete T (tp L a) :=
  ⟨isType_of_realises (a := a) fun _ h => h, fun φ => by
    simpa only [tp, Set.mem_ofPred_eq, Formula.realize_not] using em (φ.Realize a)⟩

/-- A formula that implies another one in all small models does so in all models. -/
lemma implies [M ⊨ T] {φ ψ : L.Formula α}
    (h : ∀ (N : Theory.ModelType.{u,v,max u v} T) (a : α → N), φ.Realize a → ψ.Realize a)
    {a : α → M} (ha : φ.Realize a) : ψ.Realize a := by
  by_contra n
  obtain ⟨N,b,hb⟩ := isType_of_realises (M := M) (T := T) (p := {φ,ψ.not}) (a := a) (by
    rintro _ (rfl|rfl)
    · exact ha
    · exact n)
  exact hb ψ.not (by simp) (h N b (hb φ (by simp)))

lemma tp_forms [M ⊨ T] (a : α → M) : forms (T.typeOf a) = tp L a := by
  ext φ; exact CompleteType.formula_mem_typeOf (T := T)

omit [Nonempty M] in
/-- A complete type is the type of each tuple that realises it. -/
lemma eq_tp {α : Type*} {p : Set (L.Formula α)} (h : ∀ φ : L.Formula α, φ ∈ p ∨ φ.not ∈ p) {a : α → M}
    (r : Realises p a) : p = tp L a := by
  ext φ
  exact ⟨r φ, fun t => (h φ).resolve_right fun n => r _ n t⟩
end

lemma forms_injective : Function.Injective (forms : T.CompleteType α → _) := by
  intro p q h
  refine SetLike.ext fun σ => ?_
  have := Set.ext_iff.mp h (Formula.equivSentence.symm σ)
  simpa [forms] using this

/-- Each point of `S_n(T)` is the type of a tuple in a model. -/
lemma exists_tuple (p : T.CompleteType α) :
    ∃ (M : Theory.ModelType.{u,v,max u v} T) (a : α → M), forms p = tp L a := by
  obtain ⟨M,a,rfl⟩ := exists_modelType_is_realized_in T p
  exact ⟨M,a,tp_forms a⟩

/-- The points of `S_n(T)` are exactly the complete types. -/
lemma isComplete_iff {p : Set (L.Formula α)} :
    IsComplete T p ↔ ∃ P : T.CompleteType α, forms P = p := by
  constructor
  · rintro ⟨⟨M,a,r⟩,c⟩
    exact ⟨T.typeOf a, by rw [tp_forms, eq_tp c r]⟩
  · rintro ⟨P,rfl⟩
    obtain ⟨M,a,h⟩ := exists_tuple P
    rw [h]; exact isComplete_tp a

/-- A formula with constants from `A`, read as a formula in more variables. -/
def vars {A : Type*} (φ : L[[A]].Formula α) : L.Formula (A ⊕ α) := BoundedFormula.constantsVarsEquiv φ

lemma vars_iff {A : Type*} {M : Type*} [L.Structure M] (f : A → M) (φ : L[[A]].Formula α)
    (b : α → M) : (let _ := constantsOn.structure f; φ.Realize b) ↔
      (vars φ).Realize (Sum.elim f b) := by
  let := constantsOn.structure f
  exact BoundedFormula.realize_constantsVarsEquiv.symm

/-- Truth over a subset in terms of variables for its elements. -/
lemma vars_set {M : Type*} [L.Structure M] {A : Set M} (φ : L[[A]].Formula α) (b : α → M) :
    φ.Realize b ↔ (vars φ).Realize (Sum.elim (↑) b) := vars_iff _ φ b

lemma vars_surjective {A : Type*} : Function.Surjective (vars : L[[A]].Formula α → _) :=
  BoundedFormula.constantsVarsEquiv.surjective

/-- A formula uses only finitely many variables. -/
lemma support {β : Type*} (φ : L.Formula β) : ∃ (s : Finset β) (ψ : L.Formula s),
    ∀ {M : Type w} [L.Structure M] (v : β → M), φ.Realize v ↔ ψ.Realize (fun i : s => v i) := by
  classical
  exact ⟨φ.freeVarFinset, BoundedFormula.restrictFreeVar φ id, fun v =>
    (BoundedFormula.realize_restrictFreeVar v (by simp)).symm⟩

/-- The truth of a formula depends only on the values of its variables. -/
lemma agree {β : Type*} [DecidableEq β] {M : Type*} [L.Structure M] (φ : L.Formula β) {v z : β → M}
    (h : ∀ i ∈ φ.freeVarFinset, v i = z i) : φ.Realize v ↔ φ.Realize z :=
  (BoundedFormula.realize_restrictFreeVar (f := id) (v := fun i : φ.freeVarFinset => v i) v
    (by simp)).symm.trans (BoundedFormula.realize_restrictFreeVar (f := id) z
      (fun i => h i i.property))

/-- What a formula `θ` about all names says about finitely many of them: some values of the names
satisfy `θ`, and those of the names `d` are `x`. -/
lemma projection {β : Type*} [DecidableEq β] {n : ℕ} (θ : L.Formula β) (d : Fin n → β) :
    ∃ φ : L.Formula (Fin n), ∀ {P : Type w} [L.Structure P] [Nonempty P] (a : Fin n → P),
      φ.Realize a ↔ ∃ v : β → P, θ.Realize v ∧ ∀ i, a i = v (d i) := by
  -- `y` stands for the finitely many names in `θ` and in `d`
  let S := θ.freeVarFinset ∪ Finset.univ.image d
  let θ' : L.Formula S := BoundedFormula.restrictFreeVar θ
    fun i => ⟨i,Finset.mem_union_left _ i.property⟩
  have θ'_iff {P : Type w} [L.Structure P] (v : β → P) :
      θ'.Realize (fun i : S => v i) ↔ θ.Realize v :=
    BoundedFormula.realize_restrictFreeVar _ (by simp)
  let name (i : Fin n) : S :=
    ⟨d i,Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ i))⟩
  refine ⟨(θ'.relabel (Sum.inr : S → Fin n ⊕ S) ⊓ Formula.iInf fun i : Fin n =>
    (Term.var (Sum.inl i)).equal (Term.var (Sum.inr (name i)))).iExs S, fun {P} _ _ a => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inr]
  constructor
  · rintro ⟨y,hy,e⟩
    let v : β → P := fun i => if h : i ∈ S then y ⟨i,h⟩ else Classical.arbitrary P
    have onS (i : S) : v i = y i := by simp [v]
    exact ⟨v,(θ'_iff v).mp (by simpa only [onS] using hy),fun i => (e i).trans (onS (name i)).symm⟩
  · rintro ⟨v,hv,e⟩
    exact ⟨fun i => v i,(θ'_iff v).mpr hv,e⟩

/-- A finite set of formulas has a conjunction. -/
lemma conj {β : Type*} (s : Finset (L.Formula β)) : ∃ ψ : L.Formula β,
    ∀ {M : Type w} [L.Structure M] (v : β → M), ψ.Realize v ↔ ∀ φ ∈ s, φ.Realize v := by
  refine ⟨s.toList.foldr (· ⊓ ·) ⊤, fun v => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_foldr_inf, Finset.mem_toList]

/-- The existential formula over one more variable. -/
noncomputable def exOne {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) : L.Formula β := φ.iExs (Fin 1)

lemma exOne_iff {β : Type*} {M : Type*} [L.Structure M] (φ : L.Formula (β ⊕ Fin 1)) (v : β → M) :
    (exOne φ).Realize v ↔ ∃ y : M, φ.Realize (Sum.elim v fun _ => y) := by
  rw [exOne, Formula.realize_iExs]
  exact ⟨fun ⟨y,h⟩ => ⟨y 0, by convert h⟩,
    fun ⟨y,h⟩ => ⟨_,h⟩⟩

/-- A type over `A`, a set of elements of `M`, is realised in `N` along the map `f : M → N`. -/
def RealisedAlong {M : Type*} {N : Type*} [L.Structure N] {A : Set M} (f : M → N)
    (p : Set (L[[A]].Formula α)) : Prop :=
  ∃ b : α → N, ∀ φ ∈ p, (vars φ).Realize (Sum.elim (fun a : A => f a) b)

/-- Löwenheim and Skolem: a countable elementary substructure around countably many elements. -/
lemma down (hL : L.card ≤ Cardinal.aleph0) {N : Type w} [L.Structure N] [Infinite N] (Y : Set N)
    (hY : Y.Countable) : ∃ E : L.ElementarySubstructure N, Y ⊆ E ∧ Countable E := by
  obtain ⟨E,hE,size⟩ := exists_elementarySubstructure_card_eq L Y (Cardinal.aleph0.{0}) le_rfl
    (by simpa using hY.le_aleph0) (by simpa using hL) (by simp)
  exact ⟨E,hE,Cardinal.mk_le_aleph0_iff.mp (by simpa using size.le)⟩

section Chain
/-! The union of an elementary chain: `logic.types.saturated.proof`, step 3. -/
variable {G : ℕ → Type w} [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
  [DirectedSystem G fun i j h => f i j h]

/-- Each member of an elementary chain is an elementary substructure of the union. -/
lemma union_elementary (el : ∀ i j h n (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x) (i : ℕ) {n : ℕ} (φ : L.Formula (Fin n))
    (x : Fin n → G i) : φ.Realize (DirectLimit.of L ℕ G f i ∘ x) ↔ φ.Realize x := by
  let U := DirectLimit.of L ℕ G f
  have el' (i j h) {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → G i) :
      φ.Realize default (f i j h ∘ x) ↔ φ.Realize default x := by
    simpa only [Unique.eq_default] using! (⟨f i j h, fun n => el i j h n⟩ : G i ↪ₑ[L] G j).map_boundedFormula φ default x
  suffices H : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (i : ℕ) (x : Fin n → G i),
      φ.Realize default (U i ∘ x) ↔ φ.Realize default x by
    exact φ.realize_relabel_sumInr.symm.trans ((H _ _ i x).trans φ.realize_relabel_sumInr)
  intro n φ
  induction φ with
  | falsum => exact fun _ _ => Iff.rfl
  | equal t s =>
    intro i x
    simp only [BoundedFormula.Realize]
    rw [show Sum.elim (default : Empty → _) (U i ∘ x) = U i ∘ Sum.elim default x by
      ext (a|a) <;> [exact a.elim; rfl], HomClass.realize_term, HomClass.realize_term]
    exact (U i).injective.eq_iff
  | rel R ts =>
    intro i x
    simp only [BoundedFormula.Realize]
    rw [show Sum.elim (default : Empty → _) (U i ∘ x) = U i ∘ Sum.elim default x by
      ext (a|a) <;> [exact a.elim; rfl] ]
    have e : (fun k => (ts k).realize (U i ∘ Sum.elim default x)) =
        U i ∘ fun k => (ts k).realize (Sum.elim default x) :=
      funext fun k => HomClass.realize_term (U i)
    rw [e]
    exact (U i).map_rel R _
  | imp _ _ h k => intro i x; simp only [BoundedFormula.realize_imp, h, k]
  | @all n φ ih =>
    intro i x
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a
      rw [← ih, Fin.comp_snoc]
      exact h _
    · intro h y
      obtain ⟨j,b,rfl⟩ := DirectLimit.exists_of y
      -- A value of the variable lies in a later member, where the formula holds too.
      let k := max i j
      have hk := (BoundedFormula.realize_all.mp
        ((el' i k (le_max_left _ _) φ.all x).mpr h)) (f j k (le_max_right _ _) b)
      have := (ih k _).mpr hk
      rw [Fin.comp_snoc] at this
      convert this using 2
      · ext t; exact DirectLimit.of_f.symm
      · exact DirectLimit.of_f.symm

omit f [DirectedSystem G fun i j h => f i j h] in
/-- The union of an elementary chain, with its elementary embeddings. -/
lemma chain (f : ∀ k, G k ↪ₑ[L] G (k+1)) :
    ∃ (U : Type w) (_ : L.Structure U) (g : ∀ k, G k ↪ₑ[L] U),
      (∀ k x, g (k+1) (f k x) = g k x) ∧ ∀ y, ∃ k x, g k x = y := by
  let F := DirectedSystem.natLERec fun k => (f k).toEmbedding
  have succ (i j) (h : i ≤ j) (x : G i) : F i (j+1) (h.trans j.le_succ) x = f j (F i j h x) := by
    simp only [F, DirectedSystem.coe_natLERec]
    exact Nat.leRecOn_succ h x
  have same (i) (x : G i) : F i i le_rfl x = x := by
    simp only [F, DirectedSystem.coe_natLERec]
    exact Nat.leRecOn_self x
  have el (i j : ℕ) (h : i ≤ j) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → G i) :
      φ.Realize (F i j h ∘ x) ↔ φ.Realize x := by
    induction j, h using Nat.le_induction with
    | base => rw [show F i i le_rfl ∘ x = x from funext fun k => same i _]
    | succ j h ih =>
      rw [show F i (j+1) (h.trans j.le_succ) ∘ x = f j ∘ F i j h ∘ x from
        funext fun k => succ i j h _, (f j).map_formula, ih]
  refine ⟨Language.DirectLimit G F,inferInstance,fun k => ⟨DirectLimit.of L ℕ G F k,fun n φ x =>
    union_elementary F el k φ x⟩,fun k x => ?_,DirectLimit.exists_of⟩
  have : f k x = F k (k+1) k.le_succ x := by rw [succ k k le_rfl, same]
  change DirectLimit.of L ℕ G F (k+1) (f k x) = DirectLimit.of L ℕ G F k x
  rw [this]; exact DirectLimit.of_f
end Chain
end Arche.Lessons.TypesOfModels.Shared
