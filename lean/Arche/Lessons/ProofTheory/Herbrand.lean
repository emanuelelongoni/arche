import Arche.Lessons.ProofTheory.Intuitionistic
import Arche.Lessons.TruthInStructures.Compactness

/-! `logic.proof-theory.herbrand.proof`: Herbrand's theorem and the function for a quantifier. -/
namespace Arche.Lessons.ProofTheory.Herbrand

open FirstOrder Intuitionistic Form
universe u v w
variable {L : FirstOrder.Language.{u,v}} {k : ℕ}

/-! ### The statement -/

/-- A formula without quantifiers. -/
def QF : Form L → Prop
  | .atom _ _ | .bot => True
  | .and A B | .or A B | .imp A B => QF A ∧ QF B
  | .all _ | .ex _ => False

/-- `∃x₁ ⋯ ∃x_k A`: the variables `0, …, k-1` are bound. -/
def exs : ℕ → Form L → Form L
  | 0, A => A
  | k+1, A => exs k (.ex A)

/-- Truth in all structures (never empty) for all values of free variables. -/
def Valid (A : Form L) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M] (v : ℕ → M), A.Holds v

/-- Truth values of the closed atoms. -/
abbrev Values (L : FirstOrder.Language.{u,v}) := ∀ n : ℕ, L.Relations n → (Fin n → L.Term Empty) → Prop

/-- The truth value of a combination of closed atoms. (Other atoms and quantifiers count as false; they
do not occur below.) -/
def Tv (V : Values L) : Form L → Prop
  | .atom R ts => ∃ s, (∀ i, emb (s i) = ts i) ∧ V _ R s
  | .bot => False
  | .and A B => Tv V A ∧ Tv V B
  | .or A B => Tv V A ∨ Tv V B
  | .imp A B => Tv V A → Tv V B
  | .all _ | .ex _ => False

/-- Insert the closed terms `t` for the variables `0, …, k-1`. -/
def tup (t : Fin k → L.Term Empty) (n : ℕ) : L.Term ℕ :=
  if h : n < k then emb (t ⟨n, h⟩) else .var n

/-- `A₁ ∨ ⋯ ∨ A_m`. -/
def disj (l : List (Form L)) : Form L := l.foldr .or .bot

/-! ### Preparations -/

lemma tv_disj (V : Values L) (l : List (Form L)) : Tv V (disj l) ↔ ∃ A ∈ l, Tv V A := by
  induction l with
  | nil => simp [disj, Tv]
  | cons A l ih =>
    change Tv V A ∨ Tv V (disj l) ↔ _
    simp [ih]

/-- Put the tuple `a` in front of the sequence `v`. -/
def pre {M : Type*} (a : Fin k → M) (v : ℕ → M) (n : ℕ) : M :=
  if h : n < k then a ⟨n, h⟩ else v (n - k)

lemma pre_cons {M : Type*} (m : M) (a : Fin k → M) (v : ℕ → M) :
    pre (Fin.cons m a : Fin (k+1) → M) v = scons m (pre a v) := by
  funext n
  cases n with
  | zero => simp [pre]
  | succ n =>
    by_cases h : n < k
    · simp only [pre, Nat.add_lt_add_iff_right, h, ↓reduceDIte, scons_succ]
      exact Fin.cons_succ (α := fun _ => M) m a ⟨n, h⟩
    · simp [pre, h]

lemma holds_exs {M : Type*} [L.Structure M] (A : Form L) (v : ℕ → M) :
    (exs k A).Holds v ↔ ∃ a : Fin k → M, A.Holds (pre a v) := by
  induction k generalizing A with
  | zero =>
    have (a : Fin 0 → M) : pre a v = v := by funext n; simp [pre]
    simp [exs, this]
  | succ k ih =>
    rw [exs, ih]
    constructor
    · rintro ⟨a, m, h⟩
      exact ⟨Fin.cons m a, by rwa [pre_cons]⟩
    · rintro ⟨a, h⟩
      refine ⟨Fin.tail a, a 0, ?_⟩
      rwa [← pre_cons, Fin.cons_self_tail]

lemma emb_injective : Function.Injective (emb : L.Term Empty → L.Term ℕ) := by
  intro s t h
  induction s generalizing t with
  | var m => exact m.elim
  | func f ts ih =>
    cases t with
    | var m => exact m.elim
    | func g us =>
      simp only [emb, FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.func.injEq] at h
      obtain ⟨rfl, h, hu⟩ := h
      obtain rfl := eq_of_heq h
      congr 1
      funext i
      exact ih i (congrFun (eq_of_heq hu) i)

/-- The truth values of the closed atoms in a structure. -/
def valuesOf (M : Type*) [L.Structure M] : Values L :=
  fun _ R s => FirstOrder.Language.Structure.RelMap R fun i => (s i).realize (Empty.elim : Empty → M)

lemma realize_emb {M : Type*} [L.Structure M] (t : L.Term Empty) (v : ℕ → M) :
    (emb t).realize v = t.realize (Empty.elim : Empty → M) := by
  rw [emb, FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext x
  exact x.elim

/-- In a structure the closed atoms decide the closed formulas without quantifiers. -/
lemma tv_valuesOf {M : Type*} [L.Structure M] {A : Form L} (hA : QF A) (σ : ℕ → L.Term Empty) :
    Tv (valuesOf M) (A.subst fun n => emb (σ n)) ↔
      A.Holds fun n => (σ n).realize (Empty.elim : Empty → M) := by
  induction A with
  | atom R ts =>
    have e (i) : emb ((ts i).subst σ) = (ts i).subst fun n => emb (σ n) := by
      induction ts i with
      | var n => rfl
      | func f ts ih =>
        simp only [emb, FirstOrder.Language.Term.subst, FirstOrder.Language.Term.relabel] at ih ⊢
        simp only [ih]
    have r (i) : ((ts i).subst σ).realize (Empty.elim : Empty → M) =
        (ts i).realize fun n => (σ n).realize Empty.elim := FirstOrder.Language.Term.realize_subst
    simp only [subst, Tv, Holds, valuesOf]
    constructor
    · rintro ⟨s, hs, h⟩
      have : s = fun i => (ts i).subst σ := funext fun i => emb_injective ((hs i).trans (e i).symm)
      subst this
      simpa only [r] using h
    · intro h
      exact ⟨_, e, by simpa only [r] using h⟩
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb =>
    simp only [subst, Tv, Holds, ha hA.1, hb hA.2]
  | all A | ex A => exact hA.elim

/-- The structure on the closed terms in which each closed term denotes itself and the closed atoms
have given truth values. -/
@[reducible] def termStructure (V : Values L) : L.Structure (L.Term Empty) where
  funMap f ts := .func f ts
  RelMap R ts := V _ R ts

lemma realize_self (V : Values L) (t : L.Term Empty) :
    @FirstOrder.Language.Term.realize L _ (termStructure V) _ Empty.elim t = t := by
  let _ := termStructure V
  induction t with
  | var m => exact m.elim
  | func f ts ih =>
    rw [FirstOrder.Language.Term.realize_func]
    exact congrArg (FirstOrder.Language.Term.func f) (funext ih)

lemma valuesOf_termStructure (V : Values L) :
    @valuesOf L _ (termStructure V) = V := by
  let _ := termStructure V
  funext n R s
  exact congrArg (V n R) (funext fun i => realize_self V (s i))

/-- The formula in Mathlib's syntax, for formulas without quantifiers. -/
def toMathlib : Form L → L.Formula ℕ
  | .atom R ts => R.formula ts
  | .and A B => toMathlib A ⊓ toMathlib B
  | .or A B => toMathlib A ⊔ toMathlib B
  | .imp A B => FirstOrder.Language.BoundedFormula.imp (toMathlib A) (toMathlib B)
  | .bot | .all _ | .ex _ => ⊥

lemma realize_toMathlib {M : Type*} [L.Structure M] {A : Form L} (hA : QF A) (v : ℕ → M) :
    (toMathlib A).Realize v ↔ A.Holds v := by
  induction A with
  | atom R ts => exact FirstOrder.Language.Formula.realize_rel
  | bot => exact Iff.rfl
  | and A B ha hb =>
    simp only [toMathlib, FirstOrder.Language.Formula.realize_inf, Holds, ha hA.1, hb hA.2]
  | or A B ha hb =>
    simp only [toMathlib, FirstOrder.Language.Formula.realize_sup, Holds, ha hA.1, hb hA.2]
  | imp A B ha hb =>
    simp only [toMathlib, FirstOrder.Language.Formula.realize_imp, Holds, ha hA.1, hb hA.2]
  | all A | ex A => exact hA.elim

/-- The closed terms `t`, continued by a constant. -/
def fill (c : L.Constants) (t : Fin k → L.Term Empty) : ℕ → L.Term Empty :=
  pre t fun _ => c.term

lemma subst_tup {A : Form L} (hk : ∀ n, A.Free n → n < k) (c : L.Constants)
    (t : Fin k → L.Term Empty) : A.subst (tup t) = A.subst fun n => emb (fill c t n) :=
  subst_congr A fun n hn => by simp only [tup, fill, pre, hk n hn, ↓reduceDIte]

lemma holds_congr {M : Type*} [L.Structure M] {A : Form L} {v v' : ℕ → M}
    (h : ∀ n, A.Free n → v n = v' n) : A.Holds v ↔ A.Holds v' := by
  have term : ∀ {v v' : ℕ → M} (t : L.Term ℕ), (∀ n, occ n t → v n = v' n) →
      t.realize v = t.realize v' := by
    intro v v' t h
    induction t with
    | var n => exact h n rfl
    | func f ts ih =>
      simp only [FirstOrder.Language.Term.realize_func]
      congr 1
      funext i
      exact ih i fun n hn => h n ⟨i, hn⟩
  have key : ∀ {v v' : ℕ → M} {A : Form L} (m : M), (∀ n, A.Free (n+1) → v n = v' n) →
      ∀ n, A.Free n → scons m v n = scons m v' n := by
    intro v v' A m h n hn
    cases n with
    | zero => rfl
    | succ n => exact h n hn
  induction A generalizing v v' with
  | atom R ts =>
    simp only [Holds]
    rw [show (fun i => (ts i).realize v) = fun i => (ts i).realize v' from
      funext fun i => term _ fun n hn => h n ⟨i, hn⟩]
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb =>
    have a := ha fun n hn => h n (.inl hn)
    have b := hb fun n hn => h n (.inr hn)
    simp only [Holds, a, b]
  | all A ih => exact forall_congr' fun m => ih (key m h)
  | ex A ih => exact exists_congr fun m => ih (key m h)

/-! ### Part (a) -/

section PartA
variable {A : Form L}

/-- Step 1: if there are such tuples, `∃x A(x)` is true in every structure. -/
theorem examples_valid [Nonempty L.Constants] (hA : QF A) (hk : ∀ n, A.Free n → n < k)
    (T : List (Fin k → L.Term Empty))
    (hT : ∀ V : Values L, Tv V (disj (T.map fun t => A.subst (tup t)))) :
    Valid.{u,v,w} (exs k A) := by
  obtain ⟨c⟩ := ‹Nonempty L.Constants›
  intro M _ _ v
  have := hT (valuesOf M)
  simp only [tv_disj, List.mem_map, exists_exists_and_eq_and] at this
  obtain ⟨t, -, ht⟩ := this
  rw [subst_tup hk c, tv_valuesOf hA] at ht
  rw [holds_exs]
  refine ⟨fun i => (t i).realize Empty.elim, (holds_congr fun n hn => ?_).1 ht⟩
  simp only [fill, pre, hk n hn, ↓reduceDIte]

/-- The sentence `¬A(t)`. -/
def refuted (A : Form L) (c : L.Constants) (t : Fin k → L.Term Empty) : L.Sentence :=
  FirstOrder.Language.Formula.not
    (FirstOrder.Language.BoundedFormula.subst (toMathlib A) (fill c t))

lemma realize_refuted (hA : QF A) (hk : ∀ n, A.Free n → n < k) (c : L.Constants)
    (M : Type*) [L.Structure M] (t : Fin k → L.Term Empty) :
    M ⊨ refuted A c t ↔ ¬ Tv (valuesOf M) (A.subst (tup t)) := by
  rw [subst_tup hk c, tv_valuesOf hA, ← realize_toMathlib hA]
  refine FirstOrder.Language.Formula.realize_not.trans (not_congr ?_)
  refine FirstOrder.Language.BoundedFormula.realize_subst.trans (iff_of_eq ?_)
  unfold FirstOrder.Language.Formula.Realize
  congr 1
  funext n
  congr 1
  funext x
  exact x.elim

/-- Step 2: if there are no such tuples, `∃x A(x)` is false in a structure on the closed terms. -/
theorem no_examples [Nonempty L.Constants] (hA : QF A) (hk : ∀ n, A.Free n → n < k)
    (no : ∀ T : List (Fin k → L.Term Empty),
      ∃ V : Values L, ¬ Tv V (disj (T.map fun t => A.subst (tup t)))) :
    ∃ V : Values L, ∀ v, ¬ @Holds L _ (termStructure V) v (exs k A) := by
  classical
  obtain ⟨c⟩ := ‹Nonempty L.Constants›
  let S : (Fin k → L.Term Empty) → L.Sentence := refuted A c
  -- each finite set of them has a model
  have fin : FirstOrder.Language.Theory.IsFinitelySatisfiable (Set.range S : L.Theory) := by
    intro T0 hT0
    rw [← Set.image_univ, Finset.subset_set_image_iff] at hT0
    obtain ⟨T, -, rfl⟩ := hT0
    obtain ⟨V, hV⟩ := no T.toList
    let _ := termStructure V
    have : Nonempty (L.Term Empty) := ⟨c.term⟩
    have : (L.Term Empty) ⊨ ((T.image S : Finset L.Sentence) : L.Theory) := by
      refine ⟨fun s hs => ?_⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
      rw [realize_refuted hA hk, valuesOf_termStructure]
      intro h
      exact hV ((tv_disj _ _).2 ⟨_, List.mem_map.2 ⟨t, Finset.mem_toList.2 ht, rfl⟩, h⟩)
    exact FirstOrder.Language.Theory.Model.isSatisfiable (L.Term Empty)
  -- a common model
  obtain ⟨N⟩ := TruthInStructures.Compactness.compact fin
  refine ⟨valuesOf N, fun v => ?_⟩
  let _ := termStructure (valuesOf (L := L) N)
  rw [holds_exs (L := L) (M := L.Term Empty)]
  rintro ⟨t, ht⟩
  have false_t := (realize_refuted hA hk c N t).1 (N.is_model.realize_of_mem _ ⟨t, rfl⟩)
  rw [← valuesOf_termStructure (valuesOf N), subst_tup hk c, tv_valuesOf hA] at false_t
  refine false_t ((holds_congr fun n hn => ?_).1 ht)
  rw [realize_self]
  simp only [fill, pre, hk n hn, ↓reduceDIte]

/-- logic.proof-theory.herbrand.proof, part (a). -/
theorem herbrand [Nonempty L.Constants] (hA : QF A) (hk : ∀ n, A.Free n → n < k) :
    Valid.{u,v,u} (exs k A) ↔ ∃ T : List (Fin k → L.Term Empty),
      ∀ V : Values L, Tv V (disj (T.map fun t => A.subst (tup t))) := by
  refine ⟨fun h => ?_, fun ⟨T, hT⟩ => examples_valid hA hk T hT⟩
  by_contra no
  push Not at no
  obtain ⟨V, hV⟩ := no_examples hA hk no
  obtain ⟨c⟩ := ‹Nonempty L.Constants›
  let _ := termStructure V
  have : Nonempty (L.Term Empty) := ⟨c.term⟩
  exact hV (fun _ => c.term) (h (L.Term Empty) _)

end PartA

/-! ### Part (b) -/

/-- One function symbol with `k` arguments. -/
inductive NewFn (k : ℕ) : ℕ → Type
  | f : NewFn k k

/-- The language with a new function symbol `f`. -/
abbrev Extended (L : FirstOrder.Language.{u,v}) (k : ℕ) : FirstOrder.Language.{u,v} :=
  L.sum (⟨NewFn k, fun _ => Empty⟩ : FirstOrder.Language.{0,0})

/-- A formula as a formula of a larger language. -/
def map {L' : FirstOrder.Language.{u,v}} (φ : L →ᴸ L') : Form L → Form L'
  | .atom R ts => .atom (φ.onRelation R) fun i => φ.onTerm (ts i)
  | .bot => .bot
  | .and A B => .and (map φ A) (map φ B)
  | .or A B => .or (map φ A) (map φ B)
  | .imp A B => .imp (map φ A) (map φ B)
  | .all A => .all (map φ A)
  | .ex A => .ex (map φ A)

lemma holds_map {L' : FirstOrder.Language.{u,v}} (φ : L →ᴸ L') {M : Type*} [L.Structure M] [L'.Structure M]
    [φ.IsExpansionOn M] (A : Form L) (v : ℕ → M) : (map φ A).Holds v ↔ A.Holds v := by
  induction A generalizing v with
  | atom R ts =>
    simp only [map, Holds, FirstOrder.Language.LHom.realize_onTerm]
    exact iff_of_eq (φ.map_onRelation R _)
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [map, Holds, ha, hb]
  | all A ih | ex A ih => simp only [map, Holds, ih]

/-- The new function symbol. -/
def newF (L : FirstOrder.Language.{u,v}) (k : ℕ) : (Extended L k).Functions k := Sum.inr NewFn.f

/-- The term `f(x₁, …, x_k)`. -/
def fTerm (L : FirstOrder.Language.{u,v}) (k : ℕ) : (Extended L k).Term ℕ :=
  .func (newF L k) fun i => .var i

/-- `A(x, f(x))` for a formula `A(x, y)` of the smaller language in which `y` is the variable `0` and
`x` the following ones. -/
def withF (k : ℕ) (A : Form L) : Form (Extended L k) :=
  (map FirstOrder.Language.LHom.sumInl A).inst (fTerm L k)

lemma realize_fTerm {M : Type*} [(Extended L k).Structure M] (a : Fin k → M) (v : ℕ → M) :
    (fTerm L k).realize (pre a v) =
      FirstOrder.Language.Structure.funMap (newF L k) a := by
  rw [fTerm, FirstOrder.Language.Term.realize_func]
  congr 1
  funext i
  simp [pre]

/-- Step 3, logic.proof-theory.herbrand.proof, part (b). It holds for every formula `A`. -/
theorem function_for_quantifier (A : Form L) :
    Valid.{u,v,w} (exs k (.all A)) ↔ Valid.{u,v,w} (exs k (withF k A)) := by
  constructor
  · intro h M _ _ v
    let _ : L.Structure M := (FirstOrder.Language.LHom.sumInl : L →ᴸ Extended L k).reduct M
    obtain ⟨a, ha⟩ := (holds_exs _ _).1 (h M v)
    refine (holds_exs _ _).2 ⟨a, ?_⟩
    rw [withF, holds_inst, holds_map]
    exact ha _
  · intro h M _ _ v
    by_contra no
    rw [holds_exs] at no
    have : ∀ a : Fin k → M, ∃ y, ¬ A.Holds (scons y (pre a v)) := by
      intro a
      by_contra all
      push Not at all
      exact no ⟨a, all⟩
    choose f hf using this
    let _ : (⟨NewFn k, fun _ => Empty⟩ : FirstOrder.Language.{0,0}).Structure M :=
      { funMap := fun g => match g with | .f => f
        RelMap := fun r => r.elim }
    obtain ⟨a, ha⟩ := (holds_exs _ _).1 (h M v)
    rw [withF, holds_inst, holds_map, realize_fTerm] at ha
    exact hf a ha

/-- logic.proof-theory.herbrand.proof, both parts. -/
theorem certificate :
    (∀ (L : FirstOrder.Language.{u,v}) [Nonempty L.Constants] (k : ℕ) (A : Form L), QF A →
      (∀ n, A.Free n → n < k) →
      (Valid.{u,v,u} (exs k A) ↔ ∃ T : List (Fin k → L.Term Empty),
        ∀ V : Values L, Tv V (disj (T.map fun t => A.subst (tup t))))) ∧
    (∀ (L : FirstOrder.Language.{u,v}) (k : ℕ) (A : Form L),
      Valid.{u,v,w} (exs k (.all A)) ↔ Valid.{u,v,w} (exs k (withF k A))) :=
  ⟨fun _ _ _ _ hA hk => herbrand hA hk, fun _ _ A => function_for_quantifier A⟩

end Arche.Lessons.ProofTheory.Herbrand
