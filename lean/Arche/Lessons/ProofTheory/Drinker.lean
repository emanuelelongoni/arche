import Arche.Lessons.ProofTheory.Existence
import Arche.Lessons.ProofTheory.Herbrand

/-! `x.logic.proof-theory.drinker.solution`: `∃x ∀y (P(x) → P(y))`. -/
namespace Arche.Lessons.ProofTheory.Drinker

open FirstOrder Intuitionistic Form Herbrand

/-- The only function symbol is the constant `c`. -/
inductive BarFn : ℕ → Type
  | c : BarFn 0

/-- The only relation symbol is `P`, with one argument. -/
inductive BarRel : ℕ → Type
  | P : BarRel 1

/-- The language with `P` and `c`. -/
def Bar : FirstOrder.Language.{0,0} := ⟨BarFn, BarRel⟩

/-- The language with `P`, `c` and the new function symbol `f` with one argument. -/
abbrev BarF : FirstOrder.Language.{0,0} := Extended Bar 1

def cSym : Bar.Constants := BarFn.c
def PSym : Bar.Relations 1 := BarRel.P
def cF : BarF.Constants := Sum.inl cSym
def PF : BarF.Relations 1 := Sum.inl PSym

instance : Nonempty Bar.Constants := ⟨cSym⟩
instance : Nonempty BarF.Constants := ⟨cF⟩

/-- `P(x) → P(y)`, where `y` is the variable `0` and `x` the variable `1`. -/
def body : Form Bar := .imp (.atom PSym fun _ => .var 1) (.atom PSym fun _ => .var 0)

/-- The sentence `∃x ∀y (P(x) → P(y))`. -/
def drinker : Form Bar := .ex (.all body)

/-- `P(x) → P(f(x))`. -/
def bodyF : Form BarF :=
  .imp (.atom PF fun _ => .var 0) (.atom PF fun _ => .func (newF Bar 1) fun _ => .var 0)

/-- The closed term `f(⋯f(c)⋯)` with `n` signs `f`. -/
def iter : ℕ → BarF.Term Empty
  | 0 => cF.term
  | n+1 => .func (newF Bar 1) fun _ => iter n

/-- The instance `P(t) → P(f(t))` for a closed term `t`. -/
abbrev instanceAt (t : BarF.Term Empty) : Form BarF := bodyF.subst (tup fun _ : Fin 1 => t)

lemma drinker_eq : drinker = exs 1 (.all body) := rfl

/-- The inner quantifier of the sentence is replaced by `f`. -/
lemma withF_body : withF 1 body = bodyF := by
  simp only [withF, body, bodyF, Herbrand.map, inst, subst]
  congr 2
  funext _
  change (fTerm Bar 1) = _
  rw [fTerm]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

lemma tv_P (V : Values BarF) (t : BarF.Term Empty) :
    Tv V (.atom PF fun _ => emb t) ↔ V _ PF fun _ => t := by
  constructor
  · rintro ⟨s, hs, h⟩
    rwa [show s = fun _ => t from funext fun i => emb_injective (hs i)] at h
  · exact fun h => ⟨_, fun _ => rfl, h⟩

lemma instanceAt_eq (t : BarF.Term Empty) : instanceAt t =
    .imp (.atom PF fun _ => emb t)
      (.atom PF fun _ => emb (.func (newF Bar 1) fun _ => t)) := rfl

lemma tv_instanceAt (V : Values BarF) (t : BarF.Term Empty) :
    Tv V (instanceAt t) ↔
      ((V _ PF fun _ => t) → V _ PF fun _ => .func (newF Bar 1) fun _ => t) := by
  rw [instanceAt_eq, Tv, tv_P, tv_P]

/-- Step 1: `c` and `f(c)` are enough. -/
theorem two_terms (V : Values BarF) :
    Tv V (disj ([fun _ : Fin 1 => iter 0, fun _ => iter 1].map fun t => bodyF.subst (tup t))) := by
  rw [tv_disj]
  by_cases h : Tv V (instanceAt (iter 0))
  · exact ⟨_, by simp, h⟩
  · -- then `P(f(c))` is false
    refine ⟨instanceAt (iter 1), by simp, ?_⟩
    rw [tv_instanceAt] at h ⊢
    exact fun h1 => (h fun _ => h1).elim

/-- Therefore the sentence is true in all structures. -/
theorem drinker_valid : Valid.{0,0,0} drinker := by
  rw [drinker_eq, function_for_quantifier, withF_body]
  refine (herbrand (k := 1) (A := bodyF) ⟨trivial, trivial⟩ ?_).2 ⟨_, two_terms⟩
  rintro n (⟨_, h⟩ | ⟨_, _, h⟩) <;> exact h ▸ Nat.one_pos

/-- Every closed term is `f(⋯f(c)⋯)`. -/
lemma closed_terms (t : BarF.Term Empty) : ∃ n, t = iter n := by
  induction t with
  | var x => exact x.elim
  | @func l g ts ih =>
    rcases g with g | g
    · cases g
      exact ⟨0, congrArg _ (funext fun i => i.elim0)⟩
    · cases g
      obtain ⟨n, hn⟩ := ih 0
      refine ⟨n+1, congrArg _ (funext fun i => ?_)⟩
      rw [Subsingleton.elim i 0]
      exact hn

lemma iter_ne (n : ℕ) : iter n ≠ iter (n+1) := by
  induction n with
  | zero =>
    intro h
    simp only [iter, FirstOrder.Language.Constants.term] at h
    injection h with h _
    exact absurd h (by omega)
  | succ n ih =>
    intro h
    rw [iter, iter] at h
    injection h with _ _ h
    exact ih (congrFun h 0)

/-- Step 2: one term is not enough. -/
theorem one_term (t : BarF.Term Empty) : ¬ ∀ V : Values BarF, Tv V (instanceAt t) := by
  intro h
  obtain ⟨n, rfl⟩ := closed_terms t
  -- `P(t)` is true and all other atoms, among them `P(f(t))`, are false
  have := (tv_instanceAt _ _).1 (h fun _ _ s => ∀ i, s i = iter n) fun _ => rfl
  exact iter_ne n (this 0).symm

/-- In the language with `P` and `c` the only closed term is `c`. -/
lemma only_term (t : Bar.Term Empty) : t = cSym.term := by
  cases t with
  | var x => exact x.elim
  | func g ts =>
    cases g
    exact congrArg _ (funext fun i => i.elim0)

/-- Two elements, and only `c` has the property `P`. -/
@[reducible] def twoElements : Bar.Structure Bool where
  funMap _ _ := true
  RelMap _ s := ∀ i, s i = true

/-- Step 3: the sentence has no intuitionistic proof in the language with `P` and `c`. -/
theorem not_intuitionistic : ¬ ∅ ⊢ᵢ drinker := by
  intro h
  have closed : drinker.Closed := by
    rintro n (⟨_, h⟩ | ⟨_, h⟩)
    · exact absurd h (by simp [occ])
    · exact absurd h (by simp [occ])
  obtain ⟨t, ht⟩ := Existence.existence.2 (.all body) closed h
  rw [only_term t] at ht
  let _ := twoElements
  have := sound (M := Bool) ht (fun _ => true) (by simp) false fun _ => rfl
  exact Bool.false_ne_true (this 0)

/-- x.logic.proof-theory.drinker.solution, with the truth of the sentence. -/
theorem certificate :
    (drinker = exs 1 (.all body) ∧ withF 1 body = bodyF ∧ Valid.{0,0,0} drinker) ∧
    (∀ V : Values BarF, Tv V
      (disj ([fun _ : Fin 1 => iter 0, fun _ => iter 1].map fun t => bodyF.subst (tup t)))) ∧
    (∀ t : BarF.Term Empty, ¬ ∀ V : Values BarF, Tv V (bodyF.subst (tup fun _ : Fin 1 => t))) ∧
    ¬ ∅ ⊢ᵢ drinker :=
  ⟨⟨rfl, withF_body, drinker_valid⟩, two_terms, one_term, not_intuitionistic⟩

end Arche.Lessons.ProofTheory.Drinker
