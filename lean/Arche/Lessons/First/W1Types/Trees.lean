import Arche.Lessons.First.W1Types.Paths
import Mathlib.Logic.Relation

/-!
# Constructors that are not allowed, and the tree of all trees

Certificates for `logic.typed.false-constructors.witness` and `logic.typed.no-type-of-types.proof`.
The type of equations is `Id`, as in `Paths.lean`.
-/

noncomputable section

namespace Arche.Lessons.First.W1Types.Trees
open Paths (Id refl J transport inv)

universe u v

/-! ### `logic.typed.false-constructors.witness` -/

section Constructors

/-- A type with a given list of constructors. An entry `K` of the list gives for each type `T` the
type `K T` of the arguments of a constructor, so `T` may occur in it in any way. There are functions
defined by cases on the constructors, and they compute on each constructor as they were given. -/
structure WithConstructors (l : List (Type u → Type u)) where
  /-- the new type -/
  T : Type u
  /-- the constructors -/
  build : ∀ i : Fin l.length, l.get i T → T
  /-- a function defined by cases -/
  byCases : ∀ {C : T → Type u}, (∀ i x, C (build i x)) → ∀ t, C t
  /-- its value on a constructor -/
  compute : ∀ {C : T → Type u} (h : ∀ i x, C (build i x)) i x, Id (byCases h (build i x)) (h i x)

/-- For the constructors of `N` there is such a type. So the structure can be realised. -/
def numbers : WithConstructors.{0} [fun _ => Unit, fun T => T] where
  T := Nat
  build := fun i => match i with
    | ⟨0, _⟩ => fun _ => Nat.zero
    | ⟨1, _⟩ => Nat.succ
  byCases := fun h t => match t with
    | .zero => h ⟨0, by decide⟩ ()
    | .succ n => h ⟨1, by decide⟩ n
  compute := fun _ i _ => match i with
    | ⟨0, _⟩ => refl _
    | ⟨1, _⟩ => refl _

/-- `w = λ x. r x x` -/
def selfApply {D : Type u} (r : D → D → Empty) : D → Empty := fun x => r x x

/-- The example: `w (c w) : ⊥`. That `r (c f) = f` is not needed for this. -/
def paradox {D : Type u} (c : (D → Empty) → D) (r : D → D → Empty) : Empty :=
  selfApply r (c (selfApply r))

/-- The list with the one constructor `c`, which takes an argument `f : D → ⊥` -/
abbrev refuters : List (Type u → Type u) := [fun D => D → Empty]

variable (X : WithConstructors.{u} refuters)

/-- The constructor -/
def con (f : X.T → Empty) : X.T := X.build ⟨0, by decide⟩ f

/-- The step of the definition of `r` by cases: for `c f` take `f`. -/
def body : ∀ (i : Fin (refuters.{u}).length), refuters.get i X.T → X.T → Empty
  | ⟨0, _⟩ => fun f => f

/-- `r : D → (D → ⊥)`, defined by cases -/
def ref : X.T → X.T → Empty := X.byCases (C := fun _ => X.T → Empty) (body X)

/-- `r (c f) = f` -/
def ref_con (f : X.T → Empty) : Id (ref X (con X f)) f :=
  X.compute (C := fun _ => X.T → Empty) (body X) ⟨0, by decide⟩ f

/-! What happens when one computes. All abstractions in `w (c w)` can use the same variable `x`, so
terms with one variable are enough. -/

/-- Terms with the variable `x`, `λ x. t`, `f a`, `c f` and `r d` -/
inductive Term : Type
  | x | lam (t : Term) | app (f a : Term) | c (f : Term) | r (d : Term)

/-- `t.insert a` is `t` with `a` inserted for the free `x`. Below `λ x` there is no free `x`. -/
def Term.insert : Term → Term → Term
  | .x, a => a
  | .lam t, _ => .lam t
  | .app f b, a => .app (f.insert a) (b.insert a)
  | .c f, a => .c (f.insert a)
  | .r d, a => .r (d.insert a)

/-- One step of computation at any place: `(λ x. t) a` becomes `t[a/x]`, and `r (c f)` becomes
`f`. -/
inductive Step : Term → Term → Prop
  | beta (t a) : Step (.app (.lam t) a) (t.insert a)
  | rc (f) : Step (.r (.c f)) f
  | lam {t t'} : Step t t' → Step (.lam t) (.lam t')
  | appL {f f'} (a) : Step f f' → Step (.app f a) (.app f' a)
  | appR (f) {a a'} : Step a a' → Step (.app f a) (.app f a')
  | c {f f'} : Step f f' → Step (.c f) (.c f')
  | r {d d'} : Step d d' → Step (.r d) (.r d')

/-- `w = λ x. r x x` -/
abbrev tw : Term := .lam (.app (.r .x) .x)
/-- `w (c w)` -/
abbrev start : Term := .app tw (.c tw)
/-- `r (c w) (c w)` -/
abbrev middle : Term := .app (.r (.c tw)) (.c tw)

lemma tw_normal {t} : ¬ Step tw t := by
  intro h
  cases h with
  | lam h =>
    cases h with
    | appL _ h => cases h with | r h => cases h
    | appR _ h => cases h

lemma ctw_normal {t} : ¬ Step (.c tw) t := by
  intro h
  cases h with | c h => exact tw_normal h

/-- From `w (c w)` there is exactly one step, to `r (c w) (c w)`. -/
lemma step_start (t) : Step start t ↔ t = middle := by
  constructor
  · intro h
    cases h with
    | beta => rfl
    | appL _ h => exact (tw_normal h).elim
    | appR _ h => exact (ctw_normal h).elim
  · rintro rfl; exact .beta _ _

/-- From `r (c w) (c w)` there is exactly one step, to `w (c w)`. -/
lemma step_middle (t) : Step middle t ↔ t = start := by
  constructor
  · intro h
    cases h with
    | appL _ h =>
      cases h with
      | rc => rfl
      | r h => exact (ctw_normal h).elim
    | appR _ h => exact (ctw_normal h).elim
  · rintro rfl; exact .appL _ (.rc _)

/-- The computation never ends: whatever is reached from `w (c w)` allows a further step. -/
lemma never_ends {t} (h : Relation.ReflTransGen Step start t) :
    (t = start ∨ t = middle) ∧ ∃ t', Step t t' := by
  have key : t = start ∨ t = middle := by
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      rcases ih with rfl | rfl
      · exact .inr ((step_start _).1 h)
      · exact .inl ((step_middle _).1 h)
  refine ⟨key, ?_⟩
  rcases key with rfl | rfl
  · exact ⟨_, (step_start _).2 rfl⟩
  · exact ⟨_, (step_middle _).2 rfl⟩

/-- The refuted claim: for every list of constructors, whatever the types of their arguments, there
is a type with these constructors and with functions defined by cases, and `⊥` has no element. -/
def Claim : Prop :=
  ∀ l : List (Type u → Type u), Nonempty (WithConstructors l) ∧ ¬ Nonempty Empty

/-- **logic.typed.false-constructors.witness.** Let `D` be a type with `c : (D → ⊥) → D` and
functions defined by cases on `c`. Then there is `r : D → (D → ⊥)` with `r (c f) = f`. For all `c`
and `r` of these types and `w = λ x. r x x` the term `w (c w)` is an element of `⊥`. So a type with
this constructor leads to an element of `⊥`, and the claim is refuted. The computation of `w (c w)`
goes through `r (c w) (c w)` back to `w (c w)`, there is no other step, and it never ends. -/
theorem false_constructors :
    (∀ X : WithConstructors.{u} refuters,
      ∃ r : X.T → X.T → Empty, Nonempty (∀ f, Id (r (con X f)) f)) ∧
    (∀ (D : Type u) (c : (D → Empty) → D) (r : D → D → Empty),
      ∃ (w : D → Empty) (z : Empty), (w = fun x => r x x) ∧ z = w (c w)) ∧
    Nonempty (WithConstructors.{u} refuters → Empty) ∧
    ¬ Claim.{u} ∧
    ((∀ t, Step start t ↔ t = middle) ∧ (∀ t, Step middle t ↔ t = start) ∧
      ∀ t, Relation.ReflTransGen Step start t → ∃ t', Step t t') := by
  have key : WithConstructors.{u} refuters → Empty := fun X => paradox (con X) (ref X)
  refine ⟨fun X => ⟨ref X, ⟨ref_con X⟩⟩, fun D c r => ⟨selfApply r, paradox c r, rfl, rfl⟩, ⟨key⟩,
    fun h => ?_, step_start, step_middle, fun t h => (never_ends h).2⟩
  obtain ⟨⟨X⟩, no⟩ := h refuters
  exact no ⟨key X⟩

end Constructors

/-! ### `logic.typed.no-type-of-types.proof` -/

section TreeOfTrees

/-- The inductive type `T` of trees over `U`: `node(a, f)` for `a : U` and `f : El(a) → T` -/
inductive Tree {U : Type u} (El : U → Type v) : Type (max u v)
  | node (a : U) (f : El a → Tree El)

variable {U : Type u} {El : U → Type v}

/-- `x ∈ y`: `x` is a branch of `y`. It is defined by `(x ∈ node(a, f)) ≡ Σ e : El(a), f(e) = x`. The
universe that is large enough is `Type (max u v)`. -/
def Mem (x y : Tree El) : Type (max u v) :=
  Tree.rec (motive := fun _ => Type (max u v)) (fun a f _ => Σ e : El a, Id (f e) x) y

/-- Step 1. No tree is one of its own branches, by induction over the trees. -/
def not_mem_self : ∀ y : Tree El, Mem y y → Empty :=
  Tree.rec fun _ _ ih m => transport (fun z => Mem z z → Empty) m.2 (ih m.1) m

/-- Step 2. Every tree is a branch of `R = node(t, i)`. -/
def mem_all {t : U} (i : El t → Tree El) (j : Tree El → El t) (h : ∀ x, Id (i (j x)) x)
    (x : Tree El) : Mem x (.node t i) := ⟨j x, h x⟩

/-- Step 3. `R` is a branch of `R`, and it is not. -/
def contradiction {t : U} (i : El t → Tree El) (j : Tree El → El t) (h : ∀ x, Id (i (j x)) x) :
    Empty := not_mem_self (.node t i) (mem_all i j h _)

/-- "What follows" in the statement. Let `o : U` stand for `U` itself, that is, let there be maps
`e : El(o) → U` and `d : U → El(o)` with `e (d a) = a`. Let `c : U` stand for the type of trees with
labels in `El(o)` and branches `El(e x)`, which `U` contains if it is closed under forming types of
trees. Then `⊥` has an element. -/
def universe_in_itself {o : U} (e : El o → U) (d : U → El o) (ed : ∀ a, Id (e (d a)) a) (c : U)
    (i : El c → Tree fun x : El o => El (e x)) (j : (Tree fun x : El o => El (e x)) → El c)
    (h : ∀ x, Id (i (j x)) x) : Empty :=
  let back : El c → El (e (d c)) := transport El (inv (ed c))
  let there : El (e (d c)) → El c := transport El (ed c)
  let tb : ∀ z, Id (there (back z)) z :=
    J (C := fun _ a p => ∀ z : El a, Id (transport El p (transport El (inv p) z)) z)
      (fun _ _ => refl _) (ed c)
  contradiction (t := d c) (fun z => i (there z)) (fun x => back (j x)) fun x =>
    transport (fun z => Id (i z) x) (inv (tb (j x))) (h x)

/-- **logic.typed.no-type-of-types.proof.** Let `U` be a type with a type `El(a)` for each `a : U`,
in any two universes of Lean, and `T` the inductive type of trees over it. If there are `t : U`,
`i : El(t) → T` and `j : T → El(t)` with `i (j x) = x` for all `x`, then `⊥` has an element. The
second part is the paragraph "What follows": `U` has no element `o` that stands for `U` itself if for
all `a : U` and `b : El(a) → U` it has an element that stands for the type of trees over them. -/
theorem no_type_of_types (U : Type u) (El : U → Type v) :
    (∀ (t : U) (i : El t → Tree El) (j : Tree El → El t), (∀ x, Id (i (j x)) x) →
      Nonempty Empty) ∧
    ((∀ (a : U) (b : El a → U), ∃ (c : U) (i : El c → Tree fun x : El a => El (b x))
        (j : (Tree fun x : El a => El (b x)) → El c), Nonempty (∀ x, Id (i (j x)) x)) →
      ∀ (o : U) (e : El o → U) (d : U → El o), (∀ a, Id (e (d a)) a) → Nonempty Empty) := by
  refine ⟨fun t i j h => ⟨contradiction i j h⟩, fun closed o e d ed => ?_⟩
  obtain ⟨c, i, j, ⟨h⟩⟩ := closed o e
  exact ⟨universe_in_itself e d ed c i j h⟩

end TreeOfTrees

end Arche.Lessons.First.W1Types.Trees
