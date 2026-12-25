import Arche.Lessons.First.W1Types.Inductive
import Arche.Lessons.First.W1Types.OnePoint
import Arche.Lessons.First.W1Types.Trees
import Arche.Lessons.TypesAndTruth.EgDependentTypes
import Arche.Lessons.TypesAndTruth.SetModel
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AWorldOfPoints

/-!
Certificates for the drills of
`library/drills/dev.logic.objects.constructors.a-world-of-points.yaml`.

`Der u` are the rules for dependent types of the certificates of the atoms, for expressions `Tm`; the
type of types belongs to them if `u` holds. So `Der False` are the rules without it. `Full A` says that
the type `A` is a point in the world of points. Where a drill speaks of types and their elements, they
are types of Lean, and `Id a b` is the inductive type of the equation `a = b`.
-/

open Arche.Lessons.TypesAndTruth
open DependentTypes DependentTypes.Tm DependentTypes.Judg
open Arche.Lessons.First.W1Types
open Paths (Id transport inv)
open Inductive (Two Plus)
open OnePoint (Full)
open Trees (WithConstructors)

universe u v

noncomputable section

/-! ### Telling apart -/

/-- The four types of the drill `inhabited`, as expressions -/
def Asked : Fin 4 → Tm
  | 0 => .eq .nat .zero (.succ .zero)
  | 1 => arr .bot (.eq .nat .zero (.succ .zero))
  | 2 => arr (.eq .nat .zero (.succ .zero)) .bot
  | 3 => arr (.eq .nat (.succ .zero) (.succ .zero)) (.eq .nat .zero .zero)

/-- Drill `dev.logic.objects.constructors.a-world-of-points/inhabited`. In the world of points exactly
the types of the options 0, 1 and 3 have an element. The same with sets: let `N` have a single element,
let `0` be an element of it and `s` a map from `N` to `N`. Then `0 = s(0)` holds, there is a map from the
empty set to its proofs and one between the proofs of the two equations of option 3, but none from the
proofs of `0 = s(0)` to the empty set. The maps between two sets with at most one element are as the drill
says: there is none if the first has an element and the second has none, and otherwise exactly one. -/
theorem inhabited :
    (∀ i, Full (Asked i) ↔ i = 0 ∨ i = 1 ∨ i = 3) ∧
    (∀ (N : Type u) [Unique N] (zero : N) (s : N → N),
      Nonempty (PLift (zero = s zero)) ∧ Nonempty (Empty → PLift (zero = s zero)) ∧
      IsEmpty (PLift (zero = s zero) → Empty) ∧
      Nonempty (PLift (s zero = s zero) → PLift (zero = zero))) ∧
    ∀ (X : Type u) (Y : Type v) [Subsingleton X] [Subsingleton Y],
      (IsEmpty (X → Y) ↔ Nonempty X ∧ IsEmpty Y) ∧
      (¬ (Nonempty X ∧ IsEmpty Y) → ∃! _f : X → Y, True) := by
  refine ⟨fun i => ?_, fun N _ zero s => ?_, fun X Y _ _ => ?_⟩
  · fin_cases i <;> simp [Asked, Full, arr, wk, ren]
  · have h : zero = s zero := Subsingleton.elim _ _
    exact ⟨⟨⟨h⟩⟩, ⟨Empty.elim⟩, ⟨fun f => (f ⟨h⟩).elim⟩, ⟨fun _ => ⟨rfl⟩⟩⟩
  · have h : IsEmpty (X → Y) ↔ Nonempty X ∧ IsEmpty Y := by
      rw [isEmpty_fun]
    refine ⟨h, fun n => ?_⟩
    rw [← h, not_isEmpty_iff] at n
    obtain ⟨f⟩ := n
    exact ⟨f, trivial, fun g _ => Subsingleton.elim g f⟩

/-- The four families over `A + B` of the drill `which-family`. The types `𝟏` and `𝟎` are `PUnit` and
`PEmpty`. -/
def Family {A B : Type u} : Fin 4 → Plus A B → Type u
  | 0, .inl _ => PUnit
  | 0, .inr _ => PEmpty
  | 1, .inl _ => PEmpty
  | 1, .inr _ => PUnit
  | 2, .inl _ => PUnit
  | 2, .inr _ => PUnit
  | 3, .inl _ => A
  | 3, .inr _ => B

/-- Whatever `A`, `B`, `a` and `b` are, a function from `F(inr b)` to `F(inl a)` yields an element of the
empty type. -/
def Yields (i : Fin 4) : Prop :=
  ∀ (A B : Type u) (a : A) (b : B),
    Nonempty ((Family i (.inr b : Plus A B) → Family i (.inl a : Plus A B)) → PEmpty.{1})

/-- Drill `dev.logic.objects.constructors.a-world-of-points/which-family`. Only for option 1 does a
function from `F(inr b)` to `F(inl a)` always yield an element of the empty type; there the transport
along `p` carries the element of `𝟏` into `𝟎`. For each of the other three there is such a function for
all `A`, `B`, `a` and `b`, so having one is not impossible. For option 0 `F(inr b)` is empty, for option 2
an element of `𝟏` arrives, and for option 3 the function that always takes the value `a` goes from `B` to
`A`. -/
theorem which_family :
    (∀ i, Yields.{u} i ↔ i = 1) ∧
    (∀ (A B : Type u) (a : A) (b : B) (_p : Id (.inr b : Plus A B) (.inl a)),
      Nonempty PEmpty.{u + 1}) ∧
    (∀ i, i ≠ 1 → ∀ (A B : Type u) (a : A) (b : B),
      Nonempty (Family i (.inr b : Plus A B) → Family i (.inl a : Plus A B))) ∧
    (∀ (A B : Type u) (b : B), IsEmpty (Family 0 (.inr b : Plus A B))) := by
  have others : ∀ i, i ≠ 1 → ∀ (A B : Type u) (a : A) (b : B),
      Nonempty (Family i (.inr b : Plus A B) → Family i (.inl a : Plus A B)) := by
    intro i hi A B a b
    fin_cases i
    · exact ⟨fun z => PEmpty.elim z⟩
    · exact (hi rfl).elim
    · exact ⟨fun _ => PUnit.unit⟩
    · exact ⟨fun _ => a⟩
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, fun A B a b p => ?_, others, fun A B b => ?_⟩
  · by_contra hi
    obtain ⟨f⟩ := others i hi PUnit PUnit .unit .unit
    obtain ⟨g⟩ := h PUnit PUnit .unit .unit
    exact (g f).elim
  · rintro rfl A B a b
    exact ⟨fun f => PEmpty.elim (f PUnit.unit)⟩
  · exact ⟨PEmpty.elim (transport (Family 1) p PUnit.unit)⟩
  · exact ⟨fun z => PEmpty.elim z⟩

/-- `P = λ n. rec(0, (n, u) ↦ n, n)`, the number before -/
abbrev before : Tm := .lam .nat (.recN .zero (.var 1) (.var 0))

/-- `P(s n) ≡ n`, without a type of types -/
theorem before_succ {w : Prop} {Γ : Ctx} {n : Tm} (hn : Der w (tm Γ n .nat)) :
    Der w (tm Γ before (arr .nat .nat)) ∧ Der w (tmEq Γ (.app before (.succ n)) n .nat) := by
  have c := ofCtx hn
  have c1 := Der.cons c (.nat c)
  have c2 := Der.cons c1 (.nat c1)
  have body : Der w (tm (.nat :: Γ) (.recN .zero (.var 1) (.var 0)) .nat) :=
    .recN (C := .nat) (.nat c2) (.zero c1) (.var (.cons c2 (.nat c2)) (.succ .zero)) (.var c1 .zero)
  exact ⟨.lam (.nat c) body, .tmTrans (.beta (B := .nat) (.nat c) body (.succ hn))
    (.recSucc (C := .nat) (.nat c1) (.zero c) (.var c2 (.succ .zero)) hn)⟩

/-- `λ m. λ n. λ q. ap_P(q)` -/
abbrev cancel : Tm :=
  .lam .nat (.lam .nat (.lam (.eq .nat (.succ (.var 1)) (.succ (.var 0)))
    (EgDependentTypes.ap before (.succ (.var 2)) (.var 0))))

/-- `cancel` has the type `(s(m) = s(n)) → (m = n)` for all `m` and `n`, without a type of types. -/
theorem cancel_type {w : Prop} : Der w (tm [] cancel
    (.pi .nat (.pi .nat (arr (.eq .nat (.succ (.var 1)) (.succ (.var 0)))
      (.eq .nat (.var 1) (.var 0)))))) := by
  have c1 := Der.cons (Der.nil (u := w)) (.nat .nil)
  have c2 := Der.cons c1 (.nat c1)
  have hq : Der w (ty [.nat, .nat] (.eq .nat (.succ (.var 1)) (.succ (.var 0)))) :=
    .eq (.nat c2) (.succ (.var c2 (.succ .zero))) (.succ (.var c2 .zero))
  have c3 := Der.cons c2 hq
  have hm : Der w (tm _ (.var 2) .nat) := .var c3 (.succ (.succ .zero))
  have hn : Der w (tm _ (.var 1) .nat) := .var c3 (.succ .zero)
  exact .lam (.nat .nil) (.lam (.nat c1) (.lam hq (.conv
    (EgDependentTypes.ap_type (.nat c3) (.nat c3) (before_succ hm).1 (.succ hm) (.succ hn)
      (.var c3 .zero))
    (.eqEq (.tyRefl (.nat c3)) (before_succ hm).2 (before_succ hn).2))))

/-- Drill `dev.logic.objects.constructors.a-world-of-points/needs-universe`. The rules without a type of
types hold in the world of points: what can be proved without assumptions is a point there. Options 1 and
3: `¬(0 = s(0))` and "some two numbers are different" are empty there, so they cannot be proved. Option 0:
`0 = s(0)` is a point there, and yet it cannot be proved with these rules. Option 2: `¬(0 = s(0))` has a
proof as soon as there is a type of types, and it is true of the natural numbers. Option 4:
`(s(m) = s(n)) → (m = n)` can be proved for all `m` and `n` without a type of types. -/
theorem needs_universe :
    (∀ t A, Der False (tm [] t A) → Full A) ∧
    (¬ Full (arr OnePoint.zeroOne .bot) ∧ ¬ ∃ t, Der False (tm [] t (arr OnePoint.zeroOne .bot))) ∧
    (¬ Full (.sig .nat (.sig .nat (arr (.eq .nat (.var 1) (.var 0)) .bot))) ∧
      ¬ ∃ t, Der False (tm [] t
        (.sig .nat (.sig .nat (arr (.eq .nat (.var 1) (.var 0)) .bot))))) ∧
    (Full OnePoint.zeroOne ∧ ¬ ∃ t, Der False (tm [] t OnePoint.zeroOne)) ∧
    ((∃ t, Der True (tm [] t (arr OnePoint.zeroOne .bot))) ∧ ¬ (0 : ℕ) = Nat.succ 0) ∧
    ∃ t, Der False (tm [] t (.pi .nat (.pi .nat (arr (.eq .nat (.succ (.var 1)) (.succ (.var 0)))
      (.eq .nat (.var 1) (.var 0)))))) := by
  obtain ⟨h1, h2, h3⟩ := OnePoint.one_point
  refine ⟨fun t A h => h2 [] t A h fun _ h => absurd h List.not_mem_nil,
    ⟨OnePoint.value_of_the_type, h1⟩, ⟨fun h => h.2.2 trivial, h3⟩, ⟨trivial, ?_⟩,
    ⟨⟨_, SetModel.der_noZeroOne trivial⟩, Nat.zero_ne_one⟩, cancel, cancel_type⟩
  rintro ⟨t, h⟩
  -- in the model in sets `0` and `s(0)` are different
  have h := SetModel.sound.{0} (W := ∅) False.elim h (fun _ => ∅) trivial
  have e : SetModel.num.{0} 0 = SetModel.num 1 := (SetModel.mem_eqSet.1 h).1
  exact absurd (SetModel.num_injective e) (by decide)

/-! ### Ways of making -/

/-- The trees of the drill `recursion` -/
inductive Tree : Type
  | leaf | fork (l r : Tree)

/-- The function `h`, by recursion: one line for each constructor -/
def h : Tree → ℕ := Tree.rec 1 fun _ _ x y => x + 2 * y

/-- Drill `dev.logic.objects.constructors.a-world-of-points/recursion`. Each function that obeys the two
lines has the values `3`, `7` and `5`. There is exactly one such function, so the two lines give it a value
on every tree. -/
theorem recursion :
    (∀ k : Tree → ℕ, k .leaf = 1 → (∀ l r, k (.fork l r) = k l + 2 * k r) →
      k (.fork .leaf .leaf) = 3 ∧ k (.fork .leaf (.fork .leaf .leaf)) = 7 ∧
        k (.fork (.fork .leaf .leaf) .leaf) = 5) ∧
    ∃! k : Tree → ℕ, k .leaf = 1 ∧ ∀ l r, k (.fork l r) = k l + 2 * k r := by
  refine ⟨fun k h0 h1 => by simp [h0, h1], h, ⟨rfl, fun _ _ => rfl⟩, fun k hk => ?_⟩
  funext t
  induction t with
  | leaf => exact hk.1
  | fork l r hl hr => rw [hk.2, hl, hr]; rfl

/-- The types that can be written down with `N`, `𝟐`, the new type `T` and functions -/
inductive Ty : Type
  | nat | two | new | fn (a b : Ty)

/-- The type is there already: `T` does not occur in it. -/
def Ty.Old : Ty → Prop
  | .nat => True
  | .two => True
  | .new => False
  | .fn a b => a.Old ∧ b.Old

/-- The rule of the drill `which-allowed` for the type of an argument -/
def Ty.Allowed (a : Ty) : Prop := a.Old ∨ a = .new ∨ ∃ K : Ty, K.Old ∧ a = .fn K .new

/-- The types of the arguments of the five constructors -/
def arguments : Fin 5 → List Ty
  | 0 => [.new, .new]
  | 1 => [.fn .new .two]
  | 2 => [.fn .nat .new]
  | 3 => [.fn .nat .two, .new]
  | 4 => [.fn .new .new]

/-- An inductive type with a beginning and the three allowed constructors -/
inductive New : Type
  | start
  | c0 (x y : New)
  | c2 (f : ℕ → New)
  | c3 (f : ℕ → Two) (x : New)

/-- The list of these four constructors -/
abbrev good : List (Type → Type) :=
  [fun _ => Unit, fun T => T × T, fun T => ℕ → T, fun T => (ℕ → Two) × T]

/-- `New` is a type with these constructors and with proofs by cases. -/
def newType : WithConstructors good where
  T := New
  build := fun i => match i with
    | ⟨0, _⟩ => fun _ => .start
    | ⟨1, _⟩ => fun x => .c0 x.1 x.2
    | ⟨2, _⟩ => fun f => .c2 f
    | ⟨3, _⟩ => fun x => .c3 x.1 x.2
  byCases := fun h t => match t with
    | .start => h ⟨0, by decide⟩ ()
    | .c0 x y => h ⟨1, by decide⟩ (x, y)
    | .c2 f => h ⟨2, by decide⟩ f
    | .c3 f x => h ⟨3, by decide⟩ (f, x)
  compute := fun _ i _ => match i with
    | ⟨0, _⟩ => .refl _
    | ⟨1, _⟩ => .refl _
    | ⟨2, _⟩ => .refl _
    | ⟨3, _⟩ => .refl _

/-- If `T` has the constructor `c(f)` for `f : T → K`, and proofs by cases, then each function `g` from `K`
to `K` leaves an element where it is: with `r (c f) = f` and `w = λ x. g (r x x)` this is `w (c w)`. -/
theorem fixed (K : Type → Type) (X : WithConstructors [fun T => T → K T]) (g : K X.T → K X.T) :
    ∃ k, Nonempty (Id (g k) k) := by
  let c : (X.T → K X.T) → X.T := X.build ⟨0, Nat.zero_lt_one⟩
  let body : ∀ (i : Fin [fun T => T → K T].length), [fun T => T → K T].get i X.T → X.T → K X.T :=
    fun i => match i with | ⟨0, _⟩ => fun f => f
  let r : X.T → X.T → K X.T := X.byCases (C := fun _ => X.T → K X.T) body
  let w : X.T → K X.T := fun x => g (r x x)
  have e : Id (r (c w)) w := X.compute (C := fun _ => X.T → K X.T) body ⟨0, Nat.zero_lt_one⟩ w
  exact ⟨r (c w) (c w), ⟨inv (Inductive.ap (fun f : X.T → K X.T => f (c w)) e)⟩⟩

/-- Drill `dev.logic.objects.constructors.a-world-of-points/which-allowed`. By the rule of the drill
exactly the constructors 0, 2 and 3 are allowed. There is a type that has these three, and a beginning,
with proofs by cases. A type with the constructor of option 1 and proofs by cases leads to an element of
the empty type. For the constructor of option 4 proofs by cases alone lead to no contradiction, but every
function from `T` to `T` would have to leave some element where it is, as no function does that goes on by
one in the numbers. -/
theorem which_allowed :
    (∀ i, (∀ a ∈ arguments i, a.Allowed) ↔ i = 0 ∨ i = 2 ∨ i = 3) ∧
    Nonempty (WithConstructors good) ∧
    Nonempty (WithConstructors.{0} [fun T => T → Two] → Empty) ∧
    (∀ (X : WithConstructors.{0} [fun T => T → T]) (g : X.T → X.T), ∃ t, Nonempty (Id (g t) t)) ∧
    Nonempty (WithConstructors.{0} [fun T => T → T]) := by
  refine ⟨fun i => ?_, ⟨newType⟩, ?_, fixed fun T => T, ⟨?_⟩⟩
  · fin_cases i <;> simp [arguments, Ty.Allowed, Ty.Old]
  · refine ⟨fun X => Classical.choice ?_⟩
    obtain ⟨k, ⟨p⟩⟩ := fixed (fun _ => Two) X (Two.rec .ff .tt)
    cases k with
    | tt => exact ⟨Inductive.tt_ne_ff Inductive.small (inv p)⟩
    | ff => exact ⟨Inductive.tt_ne_ff Inductive.small p⟩
  · exact {
      T := Unit
      build := fun _ _ => ()
      byCases := fun h _ => h ⟨0, by decide⟩ fun _ => ()
      compute := fun _ i _ => match i with | ⟨0, _⟩ => .refl _ }

/-- The type with the single constructor `c(x)` for `x : T` -/
inductive Stuck : Type
  | c (x : Stuck)

/-- Drill `dev.logic.objects.constructors.a-world-of-points/no-beginning`. Each type `T` with a function
`c` from `T` to `T` that obeys the rule of the drill has no element: so it has not infinitely many, and
not exactly one. The constructor is allowed by the rule for constructors, there is a type with it, and
the number after a number is made by a constructor of the same form. -/
theorem no_beginning :
    (∀ (T : Type u) (c : T → T),
      (∀ C : T → Type v, (∀ x, C x → C (c x)) → Nonempty (∀ t, C t)) →
        IsEmpty T ∧ ¬ Infinite T ∧ ¬ ∃! _t : T, True) ∧
    (∀ C : Stuck → Type v, (∀ x, C x → C (.c x)) → Nonempty (∀ t, C t)) ∧
    (∀ a ∈ [Ty.new], a.Allowed) ∧
    ∀ C : ℕ → Type v, C 0 → (∀ x, C x → C (Nat.succ x)) → Nonempty (∀ t, C t) := by
  refine ⟨fun T c rule => ?_, fun C h => ⟨Stuck.rec h⟩, by simp [Ty.Allowed],
    fun C h0 h => ⟨Nat.rec h0 h⟩⟩
  obtain ⟨f⟩ := rule (fun _ => PEmpty) fun _ z => z
  have e : IsEmpty T := ⟨fun t => (f t).elim⟩
  exact ⟨e, fun _ => not_isEmpty_of_nonempty T e, fun ⟨t, _⟩ => e.false t⟩

end

end Arche.Drills.Items.AWorldOfPoints
