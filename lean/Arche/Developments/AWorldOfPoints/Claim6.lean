import Arche.Lessons.First.W1Types.Inductive
import Arche.Lessons.First.W1Types.Trees
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
problem "Three suspicious constructors". In the first two parts the type of an equation, `Id a b`, has
values in `Type` and is used only through its recursor `J`. The third part is about sets, and there
equality is Lean's `=`.
-/

noncomputable section

namespace Arche.Developments.AWorldOfPoints.Claim6
open Arche.Lessons.First.W1Types
open Paths (Id refl inv)
open Inductive (Two Plus ap cases tt_ne_ff small)
open Trees (WithConstructors)

universe u v

/-- `not` exchanges `tt` and `ff`. -/
def not : Two → Two := Two.rec .ff .tt

/-- `b = not b` is impossible: in both cases it is `tt = ff`, or the same turned round. -/
def ne_not : ∀ b : Two, Id b (not b) → Empty :=
  Two.rec (fun p => tt_ne_ff small p) fun p => tt_ne_ff small (inv p)

/-! ### The first constructor -/

section First
variable {D : Type u}

/-- `h = λ x. not ((r x) x)` -/
def opposite (r : D → D → Two) : D → Two := fun x => not (r x x)

/-- `h (c h) = not (h (c h))` -/
def opposite_eq (c : (D → Two) → D) (r : D → D → Two) (e : ∀ f, Id (r (c f)) f) :
    Id (opposite r (c (opposite r))) (not (opposite r (c (opposite r)))) :=
  ap (fun g : D → Two => not (g (c (opposite r)))) (e (opposite r))

/-- The list with the one constructor `c`, which takes an argument `f : D → 2` -/
abbrev deciders : List (Type u → Type u) := [fun D => D → Two]

/-- The definition of `r` by cases: for `c f` take `f`. -/
def body (X : WithConstructors.{u} deciders) :
    ∀ (i : Fin (deciders.{u}).length), deciders.get i X.T → X.T → Two
  | ⟨0, _⟩ => fun f => f

/-- With definitions by cases one has `c` and `r` with `r (c f) = f`. -/
theorem taken_apart (X : WithConstructors.{u} deciders) :
    ∃ (c : (X.T → Two) → X.T) (r : X.T → X.T → Two), Nonempty (∀ f, Id (r (c f)) f) :=
  ⟨X.build ⟨0, by decide⟩, X.byCases (C := fun _ => X.T → Two) (body X),
    ⟨X.compute (C := fun _ => X.T → Two) (body X) ⟨0, by decide⟩⟩⟩

end First

/-! ### The second constructor -/

/-- The type with the constructor `c f` for `f : 2 → D` -/
inductive Pairing : Type
  | c (f : Two → Pairing)

/-! ### The third constructor -/

section Third
variable {D : Type u}

/-- Cantor's theorem, by the argument of the first part -/
theorem cantor (g : D → D → Two) : ¬ Function.Surjective g := fun hg => by
  obtain ⟨x, hx⟩ := hg fun x => not (g x x)
  exact (ne_not (g x x) (by rw [← congrFun hx x]; exact refl _)).elim

open Classical in
/-- `e_s` says yes to `s` and no to every other. -/
def only (s : D → Two) : (D → Two) → Two := fun t => if t = s then .tt else .ff

theorem only_iff (s t : D → Two) : only s t = .tt ↔ t = s := by
  unfold only; split_ifs with h <;> simp [h]

theorem only_injective : Function.Injective (only : (D → Two) → _) := fun s t h =>
  (only_iff t s).1 (h ▸ (only_iff s s).2 rfl)

end Third

/-- The claim `m6`. -/
theorem certificate :
    -- (1) `c f` for `f : D → 2`: with `h x = not ((r x) x)` one gets `h (c h) = not (h (c h))`
    (∀ (D : Type u) (c : (D → Two) → D) (r : D → D → Two), (∀ f, Id (r (c f)) f) →
      ∃ h : D → Two, (h = fun x => not (r x x)) ∧ Nonempty (Id (h (c h)) (not (h (c h))))) ∧
    Nonempty (∀ b, Id b (not b) → Empty) ∧
    (∀ (D : Type u) (c : (D → Two) → D) (r : D → D → Two), (∀ f, Id (r (c f)) f) →
      Nonempty Empty) ∧
    ¬ Nonempty (WithConstructors.{u} deciders) ∧
    -- (2) `c f` for `f : 2 → D`: `D` is empty, and so is each type with this constructor and its rule
    Nonempty (Pairing → Empty) ∧
    (∀ (D : Type u) (c : (Two → D) → D),
      (∀ C : D → Type v, (∀ f, (∀ b, C (f b)) → C (c f)) → ∀ t, Nonempty (C t)) → ¬ Nonempty D) ∧
    -- (3) `c g` for `g : (D → 2) → 2`: Cantor's theorem, the maps `e_s`, and no such set `D`
    (∀ (D : Type u) (g : D → D → Two), ¬ Function.Surjective g) ∧
    (∀ (D : Type u) (c : ((D → Two) → Two) → D), Function.Injective c →
      ∃ e : (D → Two) → (D → Two) → Two, (∀ s t, e s t = .tt ↔ t = s) ∧
        Function.Injective (fun s => c (e s)) ∧
        ∃ g : D → D → Two, (∀ s, g (c (e s)) = s) ∧ Function.Surjective g) ∧
    ∀ D : Type u, ¬ ∃ c : ((D → Two) → Two) → D, Function.Injective c := by
  have one : ∀ (D : Type u) (c : (D → Two) → D) (r : D → D → Two), (∀ f, Id (r (c f)) f) →
      Empty := fun D c r e => ne_not _ (opposite_eq c r e)
  have three : ∀ (D : Type u) (c : ((D → Two) → Two) → D), Function.Injective c →
      ∃ e : (D → Two) → (D → Two) → Two, (∀ s t, e s t = .tt ↔ t = s) ∧
        Function.Injective (fun s => c (e s)) ∧
        ∃ g : D → D → Two, (∀ s, g (c (e s)) = s) ∧ Function.Surjective g := fun D c hc => by
    have hi : Function.Injective fun s => c (only s) := hc.comp only_injective
    have back : ∀ s, Function.extend (fun s => c (only s)) id (fun _ _ => Two.tt) (c (only s)) = s :=
      fun s => hi.extend_apply id _ s
    exact ⟨only, only_iff, hi, _, back, fun s => ⟨_, back s⟩⟩
  refine ⟨fun D c r e => ⟨opposite r, rfl, ⟨opposite_eq c r e⟩⟩, ⟨ne_not⟩,
    fun D c r e => ⟨one D c r e⟩, ?_, ⟨Pairing.rec fun _ h => h .tt⟩, fun D c rule ⟨t⟩ => ?_,
    fun _ => cantor, three, fun D ⟨c, hc⟩ => ?_⟩
  · rintro ⟨X⟩
    obtain ⟨c, r, ⟨e⟩⟩ := taken_apart X
    exact (one _ c r e).elim
  · obtain ⟨h⟩ := rule (fun _ => PEmpty) (fun _ h => h .tt) t
    exact h.elim
  · obtain ⟨_, _, _, g, _, hg⟩ := three D c hc
    exact cantor g hg

end Arche.Developments.AWorldOfPoints.Claim6
