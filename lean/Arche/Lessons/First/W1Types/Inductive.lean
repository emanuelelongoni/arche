import Arche.Lessons.First.W1Types.Paths

/-!
# Constructors are different, and lists that know their length

Certificates for `logic.typed.disjoint.proof`, `x.logic.typed.two.solution` and
`logic.typed.eg-lists`. The types are Lean's dependent types. The type of equations is the
inductive type `Id` of `Paths.lean` with the one constructor `refl`, in the types of data and not in `Prop`, and the
functions are defined by the rules (recursors) of the inductive types. "A type has an element" is
`Nonempty`. No axiom is used.
-/

noncomputable section

namespace Arche.Lessons.First.W1Types.Inductive
open Paths (Id refl J transport inv)

universe u v w w'

/-- `f(a) = f(b)` from `a = b` -/
def ap {A : Type u} {B : Type v} (f : A → B) {a b : A} (p : Id a b) : Id (f a) (f b) :=
  J (C := fun x y _ => Id (f x) (f y)) (fun x => refl (f x)) p

/-- The type `𝟐` -/
inductive Two : Type
  | tt | ff

/-- The type `𝟑` -/
inductive Three : Type
  | one | two | three

/-- The type `A + B` -/
inductive Plus (A : Type u) (B : Type v) : Type (max u v)
  | inl (a : A) | inr (b : B)

/-- The type `N` -/
inductive N : Type
  | zero | s (n : N)

/-! ### `logic.typed.disjoint.proof` -/

section Disjoint

/-- A universe that contains `⊥` and `𝟏`: a type `U` with a type `El a` for each `a : U`, where one
element stands for `⊥` and one for `𝟏`. -/
structure Universe (U : Type u) (El : U → Type v) where
  /-- the element that stands for `⊥` -/
  bot : U
  /-- the element that stands for `𝟏` -/
  one : U
  /-- from an element of this `⊥` everything follows -/
  abort : El bot → Empty
  /-- the element of `𝟏` -/
  star : El one

variable {U : Type u} {El : U → Type v} (𝒰 : Universe U El)

/-- Step 1. `F(tt) ≡ 𝟏`, `F(ff) ≡ ⊥`, and `p_* ⋆ : ⊥`. -/
def tt_ne_ff (p : Id Two.tt Two.ff) : Empty :=
  let F : Two → U := Two.rec 𝒰.one 𝒰.bot
  𝒰.abort (transport (fun t => El (F t)) p 𝒰.star)

/-- Step 2. `F(0) ≡ 𝟏` and `F(s n) ≡ ⊥`. -/
def zero_ne_succ (n : N) (p : Id N.zero (N.s n)) : Empty :=
  let F : N → U := N.rec 𝒰.one fun _ _ => 𝒰.bot
  𝒰.abort (transport (fun t => El (F t)) p 𝒰.star)

/-- Step 3. `F(inl a) ≡ 𝟏` and `F(inr b) ≡ ⊥`. -/
def inl_ne_inr {A : Type w} {B : Type w'} (a : A) (b : B)
    (p : Id (Plus.inl a : Plus A B) (Plus.inr b)) : Empty :=
  let F : Plus A B → U := Plus.rec (fun _ => 𝒰.one) fun _ => 𝒰.bot
  𝒰.abort (transport (fun t => El (F t)) p 𝒰.star)

/-- `P(0) ≡ 0` and `P(s n) ≡ n` -/
def pred : N → N := N.rec .zero fun n _ => n

/-- Step 4. Transport in the types `D(x) = (m = P(x))`. No universe occurs. -/
def succ_injective {m n : N} (p : Id (N.s m) (N.s n)) : Id m n :=
  transport (fun x => Id m (pred x)) p (refl m)

/-- **logic.typed.disjoint.proof.** Let `U` be a universe that contains `⊥` and `𝟏`. Then the types
in (a), (b), (c) and (d) have elements. -/
theorem disjoint (𝒰 : Universe U El) :
    Nonempty (Id Two.tt Two.ff → Empty) ∧
    Nonempty (∀ n : N, Id N.zero (N.s n) → Empty) ∧
    (∀ (A : Type w) (B : Type w'),
      Nonempty (∀ (a : A) (b : B), Id (Plus.inl a : Plus A B) (Plus.inr b) → Empty)) ∧
    Nonempty (∀ m n : N, Id (N.s m) (N.s n) → Id m n) :=
  ⟨⟨tt_ne_ff 𝒰⟩, ⟨zero_ne_succ 𝒰⟩, fun _ _ => ⟨inl_ne_inr 𝒰⟩, ⟨fun _ _ => succ_injective⟩⟩

/-- Lean's type of all small types is such a universe. -/
def small : Universe Type fun A => A := ⟨Empty, Unit, fun z => z, ()⟩

end Disjoint

/-! ### `x.logic.typed.two.solution` -/

section TwoValues

/-- Step 1, part (a): `inl refl` for `tt` and `inr refl` for `ff` -/
def cases (b : Two) : Plus (Id b Two.tt) (Id b Two.ff) :=
  Two.rec (motive := fun b => Plus (Id b Two.tt) (Id b Two.ff)) (.inl (refl _)) (.inr (refl _)) b

/-- Equals are replaced by equals: if `f(tt) = c` and `f(ff) = d`, then `f` may be replaced by the
function `g` with the values `c` and `d` in the claim. -/
def replace (f : Two → Two) {c d : Two} (p : Id (f .tt) c) (q : Id (f .ff) d)
    (h : ∀ b, Id (Two.rec c d (Two.rec c d (Two.rec c d b : Two) : Two) : Two)
      (Two.rec c d b : Two)) (b : Two) : Id (f (f (f b))) (f b) :=
  -- `f` and `g` have equal values
  let e : ∀ b, Id (Two.rec c d b) (f b) := Two.rec (inv p) (inv q)
  let g : Two → Two := Two.rec c d
  let h1 : Id (g (g (f b))) (f b) := transport (fun x => Id (g (g x)) x) (e b) (h b)
  let h2 : Id (g (f (f b))) (f b) := transport (fun x => Id (g x) (f b)) (e (f b)) h1
  transport (fun x => Id x (f b)) (e (f (f b))) h2

/-- Step 2, part (b): the four cases for `f(tt)` and `f(ff)`, by part (a) -/
def three_is_one (f : Two → Two) (b : Two) : Id (f (f (f b))) (f b) :=
  match cases (f .tt), cases (f .ff) with
  | .inl p, .inl q => replace f p q (Two.rec (refl _) (refl _)) b
  | .inl p, .inr q => replace f p q (Two.rec (refl _) (refl _)) b
  | .inr p, .inl q => replace f p q (Two.rec (refl _) (refl _)) b
  | .inr p, .inr q => replace f p q (Two.rec (refl _) (refl _)) b

/-- The function in (c): the first constructor goes to the second, the second to the third and the
third to the first. -/
def turn : Three → Three := Three.rec .two .three .one

/-- The first two constructors of `𝟑` are different, as in `logic.typed.disjoint`. -/
def two_ne_one (p : Id Three.two Three.one) : Empty :=
  let F : Three → Type := Three.rec Empty Unit Empty
  transport F p ()

/-- **x.logic.typed.two.solution.** (a) The type has the element given by cases. (b) `f(f(f b)) =
f b` for all `f : 𝟐 → 𝟐` and `b : 𝟐`. (c) The answer is no: the function `turn` applied three times
gives each element back, but applied once it does not: `turn (turn (turn one))` is different from
`turn one`. So the claim for `𝟑` leads to an element of `⊥`. -/
theorem two_solution :
    (∃ h : ∀ b : Two, Plus (Id b Two.tt) (Id b Two.ff),
      h .tt = .inl (refl _) ∧ h .ff = .inr (refl _)) ∧
    Nonempty (∀ (f : Two → Two) (b : Two), Id (f (f (f b))) (f b)) ∧
    (Nonempty (∀ b, Id (turn (turn (turn b))) b) ∧
      Nonempty (Id (turn (turn (turn .one))) (turn .one) → Empty) ∧
      Nonempty ((∀ (f : Three → Three) (b : Three), Id (f (f (f b))) (f b)) → Empty)) := by
  have c : Id (turn (turn (turn .one))) (turn .one) → Empty := fun p => two_ne_one (inv p)
  exact ⟨⟨cases, rfl, rfl⟩, ⟨three_is_one⟩, ⟨Three.rec (refl _) (refl _) (refl _)⟩, ⟨c⟩,
    ⟨fun h => c (h turn .one)⟩⟩

end TwoValues

/-! ### `logic.typed.eg-lists` -/

section Lists
variable (A : Type u)

/-- `V(0) ≡ 𝟏` and `V(s n) ≡ A × V(n)`, by recursion with values in the universe -/
def V : N → Type u := N.rec PUnit fun _ X => A × X

/-- `m + n`, by recursion on `n` -/
def add (m : N) : N → N := N.rec m fun _ k => .s k

variable {A}

/-- The first element, `λ n. λ v. π₁ v` -/
def first : ∀ n : N, V A (.s n) → A := fun _ v => v.1

/-- `L_n(v)`: the list `v` followed by the list `u` -/
def join {m : N} (u : V A m) : ∀ n : N, V A n → V A (add m n) :=
  N.rec (fun _ => u) fun _ L v => (v.1, L v.2)

/-- The elements of a list with known length, as an ordinary list -/
def toList : ∀ n : N, V A n → List A := N.rec (fun _ => []) fun _ L v => v.1 :: L v.2

/-- `0 + n = n`, the term of `logic.lambda.eg-dependent-types` -/
def zeroAdd : ∀ n : N, Id (add .zero n) n := N.rec (refl _) fun _ p => ap N.s p

/-- Transport along `ap_s p` leaves the first element as it is. -/
def transport_cons {k n : N} (p : Id k n) (a : A) (w : V A k) :
    Id (transport (V A) (ap N.s p) ((a, w) : V A (.s k))) ((a, transport (V A) p w) : V A (.s n)) :=
  J (C := fun k n p => ∀ w : V A k, Id (transport (V A) (ap N.s p) ((a, w) : V A (.s k)))
    ((a, transport (V A) p w) : V A (.s n))) (fun _ _ => refl _) p w

/-- The empty list joined to `v` is `v`, after the transport along `0 + n = n`. -/
def join_empty (e : V A .zero) : ∀ (n : N) (v : V A n),
    Id (transport (V A) (zeroAdd n) (join e n v)) v :=
  N.rec (fun _ => refl _) fun n ih v =>
    transport (fun w => Id (transport (V A) (zeroAdd (.s n)) (join e (.s n) v))
      ((v.1, w) : V A (.s n))) (ih v.2) (transport_cons (zeroAdd n) v.1 (join e n v.2))

theorem toList_join {m : N} (u : V A m) (n : N) : ∀ v : V A n,
    toList _ (join u n v) = toList n v ++ toList m u := by
  induction n with
  | zero => exact fun _ => rfl
  | s n ih => exact fun v => congrArg (v.1 :: ·) (ih v.2)

/-- **logic.typed.eg-lists.** The types `V(n)` have the two computation rules, and an element of
`V(3)` is `(a₁, (a₂, (a₃, ⋆)))`. The first element is a function on `V(s n)` for every `n`, while
there is no function that gives an element of `A` for each type `A` and each ordinary list over
`A`. Joining has the two computation rules, where the second line has the right type because
`V(m + s n) ≡ A × V(m + n)`, and `L_n(v)` consists of the elements of `v` followed by those of `u`.
There are proofs `p : 0 + n = n` with `p_* L_n(v) = v` for the empty list `u`. -/
theorem eg_lists (A : Type u) :
    (V A .zero = PUnit ∧ ∀ n, V A (.s n) = (A × V A n)) ∧
    (∀ v : V A (.s (.s (.s .zero))), ∃ a₁ a₂ a₃ : A, v = (a₁, (a₂, (a₃, PUnit.unit)))) ∧
    ((∀ n (a : A) (v : V A n), first n (a, v) = a) ∧
      ((∀ B : Type u, List B → B) → False)) ∧
    ((∀ m : N, add m .zero = m) ∧ (∀ m n : N, add m (.s n) = .s (add m n)) ∧
      ∀ m n : N, V A (add m (.s n)) = (A × V A (add m n))) ∧
    (∀ (m : N) (u : V A m),
      (∀ v, join u .zero v = u) ∧
      (∀ n (v : V A (.s n)), join u (.s n) v = ((v.1, join u n v.2) : A × V A (add m n))) ∧
      ∀ n (v : V A n), toList _ (join u n v) = toList n v ++ toList m u) ∧
    ∃ p : ∀ n : N, Id (add .zero n) n, Nonempty (∀ (n : N) (v : V A n),
      Id (transport (V A) (p n) (join (m := .zero) PUnit.unit n v)) v) :=
  ⟨⟨rfl, fun _ => rfl⟩, fun v => ⟨v.1, v.2.1, v.2.2.1, rfl⟩,
    ⟨fun _ _ _ => rfl, fun h => (h PEmpty []).elim⟩,
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ u => ⟨fun _ => rfl, fun _ _ => rfl, toList_join u⟩, zeroAdd, ⟨join_empty _⟩⟩

end Lists

end Arche.Lessons.First.W1Types.Inductive
