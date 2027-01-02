import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Checking on generators, and identities on closed subsets

Two proofs that a property passes from generators to the generated subgroup, one by minimality and
one by induction on words, and the proof that a closed subset of an algebraic structure satisfies
every identity of the structure.
-/

namespace Arche.Lessons.GroupProofs.Foundations.GeneratorsAndIdentities

open Subgroup
open scoped Pointwise

section Generators

variable {G : Type*} [Group G]

/-- The generated subgroup is the intersection of the subgroups containing `S`, so it lies in each
of them. -/
theorem closure_le_of_subset {S : Set G} {H : Subgroup G} (h : S ⊆ H) : closure S ≤ H := by
  have def_closure : closure S = sInf {K : Subgroup G | S ⊆ K} := rfl
  rw [def_closure]
  exact sInf_le h

/-- The elements commuting with `x` form a subgroup. -/
def commutingWith (x : G) : Subgroup G where
  carrier := {g | g * x = x * g}
  one_mem' := by change 1 * x = x * 1; rw [one_mul, mul_one]
  mul_mem' := by
    intro g h hg hh
    change g * x = x * g at hg
    change h * x = x * h at hh
    change g * h * x = x * (g * h)
    calc g * h * x = g * (h * x) := mul_assoc _ _ _
      _ = g * (x * h) := by rw [hh]
      _ = g * x * h := (mul_assoc _ _ _).symm
      _ = x * g * h := by rw [hg]
      _ = x * (g * h) := mul_assoc _ _ _
  inv_mem' := by
    intro g hg
    change g * x = x * g at hg
    change g⁻¹ * x = x * g⁻¹
    have h : g⁻¹ * (g * x) * g⁻¹ = g⁻¹ * (x * g) * g⁻¹ := by rw [hg]
    have l : g⁻¹ * (g * x) * g⁻¹ = x * g⁻¹ := by rw [← mul_assoc g⁻¹ g x, inv_mul_cancel, one_mul]
    have r : g⁻¹ * (x * g) * g⁻¹ = g⁻¹ * x := by
      rw [← mul_assoc g⁻¹ x g, mul_assoc (g⁻¹ * x) g g⁻¹, mul_inv_cancel, mul_one]
    rw [l, r] at h
    exact h.symm

/-- `grp.foundations.check-on-generators.proof-minimality`: part 1 is the minimality of the
generated subgroup; for part 2 the elements commuting with `x` form a subgroup containing `S`; part 3
applies part 2 twice. -/
theorem check_on_generators :
    ((∀ (S : Set G) (H : Subgroup G), S ⊆ H → closure S ≤ H) ∧
      (∀ S T : Set G, S ⊆ T → closure S ≤ closure T) ∧
      ∀ S : Set G, closure (closure S : Set G) = closure S) ∧
    (∀ (S : Set G) (x : G), (∀ s ∈ S, x * s = s * x) → ∀ y ∈ closure S, x * y = y * x) ∧
    (∀ S T : Set G, (∀ s ∈ S, ∀ t ∈ T, s * t = t * s) →
      ∀ y ∈ closure S, ∀ z ∈ closure T, y * z = z * y) ∧
    ∀ (S : Set G) (x : G), closure S = ⊤ → (∀ s ∈ S, x * s = s * x) → ∀ y : G, x * y = y * x := by
  have two : ∀ (S : Set G) (x : G), (∀ s ∈ S, x * s = s * x) →
      ∀ y ∈ closure S, x * y = y * x := by
    intro S x h y hy
    have hS : S ⊆ commutingWith x := fun s hs => (h s hs).symm
    have : y ∈ commutingWith x := closure_le_of_subset hS hy
    exact Eq.symm this
  have three : ∀ S T : Set G, (∀ s ∈ S, ∀ t ∈ T, s * t = t * s) →
      ∀ y ∈ closure S, ∀ z ∈ closure T, y * z = z * y := by
    intro S T h y hy
    have hyT : ∀ t ∈ T, y * t = t * y := fun t ht =>
      (two S t (fun s hs => (h s hs t ht).symm) y hy).symm
    exact two T y hyT
  refine ⟨⟨fun S H => closure_le_of_subset, ?_, ?_⟩, two, three, ?_⟩
  · intro S T h
    exact closure_le_of_subset (h.trans subset_closure)
  · intro S
    exact le_antisymm (closure_le_of_subset (Set.Subset.refl _)) subset_closure
  · intro S x hS h y
    refine (three S {x} ?_ y (hS ▸ mem_top y) x (subset_closure rfl)).symm
    intro s hs t ht
    rw [Set.mem_singleton_iff.1 ht]
    exact (h s hs).symm

/-- `grp.foundations.check-on-generators.proof-induct-on-words`: write the element of `⟨S⟩` as the
value of a word in `S` and add the letters one at a time at the right end. -/
theorem commutes_with_closure_by_words (S : Set G) (x : G) (h : ∀ s ∈ S, x * s = s * x) :
    ∀ y ∈ closure S, x * y = y * x := by
  -- a letter `y^ε` with `y ∈ S` and `ε = ±1` commutes with `x`
  have letter : ∀ z : G, z ∈ S ∨ z⁻¹ ∈ S → z * x = x * z := by
    rintro z (hz | hz)
    · exact (h z hz).symm
    · have hc : Commute x z⁻¹ := h _ hz
      exact (Commute.inv_right_iff.1 hc).symm
  have words : ∀ l : List G, (∀ z ∈ l, z ∈ S ∨ z⁻¹ ∈ S) → l.prod * x = x * l.prod := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; rw [List.prod_nil, one_mul, mul_one]
    | append_singleton w z ih =>
      intro hl
      have hw : w.prod * x = x * w.prod := ih fun u hu => hl u (List.mem_append_left _ hu)
      have hz : z * x = x * z := letter z (hl z (by simp))
      rw [List.prod_append, List.prod_singleton]
      calc w.prod * z * x = w.prod * (z * x) := mul_assoc _ _ _
        _ = w.prod * (x * z) := by rw [hz]
        _ = w.prod * x * z := (mul_assoc _ _ _).symm
        _ = x * w.prod * z := by rw [hw]
        _ = x * (w.prod * z) := mul_assoc _ _ _
  intro y hy
  -- every element of `⟨S⟩` is the value of a word in `S`
  have hy' : y ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← closure_toSubmonoid]; exact hy
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy'
  exact (words l hl).symm

end Generators

section Identities

/-- Expressions built from variables in `V` and operation symbols `o : O`, where `o` takes
`arity o` arguments. A nullary, unary or binary symbol has arity 0, 1 or 2. -/
inductive Expr {O : Type*} (arity : O → ℕ) (V : Type*) where
  | var : V → Expr arity V
  | app : (o : O) → (Fin (arity o) → Expr arity V) → Expr arity V

variable {O : Type*} {arity : O → ℕ} {V A : Type*}

/-- The value of an expression in the structure with operations `f`, for given values of the
variables. -/
def Expr.eval (f : (o : O) → (Fin (arity o) → A) → A) (v : V → A) : Expr arity V → A
  | .var x => v x
  | .app o args => f o fun i => (args i).eval f v

/-- `B` is closed under every operation of the structure. -/
def IsClosed (f : (o : O) → (Fin (arity o) → A) → A) (B : Set A) : Prop :=
  ∀ (o : O) (a : Fin (arity o) → A), (∀ i, a i ∈ B) → f o a ∈ B

/-- The restricted operations on a closed subset. -/
def restrict {f : (o : O) → (Fin (arity o) → A) → A} {B : Set A} (hB : IsClosed f B)
    (o : O) (b : Fin (arity o) → B) : B :=
  ⟨f o fun i => b i, hB o _ fun i => (b i).2⟩

/-- The identity `s = t` holds in the structure: both sides agree for all values of the
variables. -/
def Satisfies (f : (o : O) → (Fin (arity o) → A) → A) (s t : Expr arity V) : Prop :=
  ∀ v : V → A, s.eval f v = t.eval f v

/-- On elements of `B` an expression has the same value in `B` as in `A`, one operation at a
time. -/
theorem eval_restrict {f : (o : O) → (Fin (arity o) → A) → A} {B : Set A} (hB : IsClosed f B)
    (v : V → B) (s : Expr arity V) :
    ((s.eval (restrict hB) v : B) : A) = s.eval f fun x => (v x : A) := by
  induction s with
  | var x => rfl
  | app o args ih =>
    change f o (fun i => (((args i).eval (restrict hB) v : B) : A)) = f o _
    exact congrArg (f o) (funext ih)

theorem satisfies_restrict {f : (o : O) → (Fin (arity o) → A) → A} {B : Set A}
    (hB : IsClosed f B) (s t : Expr arity V) (h : Satisfies f s t) :
    Satisfies (restrict hB) s t := by
  intro v
  apply Subtype.ext
  rw [eval_restrict, eval_restrict]
  exact h _

/-- The law `(x y) z = x (y z)` for one binary operation, as a pair of expressions. -/
private def assocLeft : Expr (fun _ : Unit => 2) (Fin 3) :=
  .app () ![.app () ![.var 0, .var 1], .var 2]

private def assocRight : Expr (fun _ : Unit => 2) (Fin 3) :=
  .app () ![.var 0, .app () ![.var 1, .var 2]]

private theorem assoc_restrict (op : A → A → A) (B : Set A)
    (hB : ∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) (h : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : B) :
    op (op a b) c = op a (op b c) := by
  let f : (o : Unit) → (Fin 2 → A) → A := fun _ x => op (x 0) (x 1)
  have hf : IsClosed (arity := fun _ : Unit => 2) f B := fun _ x hx => hB _ (hx 0) _ (hx 1)
  have law : Satisfies f assocLeft assocRight := fun v => h (v 0) (v 1) (v 2)
  exact congrArg Subtype.val (satisfies_restrict hf _ _ law ![a, b, c])

/-- `grp.foundations.closed-subset.proof-restrict-the-equation`: the value of an expression at
elements of `B` is the same in `B` and in `A`, by induction on the expression, so an identity of `A`
holds in `B`. The last two parts are the two particular cases of the proof: a closed subset of a
semigroup is a semigroup, and a closed subset of a monoid that contains the neutral element is a
monoid with the same neutral element. -/
theorem closed_subset_inherits_identities :
    (∀ (O : Type*) (arity : O → ℕ) (V : Type*) (A : Type*)
        (f : (o : O) → (Fin (arity o) → A) → A) (B : Set A) (hB : IsClosed f B)
        (s t : Expr arity V), Satisfies f s t → Satisfies (restrict hB) s t) ∧
    (∀ (A : Type*) (op : A → A → A) (B : Set A) (hB : ∀ a ∈ B, ∀ b ∈ B, op a b ∈ B),
      (∀ a b c, op (op a b) c = op a (op b c)) →
        let opB : B → B → B := fun a b => ⟨op a b, hB a a.2 b b.2⟩
        (∀ a b c, opB (opB a b) c = opB a (opB b c)) ∧
          ∀ (e : A) (he : e ∈ B), (∀ a, op e a = a ∧ op a e = a) →
            ∀ b : B, opB ⟨e, he⟩ b = b ∧ opB b ⟨e, he⟩ = b) := by
  refine ⟨fun O arity V A f B hB s t h => satisfies_restrict hB s t h, ?_⟩
  intro A op B hB h
  refine ⟨fun a b c => Subtype.ext (assoc_restrict op B hB h a b c), ?_⟩
  intro e he hn b
  exact ⟨Subtype.ext (hn b).1, Subtype.ext (hn b).2⟩

end Identities

end Arche.Lessons.GroupProofs.Foundations.GeneratorsAndIdentities
