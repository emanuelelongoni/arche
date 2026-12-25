import Arche.Lessons.First.W2Structures.Signatures

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim2
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures
universe s u v

/-!
Certificate for the claim `m2` of `dev.alg.structures.homomorphisms.which-keys`, stated in the
section "What is a part?". Signatures, algebras, homomorphisms and expressions (terms) are those of
`Arche.Lessons.UniversalAlgebra.Free`, and `IsSub A S` says that the subset `S` is closed under all
operations of `A`.
-/

/-- The signature that keeps only the chosen symbols. -/
def keep (σ : Signature.{s}) (C : Set σ.Sym) : Signature.{s} := ⟨C, fun c => σ.places c.1⟩

/-- The same set with the chosen operations alone. -/
def restrict {σ : Signature.{s}} (C : Set σ.Sym) (A : Alg.{s,u} σ) : Alg.{s,u} (keep σ C) :=
  ⟨A, fun c a => A.op c.1 a⟩

/-- The signature with one further symbol, with `n` places. -/
def more (σ : Signature.{s}) (n : ℕ) : Signature.{s} :=
  ⟨Option σ.Sym, fun | none => n | some c => σ.places c⟩

/-- The same set with one further operation, the value of the expression `t` in `n` variables. -/
def extend {σ : Signature.{s}} {n : ℕ} (t : Term σ (Fin n)) (A : Alg.{s,u} σ) :
    Alg.{s,u} (more σ n) :=
  ⟨A, fun | none => fun a => value a t | some c => A.op c⟩

/-- A subset is a subalgebra exactly when it is closed under every operation. -/
theorem isSub_iff {σ : Signature.{s}} (A : Alg.{s,u} σ) (S : Set A) :
    IsSub A S ↔ ∀ c a, (∀ i, a i ∈ S) → A.op c a ∈ S :=
  ⟨fun ⟨U, hU⟩ => hU ▸ U.closed, fun h => ⟨⟨S, h⟩, rfl⟩⟩

/-- A set that is closed under the operations is closed under every expression in them. -/
theorem value_mem {σ : Signature.{s}} {A : Alg.{s,u} σ} {S : Set A} (hS : IsSub A S) {n : ℕ}
    (a : Fin n → A) (ha : ∀ i, a i ∈ S) (t : Term σ (Fin n)) : value a t ∈ S := by
  induction t with
  | var i => exact ha i
  | app c t ih => exact (isSub_iff A S).1 hS c _ ih

/-- An additive group with its three keys `+`, change of sign and `0`. -/
def addAlg (G : Type u) [AddGroup G] : Alg.{0,u} groupSig where
  carrier := G
  op
  | .mul, a => (a (0 : Fin 2) + a (1 : Fin 2) : G)
  | .inv, a => (-(a (0 : Fin 1)) : G)
  | .one, _ => (0 : G)

/-- The subalgebras of an additive group are the sets that are closed under `+`, change of sign and
`0`. -/
theorem isSub_addAlg {G : Type u} [AddGroup G] (S : Set G) :
    IsSub (addAlg G) S ↔
      (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ x ∈ S, -x ∈ S) ∧ (0 : G) ∈ S := by
  refine (isSub_iff (addAlg G) S).trans ?_
  constructor
  · intro h
    exact ⟨fun x hx y hy => h .mul ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩),
      fun x hx => h .inv (fun _ => x) fun _ => hx, h .one Fin.elim0 fun i => i.elim0⟩
  · rintro ⟨h1, h2, h3⟩ (_ | _ | _) a h
    · exact h1 _ (h (0 : Fin 2)) _ (h (1 : Fin 2))
    · exact h2 _ (h (0 : Fin 1))
    · exact h3

/-- A map between additive groups is a homomorphism for the three keys exactly when it respects `+`,
change of sign and `0`. -/
theorem hom_addAlg {G : Type u} {H : Type v} [AddGroup G] [AddGroup H] (f : G → H) :
    (∃ g : Hom (addAlg G) (addAlg H), g.toFun = f) ↔
      (∀ x y, f (x + y) = f x + f y) ∧ (∀ x, f (-x) = -f x) ∧ f 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun x y => g.map_op .mul ![x, y], fun x => g.map_op .inv fun _ => x,
      g.map_op .one Fin.elim0⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨f, ?_⟩, rfl⟩
    rintro (_ | _ | _) a
    · exact h1 _ _
    · exact h2 _
    · exact h3

/-- The expression `x + (-y)`. -/
def difference : Term groupSig (Fin 2) :=
  .app .mul ![.var 0, .app .inv fun _ => .var 1]

/-- The claim `m2`. -/
theorem certificate (σ : Signature.{s}) (A : Alg.{s,u} σ) :
    -- let some symbols `C` be chosen: every subalgebra is one for the chosen operations alone
    (∀ (C : Set σ.Sym) (S : Set A), IsSub A S → IsSub (restrict C A) S) ∧
    -- and every homomorphism for all symbols is one for the chosen symbols
    (∀ (C : Set σ.Sym) (B : Alg.{s,v} σ) (f : Hom A B),
      ∃ g : Hom (restrict C A) (restrict C B), g.toFun = f.toFun) ∧
    -- let a further operation be the value of an expression `t` in the given ones: the subalgebras
    -- are the same with it and without it
    (∀ (n : ℕ) (t : Term σ (Fin n)) (S : Set A), IsSub (extend t A) S ↔ IsSub A S) ∧
    -- and so are the homomorphisms, if `t` gives the further operation on both sides
    (∀ (n : ℕ) (t : Term σ (Fin n)) (B : Alg.{s,v} σ) (f : A → B),
      (∃ g : Hom (extend t A) (extend t B), g.toFun = f) ↔ ∃ g : Hom A B, g.toFun = f) ∧
    -- the example: in every additive group `x - y` is the value of the expression `x + (-y)`
    ∀ (G : Type u) [AddGroup G] (x y : G),
      value (A := addAlg G) (![x, y] : Fin 2 → G) difference = x - y := by
  refine ⟨fun C S h => ?_, fun C B f => ⟨⟨f.toFun, fun c a => f.map_op c.1 a⟩, rfl⟩,
    fun n t S => ⟨fun h => ?_, fun h => ?_⟩, fun n t B f => ⟨?_, ?_⟩,
    fun G _ x y => (sub_eq_add_neg x y).symm⟩
  · exact (isSub_iff _ _).2 fun c a ha => (isSub_iff A S).1 h c.1 a ha
  · exact (isSub_iff _ _).2 fun c a ha => (isSub_iff (extend t A) S).1 h (some c) a ha
  · refine (isSub_iff _ _).2 ?_
    rintro (_ | c) a ha
    · exact value_mem h a ha t
    · exact (isSub_iff A S).1 h c a ha
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g.toFun, fun c a => g.map_op (some c) a⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g.toFun, ?_⟩, rfl⟩
    rintro (_ | c) a
    · exact g.map_value a t
    · exact g.map_op c a

end Arche.Developments.WhichKeys.Claim2
