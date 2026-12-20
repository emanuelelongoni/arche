import Arche.Lessons.Category.ComposedArrows
import Arche.Lessons.Category.ConcreteCategories

/-!
Sets with a self-map, with an action of a monoid and with an idempotent, and the isomorphism between
the last kind and the actions of {0, 1} under multiplication (issue 487). Actions are written out here,
and Mathlib's category of actions is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SetsWithAction

open CategoryTheory Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories
open Arche.Lessons.Category.ComposedArrows

universe u v w

/-- cat.graphs.self-map. The square `j ∘ f = g ∘ j`. -/
def Commutes {X Y : Type*} (f : X → X) (g : Y → Y) (j : X → Y) : Prop := j ∘ f = g ∘ j

/-- cat.graphs.self-map and x.cat.examples.composition.solution, part (b), the composite. -/
theorem commutes_comp {X Y Z : Type*} {f : X → X} {g : Y → Y} {h : Z → Z} {j : X → Y} {k : Y → Z}
    (hj : j ∘ f = g ∘ j) (hk : k ∘ g = h ∘ k) : (k ∘ j) ∘ f = h ∘ (k ∘ j) := by
  calc
    (k ∘ j) ∘ f = k ∘ (j ∘ f) := rfl
    _ = k ∘ (g ∘ j) := by rw [hj]
    _ = (k ∘ g) ∘ j := rfl
    _ = (h ∘ k) ∘ j := by rw [hk]
    _ = h ∘ (k ∘ j) := rfl

/-- cat.graphs.self-map. The two conditions, for any choice of sets with a self-map. -/
theorem self_map {Ob : Type u} (U : Ob → Type v) (s : ∀ A, U A → U A) :
    IsConcrete U (fun A B j => Commutes (s A) (s B) j) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => commutes_comp⟩

/-- cat.graphs.self-map, the two examples. The remainder modulo 2 is a map from the 4-cycle to the
2-cycle, constant functions are not, and there is no map back. -/
theorem self_map_examples :
    let f : Fin 4 → Fin 4 := fun x => x + 1
    let g : Fin 2 → Fin 2 := fun y => y + 1
    Commutes f g (fun x => ⟨x.1 % 2, Nat.mod_lt _ two_pos⟩) ∧
    (∀ c, ¬ Commutes f g (fun _ => c)) ∧ ∀ j, ¬ Commutes g f j := by
  refine ⟨funext (by decide), ?_, ?_⟩
  · intro c h
    have moved : ∀ c : Fin 2, c ≠ c + 1 := by decide
    exact moved c (congrFun h 0)
  · intro j h
    have step (y : Fin 2) : j (y + 1) = j y + 1 := congrFun h y
    have twice : j 0 = j 0 + 1 + 1 := by
      calc
        j 0 = j (0 + 1 + 1) := rfl
        _ = j 0 + 1 + 1 := by rw [step, step]
    have none : ∀ x : Fin 4, x ≠ x + 1 + 1 := by decide
    exact none _ twice

/-- x.cat.examples.composition.solution, parts (a), (b) and (c). -/
theorem composition :
    (∀ (A B C D : Type u) (f : Partial A B) (g : Partial B C) (h : Partial C D),
      (∀ x, x ∈ (g.after f).dom ↔ ∃ p : x ∈ f.dom, f.val x p ∈ g.dom) ∧
      (∀ x, (x ∈ (h.after (g.after f)).dom ↔ AllStages f g h x) ∧
        (x ∈ ((h.after g).after f).dom ↔ AllStages f g h x)) ∧
      h.after (g.after f) = (h.after g).after f) ∧
    ((∀ (X Y Z : Type u) (f : X → X) (g : Y → Y) (h : Z → Z) (j : X → Y) (k : Y → Z),
        j ∘ f = g ∘ j → k ∘ g = h ∘ k → (k ∘ j) ∘ f = h ∘ (k ∘ j)) ∧
      (∀ (X : Type u) (f : X → X), id ∘ f = f ∘ id) ∧
      ∃ K : CatOn (Arrow fun A B : (Σ X : Type u, X → X) => Commutes A.2 B.2),
        (∀ A x, (K.id A).fn x = x) ∧
        ∀ A B C (j : Arrow _ A B) (k : Arrow _ B C), (K.comp j k).fn = k.fn ∘ j.fn) ∧
    ∀ (A B C D : Type u) (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)),
      relAfter T (relAfter S R) = relAfter (relAfter T S) R := by
  refine ⟨fun _ _ _ _ f g h => ⟨fun _ => Iff.rfl, domains f g h, partial_assoc f g h⟩,
    ⟨fun _ _ _ _ _ _ _ _ => commutes_comp, fun _ _ => rfl, ?_⟩, fun _ _ _ _ => rel_assoc⟩
  obtain ⟨K, one, comp, _⟩ := laws (self_map (fun A : (Σ X : Type u, X → X) => A.1) fun A => A.2)
  exact ⟨K, one, comp⟩

/-- cat.graphs.monoid-action. The two laws of an action of `M` on `X`. -/
@[ext] structure Act (M : Type w) [Monoid M] (X : Type v) where
  act : M → X → X
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ m n x, act (m * n) x = act m (act n x)

/-- cat.graphs.monoid-action. -/
def Equivariant {M : Type w} [Monoid M] {X Y : Type v} (a : Act M X) (b : Act M Y) (j : X → Y) :
    Prop := ∀ m x, j (a.act m x) = b.act m (j x)

/-- cat.graphs.monoid-action. The two conditions, for any choice of `M`-sets. -/
theorem equivariant {M : Type w} [Monoid M] {Ob : Type u} (U : Ob → Type v)
    (a : ∀ A, Act M (U A)) : IsConcrete U (fun A B j => Equivariant (a A) (a B) j) where
  one _ _ _ := rfl
  comp A B C j k hj hk m x := by
    calc
      k (j ((a A).act m x)) = k ((a B).act m (j x)) := congrArg k (hj m x)
      _ = (a C).act m (k (j x)) := hk m (j x)

/-- cat.graphs.idempotent-set. The two conditions, and the description of the fixed elements. -/
theorem idempotent_set :
    (∀ (Ob : Type u) (U : Ob → Type v) (e : ∀ A, U A → U A), (∀ A, e A ∘ e A = e A) →
      IsConcrete U (fun A B j => Commutes (e A) (e B) j)) ∧
    (∀ (X : Type v) (e : X → X), e ∘ e = e → ∀ x, e x = x ↔ ∃ y, e y = x) ∧
    ∀ (X Y : Type v) (e : X → X) (d : Y → Y) (j : X → Y), j ∘ e = d ∘ j →
      ∀ x, e x = x → d (j x) = j x := by
  refine ⟨fun _ U e _ => self_map U e, ?_, ?_⟩
  · refine fun X e he x => ⟨fun h => ⟨x, h⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact congrFun he y
  · intro X Y e d j hj x hx
    calc
      d (j x) = j (e x) := (congrFun hj x).symm
      _ = j x := by rw [hx]

/-- cat.graphs.idempotent-actions. The two elements 0 and 1 of the monoid `M₂`. -/
inductive Two : Type
  | zero
  | one

/-- The number that each element is. -/
def Two.num : Two → ℕ
  | .zero => 0
  | .one => 1

instance : Monoid Two where
  one := .one
  mul
    | .one, n => n
    | .zero, _ => .zero
  one_mul _ := rfl
  mul_one m := by cases m <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The product is multiplication of the numbers 0 and 1. -/
theorem Two.num_mul : (∀ m n : Two, (m * n).num = m.num * n.num) ∧ (1 : Two).num = 1 ∧
    Function.Injective Two.num ∧ ∀ k : ℕ, (∃ m : Two, m.num = k) ↔ k = 0 ∨ k = 1 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro m n; cases m <;> cases n <;> rfl
  · intro m n h; cases m <;> cases n <;> first | rfl | cases h
  · intro k
    constructor
    · rintro ⟨m, rfl⟩
      cases m
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      exacts [⟨.zero, rfl⟩, ⟨.one, rfl⟩]

variable {X Y : Type v}

/-- cat.graphs.idempotent-actions.proof step 1. The law for products at 0 · 0 = 0. -/
theorem idempotent_of_act (a : Act Two X) : a.act .zero ∘ a.act .zero = a.act .zero := by
  funext x
  calc
    a.act .zero (a.act .zero x) = a.act (.zero * .zero) x := (a.mul_act _ _ x).symm
    _ = a.act .zero x := rfl

/-- cat.graphs.idempotent-actions.proof step 2. Four products are checked. -/
def actOf (e : X → X) (he : e ∘ e = e) : Act Two X where
  act
    | .one, x => x
    | .zero, x => e x
  one_act _ := rfl
  mul_act m n x := by
    cases m
    · cases n
      · exact (congrFun he x).symm
      · rfl
    · rfl

/-- cat.graphs.idempotent-actions.proof step 3. An action is recovered from its 0. -/
theorem actOf_act (a : Act Two X) : actOf (a.act .zero) (idempotent_of_act a) = a := by
  apply Act.ext
  funext m x
  cases m
  · rfl
  · exact (a.one_act x).symm

/-- cat.graphs.idempotent-actions.proof step 4. The condition at 1 is empty. -/
theorem equivariant_iff (a : Act Two X) (b : Act Two Y) (j : X → Y) :
    Equivariant a b j ↔ j ∘ a.act .zero = b.act .zero ∘ j := by
  constructor
  · exact fun h => funext (h .zero)
  · intro h m x
    cases m
    · exact congrFun h x
    · exact (congrArg j (a.one_act x)).trans (b.one_act (j x)).symm

/-- Objects of the category of `M₂`-sets. -/
structure ActSet : Type (v + 1) where
  carrier : Type v
  act : Act Two carrier

/-- Objects of the category of sets with an idempotent. -/
structure IdemSet : Type (v + 1) where
  carrier : Type v
  e : carrier → carrier
  idem : e ∘ e = e

instance : Category.{v} ActSet.{v} :=
  (cat (equivariant (fun A : ActSet.{v} => A.carrier) fun A => A.act)).toCategory

instance : Category.{v} IdemSet.{v} :=
  (cat (self_map (fun A : IdemSet.{v} => A.carrier) fun A => A.e)).toCategory

/-- The function under an arrow of either category. -/
abbrev ActSet.fn {A B : ActSet.{v}} (f : A ⟶ B) : A.carrier → B.carrier := Arrow.fn f

/-- The function under an arrow of either category. -/
abbrev IdemSet.fn {A B : IdemSet.{v}} (f : A ⟶ B) : A.carrier → B.carrier := Arrow.fn f

/-- cat.graphs.idempotent-actions.proof step 5. Keep the function, and read off the action of 0. -/
def toIdem : ActSet.{v} ⥤ IdemSet.{v} where
  obj A := ⟨A.carrier, A.act.act .zero, idempotent_of_act A.act⟩
  map {A B} f := ⟨f.fn, (equivariant_iff A.act B.act f.fn).mp f.adm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- cat.graphs.idempotent-actions.proof step 5. Keep the function, and let 0 act as the idempotent. -/
def toAct : IdemSet.{v} ⥤ ActSet.{v} where
  obj A := ⟨A.carrier, actOf A.e A.idem⟩
  map {A B} f := ⟨f.fn, (equivariant_iff (actOf A.e A.idem) (actOf B.e B.idem) f.fn).mpr f.adm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Arrows with the same function agree once the actions at their ends do. -/
theorem same_arrow {X Y : Type v} {a a' : Act Two X} {b b' : Act Two Y} (ha : a = a') (hb : b = b')
    (f : (⟨X, a⟩ : ActSet.{v}) ⟶ ⟨Y, b⟩) (g : (⟨X, a'⟩ : ActSet.{v}) ⟶ ⟨Y, b'⟩)
    (h : ∀ x, ActSet.fn f x = ActSet.fn g x) : HEq f g := by
  subst ha hb
  exact heq_of_eq (Arrow.eq h)

/-- cat.graphs.idempotent-actions.proof steps 3 and 5. The passages are inverse functors. -/
theorem inverse : toIdem.{v} ⋙ toAct = 𝟭 _ ∧ toAct.{v} ⋙ toIdem = 𝟭 _ := by
  constructor
  · refine Functor.hext (fun A => ?_) (fun A B f => ?_)
    · exact congrArg (ActSet.mk A.carrier) (actOf_act A.act)
    · exact same_arrow (actOf_act A.act) (actOf_act B.act) _ _ fun _ => rfl
  · exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- cat.graphs.idempotent-actions.proof steps 1–5. -/
theorem idempotent_actions :
    (∀ (X : Type v) (a : Act Two X), a.act .zero ∘ a.act .zero = a.act .zero) ∧
    (∀ (X : Type v) (e : X → X), e ∘ e = e →
      ∃ a : Act Two X, (∀ x, a.act 1 x = x) ∧ (∀ x, a.act .zero x = e x) ∧
        ∀ b : Act Two X, b.act .zero = e → b = a) ∧
    (∀ (X Y : Type v) (a : Act Two X) (b : Act Two Y) (j : X → Y),
      Equivariant a b j ↔ j ∘ a.act .zero = b.act .zero ∘ j) ∧
    ∃ (F : ActSet.{v} ⥤ IdemSet.{v}) (G : IdemSet.{v} ⥤ ActSet.{v}),
      (∀ (X : Type v) (a : Act Two X), F.obj ⟨X, a⟩ = ⟨X, a.act .zero, idempotent_of_act a⟩) ∧
      (∀ (X : Type v) (e : X → X) (he : e ∘ e = e), G.obj ⟨X, e, he⟩ = ⟨X, actOf e he⟩) ∧
      (∀ (A B : ActSet.{v}) (f : A ⟶ B), HEq (IdemSet.fn (F.map f)) (ActSet.fn f)) ∧
      (∀ (A B : IdemSet.{v}) (f : A ⟶ B), HEq (ActSet.fn (G.map f)) (IdemSet.fn f)) ∧
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ := by
  refine ⟨fun _ => idempotent_of_act, ?_, fun _ _ => equivariant_iff, toIdem, toAct,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => HEq.rfl, fun _ _ _ => HEq.rfl, inverse⟩
  intro X e he
  refine ⟨actOf e he, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro b rfl
  exact (actOf_act b).symm

end Arche.Lessons.Category.SetsWithAction
