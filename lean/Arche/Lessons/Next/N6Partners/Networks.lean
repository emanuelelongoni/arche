import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.Tactic

/-!
Networks: sets with a reflexive symmetric relation. The functors "circles", "strangers", "people"
and "friends" form a row of adjunctions that cannot be continued on either side.
In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.Networks

open CategoryTheory Limits Relation

universe u

/-- A network: a set of people with a reflexive and symmetric relation "knows". -/
structure Net where
  people : Type u
  knows : people → people → Prop
  refl : ∀ x, knows x x
  symm : ∀ {x y}, knows x y → knows y x

/-- An arrow of networks: a function that keeps every acquaintance. -/
@[ext]
structure Net.Hom (X Y : Net.{u}) where
  toFun : X.people → Y.people
  keeps : ∀ {x y}, X.knows x y → Y.knows (toFun x) (toFun y)

instance : Category Net.{u} where
  Hom := Net.Hom
  id X := ⟨fun x => x, fun h => h⟩
  comp f g := ⟨fun x => g.toFun (f.toFun x), fun h => g.keeps (f.keeps h)⟩

@[ext]
theorem hom_ext {X Y : Net.{u}} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Net.Hom.ext (funext h)

/-- Two people lie in one circle exactly if a finite chain of acquaintances joins them. -/
def Net.chain (X : Net.{u}) : Setoid X.people where
  r := ReflTransGen X.knows
  iseqv :=
    have : Std.Symm X.knows := ⟨fun _ _ => X.symm⟩
    ⟨fun _ => .refl, fun h => ReflTransGen.stdSymm.symm _ _ h, .trans⟩

/-- The circles of a network. -/
def Net.Circles (X : Net.{u}) : Type u := Quotient X.chain

/-- The circle of a person. -/
def Net.circle (X : Net.{u}) (x : X.people) : X.Circles := Quotient.mk X.chain x

theorem circle_eq {X : Net.{u}} {x y : X.people} :
    X.circle x = X.circle y ↔ ReflTransGen X.knows x y := Quotient.eq (r := X.chain)

/-- `V`, the people. -/
@[simps] def V : Net.{u} ⥤ Type u where
  obj X := X.people
  map f := ↾f.toFun

/-- `D`, the strangers. -/
@[simps] def D : Type u ⥤ Net.{u} where
  obj S := ⟨S, fun x y => x = y, fun _ => rfl, fun h => h.symm⟩
  map f := ⟨fun x => f x, fun h => congrArg (fun x => f x) h⟩

/-- `K`, the friends. -/
@[simps] def K : Type u ⥤ Net.{u} where
  obj S := ⟨S, fun _ _ => True, fun _ => trivial, fun _ => trivial⟩
  map f := ⟨fun x => f x, fun _ => trivial⟩

/-- `C`, the circles. The circle of `x` goes to the circle of `f x`. -/
@[simps obj] def C : Net.{u} ⥤ Type u where
  obj X := X.Circles
  map {X Y} f := ↾fun c : X.Circles => Quotient.lift (fun x => Y.circle (f.toFun x))
    (fun _ _ h => circle_eq.2 (ReflTransGen.lift f.toFun (fun _ _ => f.keeps) _ _ h)) c
  map_id X := by ext c; induction c using Quotient.ind; rfl
  map_comp f g := by ext c; induction c using Quotient.ind; rfl

theorem C_map {X Y : Net.{u}} (f : X ⟶ Y) (x : X.people) :
    C.map f (X.circle x) = Y.circle (f.toFun x) := rfl

/-- Step 1. Every function out of strangers is an arrow. -/
def outOfStrangers {S : Type u} {X : Net.{u}} (f : S → X.people) : D.obj S ⟶ X :=
  ⟨f, fun {x y} h => by obtain rfl : x = y := h; exact X.refl _⟩

/-- Step 1. Every function into friends is an arrow. -/
def intoFriends {S : Type u} {X : Net.{u}} (f : X.people → S) : X ⟶ K.obj S :=
  ⟨f, fun _ => trivial⟩

/-- Step 1. The two sets of arrows consist of the same functions. -/
def strangers_people : D.{u} ⊣ V := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      ⟨fun f => ↾f.toFun, fun g => outOfStrangers (fun x => g x), fun _ => rfl, fun _ => rfl⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

def people_friends : V.{u} ⊣ K := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      ⟨fun f => intoFriends (fun x => f x), fun g => ↾g.toFun, fun _ => rfl, fun _ => rfl⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

/-- Step 2. An arrow to strangers is constant along each chain. -/
theorem constant_on_chain {X : Net.{u}} {S : Type u} (f : X ⟶ D.obj S) {x y : X.people}
    (h : ReflTransGen X.knows x y) : f.toFun x = f.toFun y := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (f.keeps h)

/-- Step 2. Arrows from `X` to strangers are the functions on the circles. -/
def onCircles (X : Net.{u}) (S : Type u) : (C.obj X ⟶ S) ≃ (X ⟶ D.obj S) where
  toFun g := ⟨fun x => g (X.circle x),
    fun h => congrArg (fun c => g c) (circle_eq.2 (ReflTransGen.single h))⟩
  invFun f := ↾fun c : X.Circles => Quotient.lift f.toFun (fun _ _ h => constant_on_chain f h) c
  left_inv g := by ext c; induction c using Quotient.ind; rfl
  right_inv _ := rfl

def circles_strangers : C.{u} ⊣ D := Adjunction.mkOfHomEquiv
  { homEquiv := onCircles
    homEquiv_naturality_left_symm := fun f g => by
      ext c; induction c using Quotient.ind; rfl
    homEquiv_naturality_right := fun _ _ => rfl }

/-! Step 3. -/

inductive Three : Type u | a | b | c
inductive Two : Type u | one | two

/-- Three people, `a ∼ b` and `b ∼ c` but not `a ∼ c`. -/
def P : Net.{u} where
  people := Three
  knows x y := ¬ (x = .a ∧ y = .c) ∧ ¬ (x = .c ∧ y = .a)
  refl x := by cases x <;> simp
  symm {x y} h := ⟨fun e => h.2 ⟨e.2, e.1⟩, fun e => h.1 ⟨e.2, e.1⟩⟩

def p : P.{u} ⟶ K.obj Three := intoFriends (fun x => x)

def q : P.{u} ⟶ K.obj Three := intoFriends (fun | .a => .a | .b => .a | .c => .c)

/-- The part of `P` with the people `a` and `c`, who are strangers. -/
def part : D.obj Two.{u} ⟶ P := outOfStrangers (fun | .one => .a | .two => .c)

theorem part_equal : part.{u} ≫ p = part ≫ q := by ext x; cases x <;> rfl

open Classical in
/-- The part is the equaliser of `p` and `q`. -/
noncomputable def part_equaliser : IsLimit (Fork.ofι part.{u} part_equal) :=
  Fork.IsLimit.mk' _ fun s => by
    have eq : ∀ x, p.toFun (s.ι.toFun x) = q.toFun (s.ι.toFun x) := fun x =>
      congrFun (congrArg Net.Hom.toFun s.condition) x
    have ac : ∀ x, s.ι.toFun x = Three.a ∨ s.ι.toFun x = Three.c := fun x => by
      have e := eq x
      generalize s.ι.toFun x = y at e ⊢
      cases y
      · exact Or.inl rfl
      · exact Three.noConfusion e
      · exact Or.inr rfl
    refine ⟨⟨fun x => if s.ι.toFun x = Three.a then Two.one else Two.two, fun {x y} h => ?_⟩,
      ?_, fun {m} hm => ?_⟩
    · have k : P.knows (s.ι.toFun x) (s.ι.toFun y) := s.ι.keeps h
      change (if _ then _ else _) = (if _ then _ else _)
      rcases ac x with hx | hx <;> rcases ac y with hy | hy <;> rw [hx, hy] at k ⊢
      · exact absurd ⟨rfl, rfl⟩ k.1
      · exact absurd ⟨rfl, rfl⟩ k.2
    · refine hom_ext fun x => ?_
      change part.toFun (if s.ι.toFun x = Three.a then Two.one else Two.two) = s.ι.toFun x
      rcases ac x with hx | hx
      · exact (congrArg part.toFun (ite_eq_left hx)).trans hx.symm
      · exact (congrArg part.toFun (ite_eq_right fun e => Three.noConfusion (hx.symm.trans e))).trans
          hx.symm
    · refine hom_ext fun x => ?_
      have e : part.toFun (m.toFun x) = s.ι.toFun x := congrFun (congrArg Net.Hom.toFun hm) x
      change m.toFun x = if s.ι.toFun x = Three.a then Two.one else Two.two
      rw [← e]
      generalize m.toFun x = y
      cases y
      · exact (ite_eq_left rfl).symm
      · exact (ite_eq_right (by simp [part, outOfStrangers])).symm

/-- All of `P` is one circle. -/
theorem P_one_circle : P.{u}.circle Three.a = P.circle Three.c :=
  circle_eq.2 (.tail (.single (b := Three.b) (by simp [P])) (by simp [P]))

/-- All friends are in one circle. -/
theorem friends_one_circle (S : Type u) (c d : C.obj (K.obj S)) : c = d := by
  induction c using Quotient.ind
  induction d using Quotient.ind
  exact circle_eq.2 (.single trivial)

theorem no_left_adjoint : ¬ C.{u}.IsRightAdjoint := by
  intro _
  have lim := isLimitForkMapOfIsLimit C part_equal part_equaliser.{u}
  obtain ⟨_, _, only⟩ := Types.unique_of_type_equalizer _ _ lim (P.circle Three.a)
    (friends_one_circle _ _ _)
  have one := only ((D.obj Two).circle Two.one) rfl
  have two := only ((D.obj Two).circle Two.two) P_one_circle.symm
  have chain := circle_eq.1 (one.trans two.symm)
  exact Two.noConfusion (constant_on_chain (𝟙 (D.obj Two)) chain)

/-! Step 4. -/

/-- The union side by side: nobody knows anybody from the other part. -/
def side (X Y : Net.{u}) : Net.{u} where
  people := X.people ⊕ Y.people
  knows := Sum.LiftRel X.knows Y.knows
  refl := by rintro (x | y); exacts [.inl (X.refl x), .inr (Y.refl y)]
  symm := by rintro _ _ (h | h); exacts [.inl (X.symm h), .inr (Y.symm h)]

def left (X Y : Net.{u}) : X ⟶ side X Y := ⟨Sum.inl, .inl⟩
def right (X Y : Net.{u}) : Y ⟶ side X Y := ⟨Sum.inr, .inr⟩

/-- The union side by side is the sum of two networks. -/
def side_sum (X Y : Net.{u}) : IsColimit (BinaryCofan.mk (left X Y) (right X Y)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => ⟨Sum.elim f.toFun g.toFun, by
      rintro _ _ (h | h); exacts [f.keeps h, g.keeps h]⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m hf hg => by
      refine hom_ext ?_
      rintro (x | y)
      · exact congrFun (congrArg Net.Hom.toFun hf) x
      · exact congrFun (congrArg Net.Hom.toFun hg) y)

/-- The set `{1, 2}` is the sum of `{1}` and `{2}`. -/
def two_sum : IsColimit (BinaryCofan.mk (↾fun _ : PUnit.{u + 1} => Two.one.{u})
    (↾fun _ : PUnit.{u + 1} => Two.two.{u})) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => ↾fun | .one => f ⟨⟩ | .two => g ⟨⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m hf hg => by
      ext x
      cases x
      · exact ConcreteCategory.congr_hom hf ⟨⟩
      · exact ConcreteCategory.congr_hom hg ⟨⟩)

theorem no_right_adjoint : ¬ K.{u}.IsLeftAdjoint := by
  intro _
  have sum := mapIsColimitOfPreservesOfIsColimit K _ _ two_sum.{u}
  let i := sum.coconePointUniqueUpToIso (side_sum (K.obj PUnit) (K.obj PUnit))
  have one : i.hom.toFun Two.one = Sum.inl ⟨⟩ := congrFun (congrArg Net.Hom.toFun
    (sum.comp_coconePointUniqueUpToIso_hom (side_sum _ _) ⟨WalkingPair.left⟩)) ⟨⟩
  have two : i.hom.toFun Two.two = Sum.inr ⟨⟩ := congrFun (congrArg Net.Hom.toFun
    (sum.comp_coconePointUniqueUpToIso_hom (side_sum _ _) ⟨WalkingPair.right⟩)) ⟨⟩
  have know : (K.obj Two).knows Two.one Two.two := trivial
  have := i.hom.keeps know
  rw [one, two] at this
  cases this

/-- `cat.partners.networks.proof`. The row `C ⊣ D ⊣ V ⊣ K`; `C` has no left adjoint and `K` has no
right adjoint. (Mathlib's `IsRightAdjoint` means: has a left adjoint.) -/
theorem networks :
    (Nonempty (C.{u} ⊣ D) ∧ Nonempty (D.{u} ⊣ V) ∧ Nonempty (V.{u} ⊣ K)) ∧
      ¬ (∃ L : Type u ⥤ Net.{u}, Nonempty (L ⊣ C)) ∧
      ¬ (∃ R : Net.{u} ⥤ Type u, Nonempty (K ⊣ R)) :=
  ⟨⟨⟨circles_strangers⟩, ⟨strangers_people⟩, ⟨people_friends⟩⟩,
    fun ⟨_, ⟨a⟩⟩ => no_left_adjoint a.isRightAdjoint,
    fun ⟨_, ⟨a⟩⟩ => no_right_adjoint a.isLeftAdjoint⟩

/-- `cat.partners.false-generous.witness`. With `S = {1, 2}` and `X = D(S)`: the two are friends in
`K(S)` and strangers in `X`, the identity function is not an arrow `K(S) → X`, and only the constant
functions are arrows. So the claim is false. The networks without conditions on arrows out are
those of strangers, and `K(S)` puts no condition on arrows in. -/
theorem false_generous :
    ((K.obj Two.{u}).knows Two.one Two.two ∧ ¬ (D.obj Two.{u}).knows Two.one Two.two) ∧
    (¬ ∃ f : K.obj Two.{u} ⟶ D.obj Two, f.toFun = fun x => x) ∧
    (∀ g : Two.{u} → Two.{u}, (∃ f : K.obj Two ⟶ D.obj Two, f.toFun = g) ↔
      g = (fun _ => Two.one) ∨ g = fun _ => Two.two) ∧
    (¬ ∀ (S : Type u) (X : Net.{u}) (g : S → X.people), ∃ f : K.obj S ⟶ X, f.toFun = g) ∧
    (∀ N : Net.{u}, (∀ (X : Net.{u}) (g : N.people → X.people), ∃ f : N ⟶ X, f.toFun = g) ↔
      ∀ x y, N.knows x y ↔ (D.obj N.people).knows x y) ∧
    (∀ (S : Type u) (X : Net.{u}) (g : X.people → S), ∃ f : X ⟶ K.obj S, f.toFun = g) := by
  have identity : ¬ ∃ f : K.obj Two.{u} ⟶ D.obj Two, f.toFun = fun x => x := by
    rintro ⟨f, hf⟩
    have h : f.toFun Two.one = f.toFun Two.two := f.keeps (x := Two.one) (y := Two.two) trivial
    rw [hf] at h
    exact Two.noConfusion h
  refine ⟨⟨trivial, fun h => Two.noConfusion h⟩, identity, fun g => ⟨?_, ?_⟩,
    fun h => identity (h Two (D.obj Two) fun x => x), fun N => ⟨fun h x y => ⟨fun k => ?_, ?_⟩, ?_⟩,
    fun S X g => ⟨intoFriends g, rfl⟩⟩
  · rintro ⟨f, rfl⟩
    have h : f.toFun Two.one = f.toFun Two.two := f.keeps (x := Two.one) (y := Two.two) trivial
    cases e : f.toFun Two.one
    · left; funext x; cases x
      exacts [e, h.symm.trans e]
    · right; funext x; cases x
      exacts [e, h.symm.trans e]
  · rintro (rfl | rfl)
    exacts [⟨⟨fun _ => Two.one, fun _ => rfl⟩, rfl⟩, ⟨⟨fun _ => Two.two, fun _ => rfl⟩, rfl⟩]
  · obtain ⟨f, hf⟩ := h (D.obj N.people) fun x => x
    have := f.keeps k
    rw [hf] at this
    exact this
  · intro e
    obtain rfl : x = y := e
    exact N.refl x
  · intro h X g
    refine ⟨⟨g, fun {x y} k => ?_⟩, rfl⟩
    obtain rfl : x = y := (h x y).1 k
    exact X.refl _

end Arche.Lessons.Next.N6Partners.Networks
