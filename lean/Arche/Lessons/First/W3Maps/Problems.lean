import Arche.Lessons.Category.ConcreteCategories
import Arche.Lessons.Category.IsomorphismRules
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
Two problems on the definition of a category and on isomorphisms. In Lean `f ≫ g` is the prose
`g ∘ f`, and `K.comp f g` is `g ∘ f` as well. A `CatOn Hom` is a choice of identities and composites
for given arrows `Hom` that satisfies the laws of a category.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Maps.Problems

open CategoryTheory Arche.Lessons.Category.ConcreteCategories Arche.Lessons.Category.Thin

universe u v w

/-! ### Which of these are categories? -/

/-- The composition of `K` is composition of functions. -/
def ComposesFunctions {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}
    (K : CatOn (Arrow Adm)) : Prop :=
  ∀ A B D (f : Arrow Adm A B) (g : Arrow Adm B D), (K.comp f g).fn = g.fn ∘ f.fn

/-- The arrows of (a). -/
def Inj (A B : Type u) (f : A → B) : Prop := ∀ x y, f x = f y → x = y

/-- The arrows of (b). -/
def NotBij (A B : Type u) (f : A → B) : Prop := ¬ Function.Bijective f

/-- The arrows of (d). -/
def SendsOne (G H : Σ G : Type u, Group G) (f : G.1 → H.1) : Prop :=
  f (G.2.toDivInvMonoid.toMonoid.toOne.one) = H.2.toDivInvMonoid.toMonoid.toOne.one

/-- Step 1. Identity functions are injective, and so are composites of injective functions. -/
theorem inj_concrete : IsConcrete (fun A : Type u => A) Inj where
  one _ _ _ h := h
  comp A B C f g hf hg x y h := by
    have first : f x = f y := hg (f x) (f y) h
    exact hf x y first

/-- Step 2. On a set with two elements no allowed function acts as an identity: the constant functions
force it to be the identity function. -/
theorem noIdentity (S : Type u) (p q : S) (two : ∀ x, x = p ∨ x = q) (ne : p ≠ q)
    (i : Arrow (U := fun A : Type u => A) NotBij S S)
    (h : ∀ f : Arrow (U := fun A : Type u => A) NotBij S S, i.fn ∘ f.fn = f.fn) : False := by
  have const (c : S) : NotBij S S fun _ => c := fun b => ne (b.1 rfl)
  have ip : i.fn p = p := congrFun (h ⟨_, const p⟩) p
  have iq : i.fn q = q := congrFun (h ⟨_, const q⟩) p
  have same : i.fn = id := by
    funext x
    rcases two x with rfl | rfl
    · exact ip
    · exact iq
  exact i.adm (same ▸ Function.bijective_id)

/-- Step 3. If there is an arrow from `x` to `y` exactly when `|x - y| ≤ 1`, a composite of `0 → 1` and
`1 → 2` is missing. -/
theorem missingComposite (Hom : ℝ → ℝ → Type w)
    (h : ∀ x y, Nonempty (Hom x y) ↔ |x - y| ≤ 1) :
    (∀ x, Nonempty (Hom x x)) ∧ Nonempty (Hom 0 1) ∧ Nonempty (Hom 1 2) ∧ IsEmpty (Hom 0 2) := by
  refine ⟨fun x => (h x x).2 ?_, (h 0 1).2 ?_, (h 1 2).2 ?_, ⟨fun k => ?_⟩⟩
  · rw [sub_self, abs_zero]
    exact zero_le_one
  · norm_num
  · norm_num
  · have : |(0 : ℝ) - 2| ≤ 1 := (h 0 2).1 ⟨k⟩
    norm_num at this

/-- The arrows of (c): one from `x` to `y` if `|x - y| ≤ 1`, and none otherwise. -/
def Near (x y : ℝ) : Type := PLift (|x - y| ≤ 1)

/-- Step 4. The two conditions for functions that keep the neutral element. -/
theorem sendsOne_concrete : IsConcrete (fun G : Σ G : Type u, Group G => G.1) SendsOne where
  one _ := rfl
  comp A B C f g hf hg := by
    calc
      g (f _) = g _ := congrArg g hf
      _ = _ := hg

/-- `x.cat.maps.is-it-a-category.solution`. (a) The sets with the injective functions form a category
under composition of functions. (b) The functions that are not bijective do not: no identity function
is allowed, on the set `{0, 1}` no allowed function acts as an identity, and so there is no category.
(c) The arrows of (c) do not, whatever composites are chosen: identities would exist, there are arrows
`0 → 1` and `1 → 2`, and there is none `0 → 2`. (d) The groups with the functions that keep the neutral
element form a category. Every homomorphism is among its arrows, and some arrow is no homomorphism. -/
theorem isItACategory :
    (∃ K : CatOn (Arrow (U := fun A : Type u => A) Inj),
      (∀ A x, (K.id A).fn x = x) ∧ ComposesFunctions K) ∧
    ((∀ A : Type u, ¬ NotBij A A fun x => x) ∧
      (¬ ∃ i : Arrow (U := fun A : Type u => A) NotBij (ULift (Fin 2)) (ULift (Fin 2)),
        ∀ f : Arrow (U := fun A : Type u => A) NotBij (ULift (Fin 2)) (ULift (Fin 2)),
          i.fn ∘ f.fn = f.fn) ∧
      ¬ ∃ K : CatOn (Arrow (U := fun A : Type u => A) NotBij), ComposesFunctions K) ∧
    ((∀ x y, (|x - y| ≤ 1 → Nonempty (Unique (Near x y))) ∧ (¬ |x - y| ≤ 1 → IsEmpty (Near x y))) ∧
      (∀ x, Nonempty (Near x x)) ∧
      Nonempty (Near 0 1) ∧ Nonempty (Near 1 2) ∧ IsEmpty (Near 0 2) ∧
      ∀ Hom : ℝ → ℝ → Type w, (∀ x y, Nonempty (Hom x y) ↔ |x - y| ≤ 1) →
        ¬ Nonempty (CatOn Hom)) ∧
    ((∃ K : CatOn (Arrow (U := fun G : Σ G : Type u, Group G => G.1) SendsOne),
        (∀ G x, (K.id G).fn x = x) ∧ ComposesFunctions K) ∧
      (∀ (G H : Type u) (gG : Group G) (gH : Group H) (f : G →* H), SendsOne ⟨G, gG⟩ ⟨H, gH⟩ f) ∧
      ∃ (G : Σ G : Type u, Group G) (f : G.1 → G.1), SendsOne G G f ∧
        ¬ ∀ a b, f (G.2.mul a b) = G.2.mul (f a) (f b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K, one, comp, -⟩ := laws inj_concrete.{u}
    exact ⟨K, one, comp⟩
  · have noId : ¬ ∃ i : Arrow (U := fun A : Type u => A) NotBij (ULift (Fin 2)) (ULift (Fin 2)),
        ∀ f : Arrow (U := fun A : Type u => A) NotBij (ULift (Fin 2)) (ULift (Fin 2)),
          i.fn ∘ f.fn = f.fn := by
      rintro ⟨i, hi⟩
      refine noIdentity _ ⟨0⟩ ⟨1⟩ ?_ ?_ i hi
      · rintro ⟨x⟩
        fin_cases x
        · exact .inl rfl
        · exact .inr rfl
      · intro h
        exact absurd (congrArg ULift.down h) (by decide)
    refine ⟨fun A h => h Function.bijective_id, noId, ?_⟩
    rintro ⟨K, comp⟩
    exact noId ⟨K.id _, fun f => by rw [← comp, K.comp_id]⟩
  · have near (x y : ℝ) : Nonempty (Near x y) ↔ |x - y| ≤ 1 :=
      ⟨fun ⟨k⟩ => k.down, fun k => ⟨⟨k⟩⟩⟩
    obtain ⟨ids, one, two, none⟩ := missingComposite Near near
    refine ⟨fun x y => ⟨fun k => ⟨⟨⟨⟨k⟩⟩, fun _ => rfl⟩⟩, fun k => ⟨fun l => k l.down⟩⟩,
      ids, one, two, none, ?_⟩
    rintro Hom h ⟨K⟩
    obtain ⟨-, ⟨a⟩, ⟨b⟩, none⟩ := missingComposite Hom h
    exact none.false (K.comp a b)
  · obtain ⟨K, one, comp, -⟩ := laws sendsOne_concrete.{u}
    exact ⟨K, one, comp⟩
  · intro G H gG gH f
    exact f.map_one
  · -- In the group with three elements send both other elements to a generator.
    let G := ULift.{u} (Multiplicative (ZMod 3))
    let t : G := ⟨Multiplicative.ofAdd 1⟩
    classical
    refine ⟨⟨G, inferInstance⟩, fun x => if x = 1 then 1 else t, ite_eq_left rfl, fun h => ?_⟩
    have ht : t ≠ 1 := fun e => absurd (congrArg ULift.down e) (by decide)
    have htt : t * t ≠ 1 := fun e => absurd (congrArg ULift.down e) (by decide)
    have key : (if t * t = 1 then (1 : G) else t) =
        (if t = 1 then 1 else t) * (if t = 1 then 1 else t) := h t t
    rw [ite_eq_right htt, ite_eq_right ht] at key
    exact ht (left_eq_mul.mp key)

/-! ### Two composites that can be undone -/

section TwoOutOfSix

open Arche.Lessons.Category.IsomorphismRules

variable {C : Type u} [Category.{v} C] {A B D E : C}

/-- Step 1. The middle arrow has a right inverse from `g ∘ f` and a left inverse from `h ∘ g`. -/
theorem middleArrow (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (gf : IsIso (f ≫ g)) (hg : IsIso (g ≫ h)) :
    IsIso g := by
  obtain ⟨p, -, hp⟩ := (isIso_iff _).1 gf
  obtain ⟨q, hq, -⟩ := (isIso_iff _).1 hg
  have right : (p ≫ f) ≫ g = 𝟙 D := (Category.assoc p f g).trans hp
  have left : g ≫ (h ≫ q) = 𝟙 B := (Category.assoc g h q).symm.trans hq
  exact ((inverseUnique g).1 (h ≫ q) (p ≫ f) left right).2.2.1

/-- A composite of isomorphisms is an isomorphism, by `cat.iso.closure`. -/
theorem isIso_composite {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} (ha : IsIso a) (hb : IsIso b) :
    IsIso (a ≫ b) := by
  obtain ⟨a', ha'⟩ := (isIso_iff a).1 ha
  obtain ⟨b', hb'⟩ := (isIso_iff b).1 hb
  exact (closure.2.2 a a' b b' ha' hb').1

/-- Steps 1 and 2. All three arrows are isomorphisms. -/
theorem allThree (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (gf : IsIso (f ≫ g)) (hg : IsIso (g ≫ h)) :
    IsIso f ∧ IsIso g ∧ IsIso h := by
  have mid := middleArrow f g h gf hg
  obtain ⟨g', hg'⟩ := (isIso_iff g).1 mid
  have back : IsIso g' := (closure.2.1 g g' hg').1
  have hf : f = (f ≫ g) ≫ g' := by rw [Category.assoc, hg'.1, Category.comp_id]
  have hh : h = g' ≫ (g ≫ h) := by rw [← Category.assoc, hg'.2, Category.id_comp]
  exact ⟨hf ▸ isIso_composite gf back, mid, hh ▸ isIso_composite back hg⟩

end TwoOutOfSix

/-- An isomorphism of sets is a bijection. -/
theorem bijective_of_isIso {X Y : Type} (k : X → Y)
    (h : IsIso (show (X : Type) ⟶ Y from ↾k)) : Function.Bijective k := by
  obtain ⟨l, h₁, h₂⟩ := h.out
  exact ⟨Function.LeftInverse.injective (g := fun y => l y)
      fun x => congrArg (fun m : X ⟶ X => m x) h₁,
    fun y => ⟨l y, congrArg (fun m : Y ⟶ Y => m y) h₂⟩⟩

/-- `x.cat.maps.two-out-of-six.solution`. (a) If `g ∘ f` and `h ∘ g` are isomorphisms, so are `f`, `g`
and `h`. (b) For `f : {0} → {0, 1}` with `f 0 = 0` and the only map `g : {0, 1} → {0}`, the composite
`g ∘ f` is the identity function of `{0}`, an isomorphism, and neither `f` nor `g` is one. -/
theorem twoOutOfSix :
    (∀ (C : Type u) [Category.{v} C] (A B D E : C) (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E),
      IsIso (f ≫ g) → IsIso (g ≫ h) → IsIso f ∧ IsIso g ∧ IsIso h) ∧
    ∃ (f : (Fin 1 : Type) ⟶ Fin 2) (g : (Fin 2 : Type) ⟶ Fin 1),
      f 0 = 0 ∧ (∀ g' : (Fin 2 : Type) ⟶ Fin 1, g' = g) ∧ f ≫ g = 𝟙 _ ∧
      IsIso (f ≫ g) ∧ ¬ IsIso f ∧ ¬ IsIso g := by
  refine ⟨fun C _ A B D E f g h => allThree f g h, ↾(fun _ => 0), ↾(fun _ => 0), rfl, ?_, ?_⟩
  · intro g'
    ext x
    exact congrArg Fin.val (Subsingleton.elim (g' x) 0)
  have comp : (↾(fun _ => 0) : (Fin 1 : Type) ⟶ Fin 2) ≫ (↾(fun _ => 0) : (Fin 2 : Type) ⟶ Fin 1)
      = 𝟙 _ := by
    ext x
    exact congrArg Fin.val (Subsingleton.elim _ x)
  have noBij (k : Fin 1 → Fin 2) (l : Fin 2 → Fin 1) :
      ¬ Function.Bijective k ∧ ¬ Function.Bijective l :=
    ⟨fun b => absurd (Fintype.card_of_bijective b) (by decide),
      fun b => absurd (Fintype.card_of_bijective b) (by decide)⟩
  refine ⟨comp, ?_, fun h => (noBij _ fun _ => 0).1 (bijective_of_isIso _ h),
    fun h => (noBij (fun _ => 0) _).2 (bijective_of_isIso _ h)⟩
  rw [comp]
  exact (Arche.Lessons.Category.IsomorphismRules.closure.1 _).1

end Arche.Lessons.First.W3Maps.Problems
