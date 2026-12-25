import Arche.Lessons.First.W2Structures.OneClass
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! # Products of algebras and pairs of congruences

Algebras, homomorphisms, products and congruences are those of
`Arche.Lessons.UniversalAlgebra.Free`; rings and lattices are made into algebras in `OneClass`. -/

namespace Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass
universe s v w x

variable {σ : Signature.{s}}

/-! ## Maps into a product -/
section product
variable {I : Type w} (A : I → Alg.{s,v} σ)

/-- Step 1. The component `i` of an operation of the product is computed in the component `i`, so
the projection is a homomorphism. -/
def projection (i : I) : Hom (prod A) (A i) where
  toFun z := z i
  map_op _ _ := rfl

variable {A} {C : Alg.{s,x} σ}

/-- Step 1. The map with the components `f i`. Both sides of the equation for a homomorphism have
the same components. -/
def tuple (f : ∀ i, Hom C (A i)) : Hom C (prod A) where
  toFun c i := f i c
  map_op c a := by
    funext i
    exact (f i).map_op c a

/-- Step 1. The equations `p_i f = f_i` say what all components are. -/
lemma tuple_unique (f : ∀ i, Hom C (A i)) (g : Hom C (prod A))
    (h : ∀ i, (projection A i).comp g = f i) : g = tuple f := by
  ext c
  funext i
  exact congrArg (fun k : Hom C (A i) => k c) (h i)

/-- Step 2. The kernel is the intersection of the kernels. -/
lemma tuple_eq_iff (f : ∀ i, Hom C (A i)) (c d : C) :
    tuple f c = tuple f d ↔ ∀ i, f i c = f i d := by
  constructor
  · exact fun h i => congrFun h i
  · exact fun h => funext h

/-- `alg.structures.product.proof`. (a) The projections of a product are homomorphisms, and for
homomorphisms `f i` there is exactly one homomorphism `g` into the product with `p_i g = f_i` for
all `i`, namely `c ↦ (f_i(c))_i`. (b) Its kernel is the intersection of the kernels of the `f i`,
which for the empty family is the full relation, and it is injective if and only if the `f i`
separate the elements. -/
theorem product (f : ∀ i, Hom C (A i)) :
    (∀ i, ∃ p : Hom (prod A) (A i), ∀ z, p z = z i) ∧
    (∃! g : Hom C (prod A), ∀ i, (projection A i).comp g = f i) ∧
    ∀ g : Hom C (prod A), (∀ i, (projection A i).comp g = f i) →
      (∀ c, g c = fun i => f i c) ∧
      (∀ c d, (ker g).rel c d ↔ (inter (Set.range fun i => ker (f i))).rel c d) ∧
      (IsEmpty I → ∀ c d, (ker g).rel c d) ∧
      (Function.Injective g ↔ ∀ c d, c ≠ d → ∃ i, f i c ≠ f i d) := by
  refine ⟨fun i => ⟨projection A i, fun _ => rfl⟩, ⟨tuple f, fun _ => rfl, tuple_unique f⟩, ?_⟩
  intro g hg
  obtain rfl := tuple_unique f g hg
  refine ⟨fun _ => rfl, fun c d => ?_, fun hI c d => ?_, ?_⟩
  · rw [show (ker (tuple f)).rel c d ↔ ∀ i, f i c = f i d from tuple_eq_iff f c d]
    constructor
    · rintro h _ ⟨i, rfl⟩
      exact h i
    · exact fun h i => h _ ⟨i, rfl⟩
  · exact (tuple_eq_iff f c d).mpr fun i => hI.elim i
  · constructor
    · intro h c d ne
      by_contra k
      push Not at k
      exact ne (h ((tuple_eq_iff f c d).mpr k))
    · intro h c d e
      by_contra ne
      obtain ⟨i, hi⟩ := h c d ne
      exact hi ((tuple_eq_iff f c d).mp e i)

end product

/-! ## Two factors -/

/-- The product of two algebras. -/
def times (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : Alg.{s, max v w} σ where
  carrier := A × B
  op c a := (A.op c fun i => (a i).1, B.op c fun i => (a i).2)

/-- It is the product of the family with the two members `A` and `B`. -/
lemma times_isomorphic (A B : Alg.{s,v} σ) :
    Isomorphic (prod fun b : Bool => bif b then A else B) (times A B) := by
  refine ⟨⟨fun z => (z true, z false), fun _ _ => rfl⟩, fun y z h => ?_, fun z => ?_⟩
  · funext b
    cases b
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · exact ⟨fun b => match b with | true => z.1 | false => z.2, rfl⟩

/-- A homomorphism with an inverse that is a homomorphism. -/
def IsIso {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} (f : Hom A B) : Prop :=
  ∃ g : Hom B A, (∀ a, g (f a) = a) ∧ ∀ b, f (g b) = b

/-- A bijective homomorphism is an isomorphism (`alg.structures.homomorphisms`). -/
lemma isIso_iff {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} (f : Hom A B) :
    IsIso f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨g, h, k⟩
    exact ⟨Function.LeftInverse.injective h, Function.RightInverse.surjective k⟩
  · exact exists_inverse f

section two
variable {A : Alg.{s,v} σ} (α β : Cong A)

/-- The map `a ↦ ([a]_α, [a]_β)`. -/
noncomputable def classes : Hom A (times α.quotient β.quotient) where
  toFun a := (α.proj a, β.proj a)
  map_op c a := Prod.ext (α.proj.map_op c a) (β.proj.map_op c a)

/-- Step 1. The kernel of `h` is `α ∩ β`. -/
lemma classes_eq (a b : A) : classes α β a = classes α β b ↔ α.rel a b ∧ β.rel a b := by
  rw [← α.proj_eq, ← β.proj_eq]
  exact Prod.ext_iff

lemma classes_injective :
    Function.Injective (classes α β) ↔ ∀ a b, α.rel a b ∧ β.rel a b ↔ a = b := by
  constructor
  · intro h a b
    refine ⟨fun r => h ((classes_eq α β a b).mpr r), ?_⟩
    rintro rfl
    exact ⟨α.equiv.refl a, β.equiv.refl a⟩
  · exact fun h a b e => (h a b).mp ((classes_eq α β a b).mp e)

/-- Step 2. The pair `([a], [c])` is the image of `b` exactly if `a α b β c`. -/
lemma classes_hits (a b c : A) :
    classes α β b = (α.proj a, β.proj c) ↔ α.rel a b ∧ β.rel b c := by
  rw [← α.proj_eq, ← β.proj_eq, eq_comm (a := α.proj a)]
  exact Prod.ext_iff

lemma classes_surjective :
    Function.Surjective (classes α β) ↔ ∀ a c, ∃ b, α.rel a b ∧ β.rel b c := by
  constructor
  · intro h a c
    obtain ⟨b, hb⟩ := h (α.proj a, β.proj c)
    exact ⟨b, (classes_hits α β a b c).mp hb⟩
  · rintro h ⟨y, z⟩
    obtain ⟨a, rfl⟩ := α.proj_surjective y
    obtain ⟨c, rfl⟩ := β.proj_surjective z
    obtain ⟨b, hb⟩ := h a c
    exact ⟨b, (classes_hits α β a b c).mpr hb⟩

/-- Step 3. -/
lemma classes_bijective :
    Function.Bijective (classes α β) ↔ ∀ a c, ∃! b, α.rel a b ∧ β.rel b c := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h a c
    simpa only [classes_hits] using h (α.proj a, β.proj c)
  · rintro h ⟨y, z⟩
    obtain ⟨a, rfl⟩ := α.proj_surjective y
    obtain ⟨c, rfl⟩ := β.proj_surjective z
    simpa only [classes_hits] using h a c

/-- `alg.structures.two-factors.proof`. The homomorphism `a ↦ ([a]_α, [a]_β)` is injective if and
only if `α ∩ β` is equality, surjective if and only if `α ∘ β` relates any two elements, and an
isomorphism if and only if for all `a, c` there is exactly one `b` with `a α b β c`. -/
theorem two_factors :
    (∀ a, classes α β a = (α.proj a, β.proj a)) ∧
    (Function.Injective (classes α β) ↔ ∀ a b, α.rel a b ∧ β.rel a b ↔ a = b) ∧
    (Function.Surjective (classes α β) ↔ ∀ a c, ∃ b, α.rel a b ∧ β.rel b c) ∧
    (IsIso (classes α β) ↔ ∀ a c, ∃! b, α.rel a b ∧ β.rel b c) :=
  ⟨fun _ => rfl, classes_injective α β, classes_surjective α β,
    (isIso_iff _).trans (classes_bijective α β)⟩

/-- If the two congruences permute, `α ∘ β` is the smallest congruence that contains both. -/
lemma permuting (h : ∀ a c, (∃ b, α.rel a b ∧ β.rel b c) ↔ ∃ b, β.rel a b ∧ α.rel b c) :
    ∃ γ : Cong A, (∀ a c, γ.rel a c ↔ ∃ b, α.rel a b ∧ β.rel b c) ∧
      (∀ a b, α.rel a b → γ.rel a b) ∧ (∀ a b, β.rel a b → γ.rel a b) ∧
      ∀ δ : Cong A, (∀ a b, α.rel a b → δ.rel a b) → (∀ a b, β.rel a b → δ.rel a b) →
        ∀ a b, γ.rel a b → δ.rel a b := by
  refine ⟨⟨fun a c => ∃ b, α.rel a b ∧ β.rel b c, ⟨fun a => ⟨a, α.equiv.refl a, β.equiv.refl a⟩,
    ?_, ?_⟩, ?_⟩, fun _ _ => Iff.rfl, fun a b r => ⟨b, r, β.equiv.refl b⟩,
    fun a b r => ⟨a, α.equiv.refl a, r⟩, ?_⟩
  · rintro a c ⟨b, r, t⟩
    exact (h c a).mpr ⟨b, β.equiv.symm t, α.equiv.symm r⟩
  · rintro a c e ⟨b, r, t⟩ ⟨d, r', t'⟩
    obtain ⟨b', u, u'⟩ := (h b d).mpr ⟨c, t, r'⟩
    exact ⟨b', α.equiv.trans r u, β.equiv.trans u' t'⟩
  · intro c a b k
    choose d hd using k
    exact ⟨A.op c d, α.respects c _ _ fun i => (hd i).1, β.respects c _ _ fun i => (hd i).2⟩
  · rintro δ hα hβ a c ⟨b, r, t⟩
    exact δ.equiv.trans (hα a b r) (hβ b c t)

/-- For permuting congruences the claim `alg.structures.false-join-suffices` is true. -/
lemma permuting_suffices
    (h : ∀ a c, (∃ b, α.rel a b ∧ β.rel b c) ↔ ∃ b, β.rel a b ∧ α.rel b c)
    (meet : ∀ a b, α.rel a b ∧ β.rel a b ↔ a = b)
    (join : ∀ γ : Cong A, (∀ a b, α.rel a b → γ.rel a b) → (∀ a b, β.rel a b → γ.rel a b) →
      ∀ a b, γ.rel a b) : IsIso (classes α β) := by
  obtain ⟨γ, e, hα, hβ, -⟩ := permuting α β h
  exact (isIso_iff _).mpr ⟨(classes_injective α β).mpr meet,
    (classes_surjective α β).mpr fun a c => (e a c).mp (join γ hα hβ a c)⟩
end two

/-! ## The chain with three elements -/

/-- The classes are `{0, 1}` and `{2}`. -/
def lower : Cong (latAlg (Fin 3)) := ker (monoHom ![0, 0, 1] (L := Fin 2) (by unfold Monotone; decide))

/-- The classes are `{0}` and `{1, 2}`. -/
def upper : Cong (latAlg (Fin 3)) := ker (monoHom ![0, 1, 1] (L := Fin 2) (by unfold Monotone; decide))

lemma lower_rel (x y : Fin 3) : lower.rel x y ↔ (x = 2 ↔ y = 2) := by
  change (![0, 0, 1] : Fin 3 → Fin 2) x = ![0, 0, 1] y ↔ _
  revert x y; decide

lemma upper_rel (x y : Fin 3) : upper.rel x y ↔ (x = 0 ↔ y = 0) := by
  change (![0, 1, 1] : Fin 3 → Fin 2) x = ![0, 1, 1] y ↔ _
  revert x y; decide

lemma two_classes (α : Cong (latAlg (Fin 3))) (c : Fin 3) (h : ∀ x y : Fin 3, α.rel x y ↔ (x = c ↔ y = c)) :
    Nat.card α.quotient = 2 := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 3, d ≠ c := exists_ne c
  rw [Nat.card_eq_two_iff]
  refine ⟨α.proj c, α.proj d, fun e => hd (((h c d).mp ((α.proj_eq _ _).mp e)).mp rfl), ?_⟩
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨x, rfl⟩ := α.proj_surjective z
  by_cases k : x = c
  · exact Or.inl (congrArg α.proj k)
  · exact Or.inr ((α.proj_eq x d).mpr ((h x d).mpr ⟨fun e => (k e).elim, fun e => (hd e).elim⟩))

/-- `alg.structures.false-join-suffices.witness`. On the lattice `0 < 1 < 2` the congruences `α`
with the classes `{0, 1}`, `{2}` and `β` with the classes `{0}`, `{1, 2}` meet in equality, and only
the full relation contains both. But the lattice has three elements and the product of the quotients
has four, and `([2], [0])` is not reached, so `a ↦ ([a]_α, [a]_β)` is not an isomorphism. The pair
`(2, 0)` lies in `β ∘ α` and not in `α ∘ β`. -/
theorem false_join_suffices :
    (∀ x y : Fin 3, lower.rel x y ↔ (x = 2 ↔ y = 2)) ∧
    (∀ x y : Fin 3, upper.rel x y ↔ (x = 0 ↔ y = 0)) ∧
    (∀ x y : Fin 3, lower.rel x y ∧ upper.rel x y ↔ x = y) ∧
    (∀ γ : Cong (latAlg (Fin 3)), (∀ x y, lower.rel x y → γ.rel x y) →
      (∀ x y, upper.rel x y → γ.rel x y) → ∀ x y, γ.rel x y) ∧
    Nat.card (latAlg (Fin 3)) = 3 ∧ Nat.card (times lower.quotient upper.quotient) = 4 ∧
    (∀ b : Fin 3, classes lower upper b ≠ (lower.proj (2 : Fin 3), upper.proj (0 : Fin 3))) ∧
    ¬ IsIso (classes lower upper) ∧
    (∃ b : Fin 3, upper.rel (2 : Fin 3) b ∧ lower.rel b (0 : Fin 3)) ∧
    ¬ ∃ b : Fin 3, lower.rel (2 : Fin 3) b ∧ upper.rel b (0 : Fin 3) := by
  have missed (b : Fin 3) : ¬ (lower.rel (2 : Fin 3) b ∧ upper.rel b (0 : Fin 3)) := by
    rintro ⟨h, k⟩
    have h2 : b = 2 := ((lower_rel 2 b).mp h).mp rfl
    have h0 : b = 0 := ((upper_rel b 0).mp k).mpr rfl
    exact absurd (h2.symm.trans h0) (by decide)
  have out (b : Fin 3) :
      classes lower upper b ≠ (lower.proj (2 : Fin 3), upper.proj (0 : Fin 3)) :=
    fun e => missed b ((classes_hits lower upper _ _ _).mp e)
  refine ⟨lower_rel, upper_rel, ?_, ?_, ?_, ?_, out, ?_, ?_, ?_⟩
  · intro x y
    rw [lower_rel, upper_rel]
    revert x y; decide
  · intro γ hl hu
    have h01 : γ.rel (0 : Fin 3) (1 : Fin 3) := hl _ _ ((lower_rel 0 1).mpr (by decide))
    have h12 : γ.rel (1 : Fin 3) (2 : Fin 3) := hu _ _ ((upper_rel 1 2).mpr (by decide))
    have all (x : Fin 3) : γ.rel (0 : Fin 3) x := by
      fin_cases x
      · exact γ.equiv.refl _
      · exact h01
      · exact γ.equiv.trans h01 h12
    exact fun x y => γ.equiv.trans (γ.equiv.symm (all x)) (all y)
  · exact Nat.card_fin 3
  · refine (Nat.card_prod _ _).trans ?_
    rw [two_classes lower 2 lower_rel, two_classes upper 0 upper_rel]
  · intro h
    obtain ⟨b, hb⟩ := ((isIso_iff _).mp h).2 (lower.proj (2 : Fin 3), upper.proj (0 : Fin 3))
    exact out b hb
  · exact ⟨(1 : Fin 3), (upper_rel 2 1).mpr (by decide), (lower_rel 1 0).mpr (by decide)⟩
  · rintro ⟨b, hb⟩
    exact missed b hb

/-! ## Residues modulo 12 -/

/-- A ring homomorphism is a homomorphism of algebras. -/
def ringHom {R : Type v} {S : Type w} [Ring R] [Ring S] (f : R →+* S) :
    Hom (ringAlg R) (ringAlg S) where
  toFun := f
  map_op
    | .zero, _ => map_zero f
    | .one, _ => map_one f
    | .neg, _ => map_neg f _
    | .add, _ => map_add f _ _
    | .mul, _ => map_mul f _ _

/-- Congruence modulo `d` in a commutative ring. -/
def modulo {R : Type v} [CommRing R] (d : R) : Cong (ringAlg R) where
  rel (a b : R) := d ∣ a - b
  equiv := ⟨fun (a : R) => (sub_self a).symm ▸ dvd_zero d, fun h => dvd_sub_comm.mp h,
    fun {a b c : R} h k => (sub_add_sub_cancel a b c) ▸ dvd_add h k⟩
  respects
    | .zero, _, _, _ => (sub_self (0 : R)).symm ▸ dvd_zero d
    | .one, _, _, _ => (sub_self (1 : R)).symm ▸ dvd_zero d
    | .neg, a, b, h => by
        have h0 : d ∣ (show R from a (0 : Fin 1)) - (show R from b (0 : Fin 1)) := h (0 : Fin 1)
        have e (x y : R) : -x - -y = y - x := by ring
        exact (e _ _).symm ▸ dvd_sub_comm.mp h0
    | .add, a, b, h => by
        have h0 : d ∣ (show R from a (0 : Fin 2)) - (show R from b (0 : Fin 2)) := h (0 : Fin 2)
        have h1 : d ∣ (show R from a (1 : Fin 2)) - (show R from b (1 : Fin 2)) := h (1 : Fin 2)
        have e (x y z t : R) : x + y - (z + t) = (x - z) + (y - t) := by ring
        exact (e _ _ _ _).symm ▸ dvd_add h0 h1
    | .mul, a, b, h => by
        have h0 : d ∣ (show R from a (0 : Fin 2)) - (show R from b (0 : Fin 2)) := h (0 : Fin 2)
        have h1 : d ∣ (show R from a (1 : Fin 2)) - (show R from b (1 : Fin 2)) := h (1 : Fin 2)
        have e (x y z t : R) : x * y - z * t = (x - z) * y + z * (y - t) := by ring
        exact (e _ _ _ _).symm ▸ dvd_add (h0.mul_right _) (h1.mul_left _)

/-- The isomorphism of the quotients gives one of the products. -/
lemma product_of_maps {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} {C : Alg.{s,x} σ} (f : Hom A B)
    (g : Hom A C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : Function.Bijective (classes (ker f) (ker g))) :
    Function.Bijective (fun a => (f a, g a)) := by
  constructor
  · intro a b e
    exact h.1 ((classes_eq _ _ a b).mpr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
  · rintro ⟨y, z⟩
    obtain ⟨a, rfl⟩ := hf y
    obtain ⟨c, rfl⟩ := hg z
    obtain ⟨b, r, t⟩ := (classes_surjective _ _).mp h.2 a c
    exact ⟨b, Prod.ext (Eq.symm r) t⟩

/-- Congruence modulo `4` and `3` in `ℤ/12` are the kernels of the maps to `ℤ/4` and `ℤ/3`. -/
lemma modulo_four (a b : ZMod 12) : (modulo (4 : ZMod 12)).rel a b ↔
    ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a = ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) b := by
  change (∃ c, a - b = 4 * c) ↔ _
  revert a b; decide

lemma modulo_three (a b : ZMod 12) : (modulo (3 : ZMod 12)).rel a b ↔
    ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) a = ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) b := by
  change (∃ c, a - b = 3 * c) ↔ _
  revert a b; decide

/-- A difference divisible by `4` and by `3` is `0` in `ℤ/12`. -/
lemma residues_meet (a b : ZMod 12) :
    (modulo (4 : ZMod 12)).rel a b ∧ (modulo (3 : ZMod 12)).rel a b ↔ a = b := by
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    have t : (12 : ZMod 12) = 0 := by decide
    refine sub_eq_zero.mp ?_
    linear_combination 4 * hm - 3 * hk + (m - k) * t
  · rintro rfl
    exact ⟨(modulo _).equiv.refl _, (modulo _).equiv.refl _⟩

/-- The element `9a + 4c`. -/
lemma residues_solve (a c : ZMod 12) : (modulo (4 : ZMod 12)).rel a (9 * a + 4 * c : ZMod 12) ∧
    (modulo (3 : ZMod 12)).rel (9 * a + 4 * c : ZMod 12) c :=
  ⟨⟨-(2 * a + c), by ring⟩, ⟨3 * a + c, by ring⟩⟩

/-! ## Divisors of 12 -/

/-- The divisors of `12`. -/
abbrev Div := {n : Fin 13 // n.1 ∣ 12}

/-- The meet is the greatest common divisor. -/
def Div.meet (a b : Div) : Div :=
  ⟨⟨Nat.gcd a.1.1 b.1.1, by
    have := Nat.le_of_dvd (by decide) ((Nat.gcd_dvd_left a.1.1 b.1.1).trans a.2); omega⟩,
    (Nat.gcd_dvd_left _ _).trans a.2⟩

/-- The join is the least common multiple. -/
def Div.join (a b : Div) : Div :=
  ⟨⟨Nat.lcm a.1.1 b.1.1, by
    have := Nat.le_of_dvd (by decide) (Nat.lcm_dvd a.2 b.2); omega⟩, Nat.lcm_dvd a.2 b.2⟩

/-- The exponent of `2`. -/
def exp2 (n : Div) : Fin 3 := if 4 ∣ n.1.1 then 2 else if 2 ∣ n.1.1 then 1 else 0
/-- The exponent of `3`. -/
def exp3 (n : Div) : Fin 2 := if 3 ∣ n.1.1 then 1 else 0

lemma exponents (n : Div) : n.1.1 = 2 ^ (exp2 n).1 * 3 ^ (exp3 n).1 := by revert n; decide

/-- The divisors of `12` with `gcd` and `lcm`. -/
def divAlg : Alg.{0,0} latSig where
  carrier := Div
  op
    | .meet, a => Div.meet (a (0 : Fin 2)) (a (1 : Fin 2))
    | .join, a => Div.join (a (0 : Fin 2)) (a (1 : Fin 2))

/-- The exponents of a greatest common divisor are the minima, those of a least common multiple the
maxima. -/
def exp2Hom : Hom divAlg (latAlg (Fin 3)) where
  toFun := exp2
  map_op
    | .meet, _ => (by decide : ∀ x y, exp2 (Div.meet x y) = exp2 x ⊓ exp2 y) _ _
    | .join, _ => (by decide : ∀ x y, exp2 (Div.join x y) = exp2 x ⊔ exp2 y) _ _
def exp3Hom : Hom divAlg (latAlg (Fin 2)) where
  toFun := exp3
  map_op
    | .meet, _ => (by decide : ∀ x y, exp3 (Div.meet x y) = exp3 x ⊓ exp3 y) _ _
    | .join, _ => (by decide : ∀ x y, exp3 (Div.join x y) = exp3 x ⊔ exp3 y) _ _

/-- `d` lies directly below `e` in the order of divisibility. -/
def Below (d e : Div) : Prop :=
  d ≠ e ∧ d.1.1 ∣ e.1.1 ∧ ∀ f : Div, d.1.1 ∣ f.1.1 → f.1.1 ∣ e.1.1 → f = d ∨ f = e

/-- `alg.structures.eg-divisors`. The ring `ℤ/12`: congruence modulo `4` and modulo `3` meet in
equality, `9a + 4c` solves the two conditions, and `ℤ/12 ≅ ℤ/4 × ℤ/3` as rings; modulo `6` and `2`
both conditions fail. The lattice of the divisors `1, 2, 3, 4, 6, 12` of `12` with `gcd` and `lcm`:
each is `2^i 3^j` for exactly one pair `(i, j)`, the relations "same `i`" and "same `j`" are
congruences that satisfy both conditions, and the lattice is the product of the chains with three
and two elements. The lines of its picture join `2^i` to `2^i · 3` and divisors with the same `j`
and neighbouring `i`. -/
theorem eg_divisors :
    ((∀ a b : ZMod 12, (modulo (4 : ZMod 12)).rel a b ∧ (modulo (3 : ZMod 12)).rel a b ↔ a = b) ∧
     (∀ a c : ZMod 12, (modulo (4 : ZMod 12)).rel a (9 * a + 4 * c : ZMod 12) ∧
       (modulo (3 : ZMod 12)).rel (9 * a + 4 * c : ZMod 12) c) ∧
     IsIso (classes (modulo (4 : ZMod 12)) (modulo (3 : ZMod 12))) ∧
     Isomorphic (ringAlg (ZMod 12)) (times (ringAlg (ZMod 4)) (ringAlg (ZMod 3))) ∧
     ((modulo (6 : ZMod 12)).rel (0 : ZMod 12) (6 : ZMod 12) ∧
       (modulo (2 : ZMod 12)).rel (0 : ZMod 12) (6 : ZMod 12)) ∧
     (¬ ∃ b : ZMod 12, (modulo (6 : ZMod 12)).rel b (0 : ZMod 12) ∧
       (modulo (2 : ZMod 12)).rel b (1 : ZMod 12)) ∧
     ¬ Function.Injective (classes (modulo (6 : ZMod 12)) (modulo (2 : ZMod 12))) ∧
     ¬ Function.Surjective (classes (modulo (6 : ZMod 12)) (modulo (2 : ZMod 12)))) ∧
    (∀ n : Fin 13, n.1 ∣ 12 ↔ n ∈ ({1, 2, 3, 4, 6, 12} : Finset (Fin 13))) ∧
    (∀ n : Div, n.1.1 = 2 ^ (exp2 n).1 * 3 ^ (exp3 n).1) ∧
    (∀ (i : Fin 3) (j : Fin 2), ∃! n : Div, exp2 n = i ∧ exp3 n = j) ∧
    (∀ m n : Div, (ker exp2Hom).rel m n ↔ exp2 m = exp2 n) ∧
    (∀ m n : Div, (ker exp3Hom).rel m n ↔ exp3 m = exp3 n) ∧
    IsIso (classes (ker exp2Hom) (ker exp3Hom)) ∧
    Isomorphic divAlg (times (latAlg (Fin 3)) (latAlg (Fin 2))) ∧
    (∀ m n : Div, Below m n ↔ (exp2 m = exp2 n ∧ n.1.1 = m.1.1 * 3) ∨
      (exp3 m = exp3 n ∧ (exp2 m).1 + 1 = (exp2 n).1)) := by
  constructor
  · have bij : Function.Bijective (classes (modulo (4 : ZMod 12)) (modulo (3 : ZMod 12))) :=
      ⟨(classes_injective _ _).mpr residues_meet,
        (classes_surjective _ _).mpr fun a c => ⟨_, residues_solve a c⟩⟩
    have both : (modulo (6 : ZMod 12)).rel (0 : ZMod 12) (6 : ZMod 12) ∧
        (modulo (2 : ZMod 12)).rel (0 : ZMod 12) (6 : ZMod 12) := by
      change (∃ c : ZMod 12, (0 : ZMod 12) - 6 = 6 * c) ∧ (∃ c : ZMod 12, (0 : ZMod 12) - 6 = 2 * c)
      decide
    have none : ¬ ∃ b : ZMod 12, (modulo (6 : ZMod 12)).rel b (0 : ZMod 12) ∧
        (modulo (2 : ZMod 12)).rel b (1 : ZMod 12) := by
      change ¬ ∃ b : ZMod 12, (∃ c, b - 0 = 6 * c) ∧ (∃ c, b - 1 = 2 * c)
      decide
    refine ⟨residues_meet, residues_solve, (isIso_iff _).mpr bij, ?_, both, none, ?_, ?_⟩
    · let f := ringHom (ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4))
      let g := ringHom (ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3))
      have k : Function.Bijective (classes (ker f) (ker g)) := by
        refine ⟨(classes_injective _ _).mpr fun a b => ?_, (classes_surjective _ _).mpr fun a c => ?_⟩
        · exact (and_congr (modulo_four a b).symm (modulo_three a b).symm).trans (residues_meet a b)
        · exact ⟨_, (modulo_four _ _).mp (residues_solve a c).1,
            (modulo_three _ _).mp (residues_solve a c).2⟩
      refine ⟨⟨fun a => (f a, g a), fun c a => Prod.ext (f.map_op c a) (g.map_op c a)⟩, ?_⟩
      exact product_of_maps f g
        (ZMod.ringHom_surjective (ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4)))
        (ZMod.ringHom_surjective (ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3))) k
    · intro h
      exact absurd (((classes_injective _ _).mp h (0 : ZMod 12) (6 : ZMod 12)).mp both)
        (show ¬ (0 : ZMod 12) = 6 by decide)
    · intro h
      obtain ⟨b, r, t⟩ := (classes_surjective _ _).mp h (0 : ZMod 12) (1 : ZMod 12)
      exact none ⟨b, (modulo _).equiv.symm r, t⟩
  · have one : ∀ (i : Fin 3) (j : Fin 2), ∃! n : Div, exp2 n = i ∧ exp3 n = j := by
      unfold ExistsUnique; decide
    have bij : Function.Bijective (classes (ker exp2Hom) (ker exp3Hom)) := by
      refine (classes_bijective _ _).mpr fun a c => ?_
      obtain ⟨b, ⟨h, k⟩, u⟩ := one (exp2 a) (exp3 c)
      exact ⟨b, ⟨h.symm, k⟩, fun d hd => u d ⟨hd.1.symm, hd.2⟩⟩
    refine ⟨by decide, exponents, one, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      (isIso_iff _).mpr bij, ?_, by unfold Below; decide⟩
    refine ⟨⟨fun a => (exp2Hom a, exp3Hom a),
      fun c a => Prod.ext (exp2Hom.map_op c a) (exp3Hom.map_op c a)⟩, ?_⟩
    exact product_of_maps exp2Hom exp3Hom
      (show Function.Surjective exp2 by decide) (show Function.Surjective exp3 by decide) bij

end Arche.Lessons.First.W2Structures.Products
