import Arche.Lessons.Category.EndsExamples
import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.OneObjectMonoids
import Mathlib.Algebra.FreeMonoid.Count
import Mathlib.Topology.Order.Lattice

/-!
Equalisers in particular categories (issue 503). In Lean, `f ≫ g` is the prose `g ∘ f`. The notion is
`Universal.Equaliser`: exactly one arrow such that. The agreement sets, their structure and the
mediating arrows are written out. Mathlib's limits, kernel forks, `eqLocus`, `ker.lift`, its subspace
topology and its lemmas on continuity into a subspace are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.EqualiserExamples

open CategoryTheory Arche.Lessons.Category.Universal Arche.Lessons.Category.Thin
open Arche.Lessons.Category.ConcreteCategories Arche.Lessons.Category.TerminalObjects
open Equalisers (HasEqualisers monic)
open OneObjectMonoids (Mon MonoidMap)
open SetsWithAction (IdemSet Commutes)
open SliceCategories (Ar Sq Sl Tri)
open scoped Topology

universe u v w t z

/-- The set where two functions agree. -/
abbrev Agree {X : Type u} {Y : Type v} (f g : X → Y) : Type u := {x // f x = g x}

/-- On elements every factorisation is the one for sets: a fork has its values in the agreement set, and
only one function has these values. The source lies in any universe. -/
theorem lands {X : Type u} {Y : Type v} {W : Type w} (f g : X → Y) (k : W → X)
    (h : ∀ w, f (k w) = g (k w)) :
    ∃ u : W → Agree f g, (∀ w, (u w).1 = k w) ∧ ∀ u' : W → Agree f g, (∀ w, (u' w).1 = k w) → u' = u :=
  ⟨fun w => ⟨k w, h w⟩, fun _ => rfl, fun _ h' => funext fun w => Subtype.ext (h' w)⟩

/-! ### Monoids and groups -/

section Monoids

variable {M : Type u} {N : Type v} [Monoid M] [Monoid N]

/-- cat.equaliser-examples.monoids.proof step 1. Both rules for homomorphisms are used. -/
theorem closed (f g : MonoidMap M N) :
    f.val 1 = g.val 1 ∧ ∀ x y, f.val x = g.val x → f.val y = g.val y → f.val (x * y) = g.val (x * y) := by
  constructor
  · calc
      f.val 1 = 1 := f.unit
      _ = g.val 1 := g.unit.symm
  · intro x y hx hy
    calc
      f.val (x * y) = f.val x * f.val y := f.product x y
      _ = g.val x * g.val y := by rw [hx, hy]
      _ = g.val (x * y) := (g.product x y).symm

/-- cat.equaliser-examples.monoids.proof step 1. The operation of `M` on the agreement set. -/
@[reducible] def agreeMonoid (f g : MonoidMap M N) : Monoid (Agree f.val g.val) where
  mul x y := ⟨x.1 * y.1, (closed f g).2 _ _ x.2 y.2⟩
  one := ⟨1, (closed f g).1⟩
  mul_assoc x y w := Subtype.ext (mul_assoc x.1 y.1 w.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)

/-- The inclusion of the agreement set. -/
def agreeIn (f g : MonoidMap M N) : @MonoidMap (Agree f.val g.val) M (agreeMonoid f g) _ :=
  letI := agreeMonoid f g
  ⟨Subtype.val, fun _ _ => rfl, rfl⟩

/-- cat.equaliser-examples.monoids.proof steps 2 and 3. The source of the fork lies in any universe. -/
theorem monoidFactor (f g : MonoidMap M N) {W : Type w} [Monoid W] (k : MonoidMap W M)
    (h : ∀ x, f.val (k.val x) = g.val (k.val x)) :
    letI := agreeMonoid f g
    ∃ u : MonoidMap W (Agree f.val g.val), (∀ x, (agreeIn f g).val (u.val x) = k.val x) ∧
      ∀ u' : MonoidMap W (Agree f.val g.val), (∀ x, (agreeIn f g).val (u'.val x) = k.val x) → u' = u := by
  let _ := agreeMonoid f g
  obtain ⟨u, values, only⟩ := lands f.val g.val k.val h
  refine ⟨⟨u, fun x y => Subtype.ext ?_, Subtype.ext ((values 1).trans k.unit)⟩, values,
    fun u' hu' => MonoidMap.ext fun x => congrFun (only u'.val hu') x⟩
  calc
    (u (x * y)).1 = k.val (x * y) := values _
    _ = k.val x * k.val y := k.product x y
    _ = (u x).1 * (u y).1 := by rw [values, values]

/-- The agreement monoid as an object. -/
def agreeMon {A B : Mon.{w}} (f g : A ⟶ B) : Mon.{w} := @Mon.mk (Agree f.val g.val) (agreeMonoid f g)

theorem monEqualiser {A B : Mon.{w}} (f g : A ⟶ B) :
    Equaliser (C := Mon.{w}) (E := agreeMon f g) (agreeIn f g) f g where
  fork := MonoidMap.ext fun x => x.2
  mediate S k h := by
    obtain ⟨u, values, only⟩ := monoidFactor f g k fun x => congrFun (congrArg MonoidMap.val h) x
    exact ⟨u, MonoidMap.ext values, fun u' hu' =>
      only u' fun x => congrFun (congrArg MonoidMap.val hu') x⟩

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- cat.equaliser-examples.monoids.proof step 4. The agreement set of two homomorphisms of groups. -/
def agreeGroup (f g : G →* H) : Subgroup G where
  carrier := {x | f x = g x}
  one_mem' := (map_one f).trans (map_one g).symm
  mul_mem' {x y} hx hy := by
    calc
      f (x * y) = f x * f y := map_mul f x y
      _ = g x * g y := congrArg₂ _ hx hy
      _ = g (x * y) := (map_mul g x y).symm
  inv_mem' {x} hx := by
    calc
      f x⁻¹ = (f x)⁻¹ := map_inv f x
      _ = (g x)⁻¹ := congrArg _ hx
      _ = g x⁻¹ := (map_inv g x).symm

/-- cat.equaliser-examples.monoids.proof step 4. The source of the fork lies in any universe. Only
products have to be checked. -/
theorem groupFactor (f g : G →* H) {W : Type w} [Group W] (k : W →* G) (h : ∀ x, f (k x) = g (k x)) :
    ∃ u : W →* agreeGroup f g, (∀ x, (u x).1 = k x) ∧
      ∀ u' : W →* agreeGroup f g, (∀ x, (u' x).1 = k x) → u' = u := by
  obtain ⟨u, values, only⟩ := lands f g k h
  let u₁ : W → agreeGroup f g := u
  refine ⟨MonoidHom.mk' u₁ fun x y => Subtype.ext ?_, values,
    fun u' hu' => MonoidHom.ext fun x => congrFun (only (fun x => u' x) hu') x⟩
  calc
    (u (x * y)).1 = k (x * y) := values _
    _ = k x * k y := map_mul k x y
    _ = (u x).1 * (u y).1 := by rw [values, values]

theorem groupEqualiser {A B : GrpCat.{w}} (f g : A ⟶ B) :
    Equaliser (E := GrpCat.of (agreeGroup f.hom g.hom))
      (GrpCat.ofHom (agreeGroup f.hom g.hom).subtype) f g where
  fork := GrpCat.hom_ext (MonoidHom.ext fun x => x.2)
  mediate S k h := by
    obtain ⟨u, values, only⟩ := groupFactor f.hom g.hom k.hom fun x =>
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) x
    exact ⟨GrpCat.ofHom u, GrpCat.hom_ext (MonoidHom.ext values), fun u' hu' =>
      GrpCat.hom_ext (only u'.hom fun x => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hu') x)⟩

/-- cat.equaliser-examples.monoids, the example. How often the letter `b` occurs in a word. -/
def letters (b : Bool) : MonoidMap (FreeMonoid Bool) (Multiplicative ℕ) where
  val w := Multiplicative.ofAdd (List.count b w.toList)
  product _ _ := congrArg Multiplicative.ofAdd List.count_append
  unit := rfl

/-- cat.equaliser-examples.monoids.proof, all steps, and the example. The letters a and b are `true` and
`false`. -/
theorem monoids :
    (∀ {M : Type u} {N : Type v} [Monoid M] [Monoid N] (f g : MonoidMap M N),
      (f.val 1 = g.val 1 ∧
        ∀ x y, f.val x = g.val x → f.val y = g.val y → f.val (x * y) = g.val (x * y)) ∧
      (letI := agreeMonoid f g
        ∀ {W : Type w} [Monoid W] (k : MonoidMap W M), (∀ x, f.val (k.val x) = g.val (k.val x)) →
        ∃ u : MonoidMap W (Agree f.val g.val), (∀ x, (agreeIn f g).val (u.val x) = k.val x) ∧
          ∀ u' : MonoidMap W (Agree f.val g.val),
            (∀ x, (agreeIn f g).val (u'.val x) = k.val x) → u' = u)) ∧
    (∀ {A B : Mon.{w}} (f g : A ⟶ B),
      Equaliser (C := Mon.{w}) (E := agreeMon f g) (agreeIn f g) f g) ∧
    HasEqualisers Mon.{w} ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (f g : G →* H),
      (∀ x, x ∈ agreeGroup f g ↔ f x = g x) ∧
      ∀ {W : Type w} [Group W] (k : W →* G), (∀ x, f (k x) = g (k x)) →
        ∃ u : W →* agreeGroup f g, (∀ x, (u x).1 = k x) ∧
          ∀ u' : W →* agreeGroup f g, (∀ x, (u' x).1 = k x) → u' = u) ∧
    (∀ {A B : GrpCat.{w}} (f g : A ⟶ B), Equaliser (E := GrpCat.of (agreeGroup f.hom g.hom))
      (GrpCat.ofHom (agreeGroup f.hom g.hom).subtype) f g) ∧
    HasEqualisers GrpCat.{w} ∧
    ((∀ x, (letters true).val x = (letters false).val x ↔
        List.count true x.toList = List.count false x.toList) ∧
      ∀ x ∈ [[], [true, false], [false, true, true, false]],
        (letters true).val (FreeMonoid.ofList x) = (letters false).val (FreeMonoid.ofList x)) :=
  ⟨fun f g => ⟨closed f g, fun k => monoidFactor f g k⟩, monEqualiser,
    fun _ _ f g => ⟨_, _, monEqualiser f g⟩, fun f g => ⟨fun _ => Iff.rfl, fun k => groupFactor f g k⟩,
    groupEqualiser, fun _ _ f g => ⟨_, _, groupEqualiser f g⟩, fun _ => Multiplicative.ofAdd.injective.eq_iff,
    by decide⟩

end Monoids

/-! ### A category of monoids without some equalisers -/

section Separation

/-- The groups ℤ/n with `n` in `S`, as objects. -/
def Cyc (S : Set ℕ) : Type := S

/-- All homomorphisms between these groups. -/
instance (S : Set ℕ) : Category (Cyc S) where
  Hom a b := ZMod a.1 →+ ZMod b.1
  id _ := AddMonoidHom.id _
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The homomorphism under an arrow. -/
abbrev Cyc.fn {S : Set ℕ} {X Y : Cyc S} (f : X ⟶ Y) : ZMod X.1 →+ ZMod Y.1 := f

/-- The category of cat.equaliser-examples.separation has ℤ/4 as its only object. -/
abbrev Four : Type := Cyc {4}

/-- The homomorphism `x ↦ ax`. -/
def times (a : ZMod 4) : ZMod 4 →+ ZMod 4 := AddMonoidHom.mulLeft a

/-- The only object of `Four`. -/
def four : Four := ⟨4, rfl⟩

/-- The arrow `a` of `Four`. -/
def arrow (a : ZMod 4) : four ⟶ four := times a

theorem times_apply (a x : ZMod 4) : times a x = a * x := rfl

/-- A homomorphism is fixed by its value at 1. -/
theorem allTimes (f : ZMod 4 →+ ZMod 4) : f = times (f 1) := by
  refine AddMonoidHom.ext fun x => ?_
  have multiple : x = x.val • (1 : ZMod 4) := by simp
  calc
    f x = f (x.val • (1 : ZMod 4)) := by rw [← multiple]
    _ = x.val • f 1 := map_nsmul f _ _
    _ = x.val • (f 1 * 1) := by rw [mul_one]
    _ = f 1 * (x.val • (1 : ZMod 4)) := (mul_smul_comm _ _ _).symm
    _ = times (f 1) x := by rw [← multiple]; rfl

/-- The forks on the pair 2, 0 that start at ℤ/4 are 0 and 2, and neither can be cancelled. -/
theorem forks :
    (∀ a : ZMod 4, (times 2).comp (times a) = (times 0).comp (times a) ↔ a = 0 ∨ a = 2) ∧
    ((times 0).comp (times 0) = (times 0).comp (times 1) ∧ times 0 ≠ times 1) ∧
    (times 2).comp (times 1) = (times 2).comp (times 3) ∧ times 1 ≠ times 3 := by
  have product (a b : ZMod 4) : (times a).comp (times b) = times (a * b) :=
    AddMonoidHom.ext fun x => (mul_assoc a b x).symm
  have value {a b : ZMod 4} : times a = times b ↔ a = b :=
    ⟨fun h => by simpa [times_apply] using DFunLike.congr_fun h 1, fun h => by rw [h]⟩
  simp only [product, ne_eq, value]
  decide

/-- cat.equaliser-examples.separation, all claims. The last clause is the equaliser among all monoids. -/
theorem separation :
    (∀ f : ZMod 4 →+ ZMod 4, ∃ a, f = times a ∧ ∀ b, f = times b → b = a) ∧
    (∀ a b : ZMod 4, (times a).comp (times b) = times (a * b)) ∧
    ((∀ a : ZMod 4, (times 2).comp (times a) = (times 0).comp (times a) ↔ a = 0 ∨ a = 2) ∧
      ((times 0).comp (times 0) = (times 0).comp (times 1) ∧ times 0 ≠ times 1) ∧
      (times 2).comp (times 1) = (times 2).comp (times 3) ∧ times 1 ≠ times 3) ∧
    (∀ (E : Four) (e : E ⟶ four), ¬ Equaliser e (arrow 2) (arrow 0)) ∧
    ¬ HasEqualisers Four ∧
    (∀ X : Four, X = four ∧ Nat.card (ZMod X.1) = 4) ∧
    ((∀ x : ZMod 4, times 2 x = times 0 x ↔ x = 0 ∨ x = 2) ∧
      ∃ f g : MonoidMap (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)),
        (∀ x, f.val x = .ofAdd (times 2 x.toAdd)) ∧ (∀ x, g.val x = .ofAdd (times 0 x.toAdd)) ∧
        Equaliser (C := Mon.{0}) (X := ⟨Multiplicative (ZMod 4)⟩) (Y := ⟨Multiplicative (ZMod 4)⟩)
          (E := agreeMon (A := ⟨Multiplicative (ZMod 4)⟩) (B := ⟨Multiplicative (ZMod 4)⟩) f g)
          (agreeIn f g) f g) := by
  have none (E : Four) (e : E ⟶ four) : ¬ Equaliser e (arrow 2) (arrow 0) := by
    obtain ⟨_, rfl⟩ := E
    intro equaliser
    obtain ⟨a, rfl⟩ : ∃ a, e = times a := ⟨_, allTimes e⟩
    -- An equaliser is monic, and neither fork is.
    have cancel (j k : ZMod 4 →+ ZMod 4) (h : (times a).comp j = (times a).comp k) : j = k :=
      monic equaliser (Z := four) j k h
    rcases (forks.1 a).mp equaliser.fork with rfl | rfl
    · exact forks.2.1.2 (cancel _ _ forks.2.1.1)
    · exact forks.2.2.2 (cancel _ _ forks.2.2.1)
  refine ⟨fun f => ⟨_, allTimes f, fun b hb => ?_⟩, fun a b => AddMonoidHom.ext fun x =>
    (mul_assoc a b x).symm, forks, none, fun all => ?_, ?_, by simp only [times_apply]; decide,
    ⟨fun x => .ofAdd (times 2 x.toAdd), fun x y => congrArg Multiplicative.ofAdd (map_add (times 2) _ _),
      congrArg Multiplicative.ofAdd (map_zero (times 2))⟩,
    ⟨fun x => .ofAdd (times 0 x.toAdd), fun x y => congrArg Multiplicative.ofAdd (map_add (times 0) _ _),
      congrArg Multiplicative.ofAdd (map_zero (times 0))⟩, fun _ => rfl, fun _ => rfl, monEqualiser _ _⟩
  · rw [hb, times_apply, mul_one]
  · obtain ⟨E, e, h⟩ := all four four (arrow 2) (arrow 0)
    exact none E e h
  · rintro ⟨_, rfl⟩
    exact ⟨rfl, Nat.card_zmod 4⟩

end Separation

/-! ### Kernels by arrows -/

section Kernels

variable {C : Type u} [Category.{v} C]

/-- cat.equaliser-examples.arrow-kernel. `z` is a composite `X → O → Y`. -/
def Through (O : C) {X Y : C} (z : X ⟶ Y) : Prop := ∃ (a : X ⟶ O) (b : O ⟶ Y), z = a ≫ b

/-- cat.equaliser-examples.arrow-kernel. `k` is an equaliser of `f` and the zero arrow. -/
def Kernel (O : C) {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) : Prop := ∃ z : X ⟶ Y, Through O z ∧ Equaliser k f z

/-- cat.equaliser-examples.arrow-kernel. There is one composite, and the null object does not matter. -/
theorem zeroArrow {O O' : C} (h : Null O) (h' : Null O') (X Y : C) :
    (∃ z : X ⟶ Y, Through O z) ∧ ∀ z z' : X ⟶ Y, Through O z → Through O' z' → z = z' := by
  constructor
  · obtain ⟨a, _⟩ := h.2 X
    obtain ⟨b, _⟩ := h.1 Y
    exact ⟨a ≫ b, a, b, rfl⟩
  · rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    obtain ⟨s, _⟩ := h.1 O'
    have left : a ≫ s = a' := sameInto h'.2 _ _
    have right : s ≫ b' = b := sameFrom h.1 _ _
    calc
      a ≫ b = a ≫ s ≫ b' := by rw [right]
      _ = (a ≫ s) ≫ b' := (Category.assoc _ _ _).symm
      _ = a' ≫ b' := by rw [left]

/-- cat.equaliser-examples.arrow-kernel, the definition without equalisers. -/
theorem kernel_iff {O : C} (h : Null O) {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) :
    Kernel O k f ↔ Through O (k ≫ f) ∧
      ∀ (W : C) (s : W ⟶ X), Through O (s ≫ f) → ∃! u : W ⟶ K, u ≫ k = s := by
  have same {A B : C} {z z' : A ⟶ B} (hz : Through O z) (hz' : Through O z') : z = z' :=
    (zeroArrow h h A B).2 z z' hz hz'
  -- A composite with a zero arrow is a zero arrow.
  have before {W : C} (s : W ⟶ X) {z : X ⟶ Y} : Through O z → Through O (s ≫ z) := by
    rintro ⟨a, b, rfl⟩
    exact ⟨s ≫ a, b, (Category.assoc _ _ _).symm⟩
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨e.fork ▸ before k hz, fun W s hs => e.mediate W s (same hs (before s hz))⟩
  · rintro ⟨fork, mediate⟩
    obtain ⟨z, hz⟩ := (zeroArrow h h X Y).1
    exact ⟨z, hz, same fork (before k hz), fun W s hs => mediate W s (hs ▸ before s hz)⟩

/-- cat.equaliser-examples.arrow-kernel, the example. The elements sent to the base point. -/
def pointedKernel {A B : Pointed.{w}} (f : A ⟶ B) : Pointed.{w} :=
  ⟨{x : A // f.toFun x = B.point}, ⟨A.point, f.map_point⟩⟩

def pointedIn {A B : Pointed.{w}} (f : A ⟶ B) : pointedKernel f ⟶ A := ⟨Subtype.val, rfl⟩

theorem pointedZero {O A B : Pointed.{w}} (h : Null O) (g : A ⟶ B) :
    Through O g ↔ ∀ x, g.toFun x = B.point := by
  have one : ∀ x : O, x = O.point := (EndsExamples.pointedSets O).1.mpr h.1
  constructor
  · rintro ⟨a, b, rfl⟩ x
    change b.toFun (a.toFun x) = B.point
    rw [one (a.toFun x)]
    exact b.map_point
  · intro all
    exact ⟨⟨fun _ => O.point, rfl⟩, ⟨fun _ => B.point, rfl⟩, Pointed.Hom.ext (funext all)⟩

theorem pointedExample {O A B : Pointed.{w}} (h : Null O) (f : A ⟶ B) : Kernel O (pointedIn f) f := by
  refine (kernel_iff h _ _).mpr ⟨(pointedZero h _).mpr fun x => x.2, fun W s hs => ?_⟩
  -- All values of `s` lie in the kernel.
  have values (x : W) : f.toFun (s.toFun x) = B.point := (pointedZero h _).mp hs x
  refine ⟨⟨fun x => ⟨s.toFun x, values x⟩, Subtype.ext s.map_point⟩, rfl, fun u' hu' => ?_⟩
  exact Pointed.Hom.ext (funext fun x => Subtype.ext (congrFun (congrArg Pointed.Hom.toFun hu') x))

/-- The groups {0} and ℤ/4 with all homomorphisms. -/
abbrev Two : Type := Cyc {1, 4}

def small : Two := ⟨1, .inl rfl⟩

def large : Two := ⟨4, .inr rfl⟩

/-- Doubling, as an arrow of this category. -/
def double : large ⟶ large := times 2

theorem smallNull : Null small := by
  have one (x y : ZMod 1) : x = y := Subsingleton.elim x y
  constructor
  · exact fun X => ⟨(0 : ZMod 1 →+ ZMod X.1), fun g => AddMonoidHom.ext fun x => by
      rw [one x 0]
      exact (map_zero _).trans (map_zero _).symm⟩
  · exact fun X => ⟨(0 : ZMod X.1 →+ ZMod 1), fun g => AddMonoidHom.ext fun x => one _ _⟩

/-- cat.equaliser-examples.arrow-kernel, the last example. Doubling on ℤ/4 has no kernel here. -/
theorem noKernel (K : Two) (k : K ⟶ large) : ¬ Kernel small k double := by
  have zero {X Y : Two} (g : X ⟶ Y) (h : Through small g) (x : ZMod X.1) : Cyc.fn g x = 0 := by
    obtain ⟨a, b, rfl⟩ := h
    change Cyc.fn b (Cyc.fn a x) = 0
    rw [show Cyc.fn a x = 0 from Subsingleton.elim (α := ZMod 1) _ _]
    exact map_zero (Cyc.fn b)
  have isZero {X Y : Two} (g : X ⟶ Y) (h : ∀ x, Cyc.fn g x = 0) : Through small g :=
    ⟨(0 : ZMod X.1 →+ ZMod 1), (0 : ZMod 1 →+ ZMod Y.1), AddMonoidHom.ext h⟩
  intro kernel
  obtain ⟨fork, mediate⟩ := (kernel_iff smallNull _ _).mp kernel
  obtain ⟨z, _, equaliser⟩ := kernel
  obtain ⟨_, rfl | rfl⟩ := K
  · -- The homomorphism 2 does not factor through {0}.
    obtain ⟨u, hu, _⟩ := mediate large double (isZero _ (by
      change ∀ x : ZMod 4, (2 * (2 * x) : ZMod 4) = 0
      decide))
    have value : Cyc.fn k (Cyc.fn u (1 : ZMod 4)) = (2 * 1 : ZMod 4) :=
      DFunLike.congr_fun (congrArg Cyc.fn hu) (1 : ZMod 4)
    rw [show Cyc.fn u (1 : ZMod 4) = 0 from Subsingleton.elim (α := ZMod 1) _ _, map_zero] at value
    exact (show (0 : ZMod 4) ≠ 2 * 1 by decide) value
  · -- A homomorphism from ℤ/4 with 2k = 0 is 0 or 2, and neither is monic.
    obtain ⟨a, rfl⟩ : ∃ a, k = times a := ⟨_, allTimes k⟩
    have cancel (i j : ZMod 4 →+ ZMod 4) (h : (times a).comp i = (times a).comp j) : i = j :=
      monic equaliser (Z := large) i j h
    have fork' : (times 2).comp (times a) = (times 0).comp (times a) :=
      AddMonoidHom.ext fun x => (zero _ fork x).trans (zero_mul _).symm
    rcases (forks.1 a).mp fork' with rfl | rfl
    · exact forks.2.1.2 (cancel _ _ forks.2.1.1)
    · exact forks.2.2.2 (cancel _ _ forks.2.2.1)

/-- cat.equaliser-examples.arrow-kernel, all claims of the definition. -/
theorem arrowKernel :
    (∀ {C : Type u} [Category.{v} C] {O O' : C}, Null O → Null O' → ∀ X Y : C,
      (∃ z : X ⟶ Y, Through O z) ∧ ∀ z z' : X ⟶ Y, Through O z → Through O' z' → z = z') ∧
    (∀ {C : Type u} [Category.{v} C] {O : C}, Null O → ∀ {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y),
      Kernel O k f ↔ Through O (k ≫ f) ∧
        ∀ (W : C) (s : W ⟶ X), Through O (s ≫ f) → ∃! u : W ⟶ K, u ≫ k = s) ∧
    (∀ {O A B : Pointed.{w}}, Null O → (∀ g : A ⟶ B, Through O g ↔ ∀ x, g.toFun x = B.point) ∧
      ∀ f : A ⟶ B, Kernel O (pointedIn f) f) ∧
    Null small ∧ ∀ (K : Two) (k : K ⟶ large), ¬ Kernel small k double :=
  ⟨zeroArrow, kernel_iff, fun h => ⟨pointedZero h, pointedExample h⟩, smallNull, noKernel⟩

end Kernels

section GroupKernels

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- cat.equaliser-examples.kernel.proof step 3. The source of the fork lies in any universe. -/
theorem kernelFactor (f : G →* H) {W : Type w} [Group W] (k : W →* G) (h : ∀ x, f (k x) = 1) :
    (∀ x, k x ∈ f.ker) ∧ ∃ u : W →* f.ker, (∀ x, (u x).1 = k x) ∧
      ∀ u' : W →* f.ker, (∀ x, (u' x).1 = k x) → u' = u := by
  have values (x : W) : k x ∈ f.ker := MonoidHom.mem_ker.mpr (h x)
  let u : W → f.ker := fun x => ⟨k x, values x⟩
  exact ⟨values, MonoidHom.mk' u fun x y => Subtype.ext (map_mul k x y), fun _ => rfl,
    fun u' hu' => MonoidHom.ext fun x => Subtype.ext (hu' x)⟩

/-- cat.equaliser-examples.kernel.proof step 5. The sources lie in any universes. -/
theorem ontoKernel (f : G →* H) {L : Type t} [Group L] (k : L →* G) (inj : Function.Injective k)
    (image : ∀ y, (∃ x, k x = y) ↔ f y = 1) :
    (∀ x, f (k x) = 1) ∧ ∀ {W : Type w} [Group W] (s : W →* G), (∀ x, f (s x) = 1) →
      ∃ u : W →* L, (∀ x, k (u x) = s x) ∧ ∀ u' : W →* L, (∀ x, k (u' x) = s x) → u' = u := by
  refine ⟨fun x => (image _).mp ⟨x, rfl⟩, fun {W} _ s hs => ?_⟩
  have solve (x : W) : ∃ y, k y = s x := (image _).mpr (hs x)
  choose u hu using solve
  refine ⟨MonoidHom.mk' u fun x y => inj ?_, hu, fun u' hu' => MonoidHom.ext fun x =>
    inj ((hu' x).trans (hu x).symm)⟩
  calc
    k (u (x * y)) = s (x * y) := hu _
    _ = s x * s y := map_mul s x y
    _ = k (u x) * k (u y) := by rw [hu, hu]
    _ = k (u x * u y) := (map_mul k _ _).symm

/-- The trivial homomorphism. -/
def trivialHom (A B : GrpCat.{w}) : A ⟶ B := GrpCat.ofHom 1

/-- cat.equaliser-examples.kernel.proof step 1. -/
theorem trivialThrough {E : GrpCat.{w}} (one : ∀ x : E, x = 1) (A B : GrpCat.{w}) :
    Null E ∧ Through E (trivialHom A B) ∧ ∀ z : A ⟶ B, Through E z → z = trivialHom A B := by
  have null : Null E := (trivialGroupExamples.1 E).2.2.mp one
  have through : Through E (trivialHom A B) :=
    ⟨trivialHom A E, trivialHom E B, GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)⟩
  exact ⟨null, through, fun z hz => (zeroArrow null null A B).2 z _ hz through⟩

/-- cat.equaliser-examples.kernel.proof steps 2 and 3. -/
theorem kernelEqualiser {A B : GrpCat.{w}} (f : A ⟶ B) :
    Equaliser (E := GrpCat.of f.hom.ker) (GrpCat.ofHom f.hom.ker.subtype) f (trivialHom A B) where
  fork := GrpCat.hom_ext (MonoidHom.ext fun x => MonoidHom.mem_ker.mp x.2)
  mediate S k h := by
    obtain ⟨_, u, values, only⟩ := kernelFactor f.hom k.hom fun x =>
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) x
    exact ⟨GrpCat.ofHom u, GrpCat.hom_ext (MonoidHom.ext values), fun u' hu' =>
      GrpCat.hom_ext (only u'.hom fun x => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hu') x)⟩

/-- cat.equaliser-examples.kernel.proof steps 4 and 5. -/
theorem equaliser_iff {L A B : GrpCat.{w}} (k : L ⟶ A) (f : A ⟶ B) :
    Equaliser k f (trivialHom A B) ↔
      Function.Injective k.hom ∧ ∀ y, (∃ x, k.hom x = y) ↔ f.hom y = 1 := by
  constructor
  · -- Step 4. The two equalisers factor through each other.
    intro h
    let i : GrpCat.of f.hom.ker ⟶ A := GrpCat.ofHom f.hom.ker.subtype
    have h' : Equaliser i f (trivialHom A B) := kernelEqualiser f
    obtain ⟨v, hv, _⟩ := h'.mediate L k h.fork
    obtain ⟨q, hq, _⟩ := h.mediate _ i h'.fork
    have one : q ≫ v = 𝟙 _ := monic h' _ _ (by rw [Category.assoc, hv, hq, Category.id_comp])
    have two : v ≫ q = 𝟙 _ := monic h _ _ (by rw [Category.assoc, hq, hv, Category.id_comp])
    have value (x : L) : k.hom x = (v.hom x).1 :=
      (DFunLike.congr_fun (congrArg GrpCat.Hom.hom hv) x).symm
    have back (x : L) : q.hom (v.hom x) = x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom two) x
    have there (y : f.hom.ker) : v.hom (q.hom y) = y :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom one) y
    refine ⟨fun x y e => ?_, fun y => ⟨?_, fun hy => ?_⟩⟩
    · have equal : v.hom x = v.hom y := Subtype.ext (by rw [← value, ← value, e])
      rw [← back x, equal, back]
    · rintro ⟨x, rfl⟩
      rw [value]
      exact MonoidHom.mem_ker.mp (v.hom x).2
    · refine ⟨q.hom ⟨y, MonoidHom.mem_ker.mpr hy⟩, ?_⟩
      rw [value, there]
  · rintro ⟨inj, image⟩
    obtain ⟨fork, factor⟩ := ontoKernel.{w, w, w, w} f.hom k.hom inj image
    refine ⟨GrpCat.hom_ext (MonoidHom.ext fork), fun S s hs => ?_⟩
    obtain ⟨u, values, only⟩ := factor s.hom fun x => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hs) x
    exact ⟨GrpCat.ofHom u, GrpCat.hom_ext (MonoidHom.ext values), fun u' hu' =>
      GrpCat.hom_ext (only u'.hom fun x => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hu') x)⟩

/-- The integers modulo 3, written multiplicatively. -/
def modThree : Multiplicative ℤ →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 3))

/-- The homomorphism `n ↦ 3n`. -/
def triple : Multiplicative ℤ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (3 : ℤ))

theorem modThree_iff (y : Multiplicative ℤ) : modThree y = 1 ↔ (3 : ℤ) ∣ y.toAdd :=
  ZMod.intCast_zmod_eq_zero_iff_dvd y.toAdd 3

/-- Tripling is injective, and its values are the multiples of 3. -/
theorem triple_onto : Function.Injective triple ∧ ∀ y, (∃ x, triple x = y) ↔ modThree y = 1 := by
  refine ⟨fun x y h => ?_, fun y => Iff.trans ?_ (modThree_iff y).symm⟩
  · have equal : (3 : ℤ) * x.toAdd = 3 * y.toAdd := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (by omega)
  · exact ⟨fun ⟨x, hx⟩ => ⟨x.toAdd, (congrArg Multiplicative.toAdd hx).symm⟩,
      fun ⟨n, hn⟩ => ⟨.ofAdd n, Multiplicative.toAdd.injective hn.symm⟩⟩

/-- cat.equaliser-examples.kernel.proof, all steps, and the example. -/
theorem kernel :
    (∀ {E : GrpCat.{w}}, (∀ x : E, x = 1) → ∀ A B : GrpCat.{w},
      Null E ∧ Through E (trivialHom A B) ∧ ∀ z : A ⟶ B, Through E z → z = trivialHom A B) ∧
    (∀ {A B : GrpCat.{w}} (f : A ⟶ B),
      Equaliser (E := GrpCat.of f.hom.ker) (GrpCat.ofHom f.hom.ker.subtype) f (trivialHom A B) ∧
      ∀ {E : GrpCat.{w}}, (∀ x : E, x = 1) →
        Kernel E (K := GrpCat.of f.hom.ker) (GrpCat.ofHom f.hom.ker.subtype) f) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) {W : Type w} [Group W] (k : W →* G),
      (∀ x, f (k x) = 1) → ∃ u : W →* f.ker, (∀ x, (u x).1 = k x) ∧
        ∀ u' : W →* f.ker, (∀ x, (u' x).1 = k x) → u' = u) ∧
    (∀ {L A B : GrpCat.{w}} (k : L ⟶ A) (f : A ⟶ B), Equaliser k f (trivialHom A B) ↔
      Function.Injective k.hom ∧ ∀ y, (∃ x, k.hom x = y) ↔ f.hom y = 1) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) {L : Type t} [Group L] (k : L →* G),
      Function.Injective k → (∀ y, (∃ x, k x = y) ↔ f y = 1) →
      ∀ {W : Type w} [Group W] (s : W →* G), (∀ x, f (s x) = 1) →
        ∃ u : W →* L, (∀ x, k (u x) = s x) ∧ ∀ u' : W →* L, (∀ x, k (u' x) = s x) → u' = u) ∧
    ((∀ y, y ∈ modThree.ker ↔ (3 : ℤ) ∣ y.toAdd) ∧
      (∀ n, (triple n).toAdd = 3 * n.toAdd) ∧
      Equaliser (GrpCat.ofHom triple) (GrpCat.ofHom modThree) (trivialHom _ _)) := by
  refine ⟨trivialThrough, fun {A B} f => ⟨kernelEqualiser f, fun one =>
    ⟨_, (trivialThrough one A B).2.1, kernelEqualiser f⟩⟩, fun f _ _ k h => (kernelFactor f k h).2,
    equaliser_iff, fun f _ _ k inj image => (ontoKernel f k inj image).2, ?_, fun _ => rfl, ?_⟩
  · exact fun y => MonoidHom.mem_ker.trans (modThree_iff y)
  · exact (equaliser_iff _ _).mpr triple_onto

end GroupKernels

/-! ### Spaces -/

section Spaces

variable {X : Type u} {Y : Type v} [TopologicalSpace X]

/-- cat.equaliser-examples.spaces.proof step 1. The sets `U ∩ E` with `U` open in `X`. -/
@[reducible] def cut (f g : X → Y) : TopologicalSpace (Agree f g) where
  IsOpen V := ∃ U : Set X, IsOpen U ∧ V = {x | x.1 ∈ U}
  isOpen_univ := ⟨Set.univ, isOpen_univ, rfl⟩
  isOpen_inter := by
    rintro _ _ ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
    exact ⟨U ∩ U', hU.inter hU', rfl⟩
  isOpen_sUnion := by
    intro S hS
    choose U hU same using hS
    refine ⟨⋃ V, ⋃ h, U V h, isOpen_iUnion fun V => isOpen_iUnion fun h => hU V h, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine exists_congr fun V => ⟨fun ⟨h, hx⟩ => ⟨h, ?_⟩, fun ⟨h, hx⟩ => ⟨h, ?_⟩⟩
    · rw [same V h] at hx
      exact hx
    · rw [same V h]
      exact hx

/-- cat.equaliser-examples.spaces.proof step 1. The inverse image of `U` is `U ∩ E`. -/
theorem cutIn (f g : X → Y) : @Continuous _ _ (cut f g) _ (Subtype.val : Agree f g → X) := by
  let _ := cut f g
  exact continuous_def.mpr fun U hU => ⟨U, hU, rfl⟩

/-- cat.equaliser-examples.spaces.proof step 3. The inverse image of `U ∩ E` is that of `U`. -/
theorem intoCut (f g : X → Y) {W : Type w} [TopologicalSpace W] (k : W → X) (hk : Continuous k)
    (u : W → Agree f g) (values : ∀ x, (u x).1 = k x) : @Continuous _ _ _ (cut f g) u := by
  let _ := cut f g
  refine continuous_def.mpr ?_
  rintro _ ⟨U, hU, rfl⟩
  have image : u ⁻¹' {x | x.1 ∈ U} = k ⁻¹' U := by
    ext x
    change (u x).1 ∈ U ↔ k x ∈ U
    rw [values]
  rw [image]
  exact continuous_def.mp hk U hU

/-- cat.equaliser-examples.spaces.proof steps 2 to 4. The source of the fork lies in any universe. -/
theorem spaceFactor (f g : X → Y) {W : Type w} [TopologicalSpace W] (k : W → X) (hk : Continuous k)
    (h : ∀ x, f (k x) = g (k x)) :
    ∃ u : W → Agree f g, (@Continuous _ _ _ (cut f g) u ∧ ∀ x, (u x).1 = k x) ∧
      ∀ u' : W → Agree f g, (∀ x, (u' x).1 = k x) → u' = u := by
  obtain ⟨u, values, only⟩ := lands f g k h
  exact ⟨u, ⟨intoCut f g k hk u values, values⟩, only⟩

/-- The agreement set with the subspace topology, as an object. -/
def agreeTop {A B : TopCat.{w}} (f g : A ⟶ B) : TopCat.{w} :=
  @TopCat.of (Agree (fun x => f x) (fun x => g x)) (cut _ _)

def agreeTopIn {A B : TopCat.{w}} (f g : A ⟶ B) : agreeTop f g ⟶ A :=
  letI := cut (fun x => f x) (fun x => g x)
  TopCat.ofHom ⟨Subtype.val, cutIn _ _⟩

theorem spaceEqualiser {A B : TopCat.{w}} (f g : A ⟶ B) : Equaliser (agreeTopIn f g) f g where
  fork := ConcreteCategory.hom_ext _ _ fun x => x.2
  mediate S k h := by
    let _ := cut (fun x => f x) (fun x => g x)
    obtain ⟨u, ⟨continuous, values⟩, only⟩ := spaceFactor (fun x => f x) (fun x => g x) (fun x => k x)
      k.hom.continuous fun x => ConcreteCategory.congr_hom h x
    exact ⟨TopCat.ofHom ⟨u, continuous⟩, ConcreteCategory.hom_ext _ _ values, fun u' hu' =>
      ConcreteCategory.hom_ext _ _ (congrFun (only (fun x => u' x) fun x => ConcreteCategory.congr_hom hu' x))⟩

/-- cat.equaliser-examples.spaces.proof, the last paragraph. With more open sets the inclusion is still
continuous, but the inclusion of the subspace has only the identity as a factor, and this is not
continuous. -/
theorem finer (f g : X → Y) (T : TopologicalSpace (Agree f g))
    (more : ∀ V, IsOpen[cut f g] V → IsOpen[T] V) (V : Set (Agree f g)) (hV : IsOpen[T] V)
    (new : ¬ IsOpen[cut f g] V) :
    @Continuous _ _ T _ (Subtype.val : Agree f g → X) ∧
      ∀ u : Agree f g → Agree f g, (∀ x, (u x).1 = x.1) → (∀ x, u x = x) ∧ ¬ @Continuous _ _ (cut f g) T u := by
  constructor
  · let _ := T
    exact continuous_def.mpr fun U hU => more _ ⟨U, hU, rfl⟩
  · intro u hu
    have same (x) : u x = x := Subtype.ext (hu x)
    refine ⟨same, fun h => new ?_⟩
    have back : u ⁻¹' V = V := Set.ext fun x => by
      change u x ∈ V ↔ x ∈ V
      rw [same]
    rw [← back]
    let _ := cut f g
    exact @Continuous.isOpen_preimage _ _ _ T u h V hV

/-- cat.equaliser-examples.spaces, the example. -/
theorem halfLine :
    (∀ x : ℝ, x = |x| ↔ 0 ≤ x) ∧
    IsOpen[cut (fun x : ℝ => x) fun x => |x|] {x | 0 ≤ x.1 ∧ x.1 < 1} ∧
    ¬ IsOpen {x : ℝ | 0 ≤ x ∧ x < 1} := by
  have half (x : ℝ) : x = |x| ↔ 0 ≤ x := eq_comm.trans abs_eq_self
  refine ⟨half, ⟨Set.Ioo (-1) 1, isOpen_Ioo, ?_⟩, fun h => ?_⟩
  · ext ⟨x, hx⟩
    have positive : 0 ≤ x := (half x).mp hx
    exact ⟨fun h => ⟨lt_of_lt_of_le (by norm_num) positive, h.2⟩, fun h => ⟨positive, h.2⟩⟩
  · obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp h 0 ⟨le_rfl, one_pos⟩
    have near : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have := (ball near).1
    linarith

/-- cat.equaliser-examples.spaces.proof, all steps, the last paragraph and the example. -/
theorem spaces :
    (∀ {X : Type u} {Y : Type v} [TopologicalSpace X] (f g : X → Y),
      (∀ V, IsOpen[cut f g] V ↔ ∃ U : Set X, IsOpen U ∧ V = {x | x.1 ∈ U}) ∧
      @Continuous _ _ (cut f g) _ (Subtype.val : Agree f g → X) ∧
      ∀ {W : Type w} [TopologicalSpace W] (k : W → X), Continuous k → (∀ x, f (k x) = g (k x)) →
        ∃ u : W → Agree f g, (@Continuous _ _ _ (cut f g) u ∧ ∀ x, (u x).1 = k x) ∧
          ∀ u' : W → Agree f g, (∀ x, (u' x).1 = k x) → u' = u) ∧
    (∀ {A B : TopCat.{w}} (f g : A ⟶ B), Equaliser (agreeTopIn f g) f g) ∧ HasEqualisers TopCat.{w} ∧
    (∀ x : ℝ, x = |x| ↔ 0 ≤ x) ∧
    IsOpen[cut (fun x : ℝ => x) fun x => |x|] {x | 0 ≤ x.1 ∧ x.1 < 1} ∧
    ¬ IsOpen {x : ℝ | 0 ≤ x ∧ x < 1} :=
  ⟨fun f g => ⟨fun _ => Iff.rfl, cutIn f g, fun k hk h => spaceFactor f g k hk h⟩, spaceEqualiser,
    fun _ _ f g => ⟨_, _, spaceEqualiser f g⟩, halfLine⟩

end Spaces

/-! ### Sets with an idempotent -/

section Idempotents

variable {X : Type u} {Y : Type v} {p : X → X} {q : Y → Y} {f g : X → Y}

/-- cat.equaliser-examples.idempotents.proof step 1. Both maps commute with `p` and `q`. -/
theorem preserved (hf : Commutes p q f) (hg : Commutes p q g) (x : X) (hx : f x = g x) :
    f (p x) = g (p x) := by
  calc
    f (p x) = q (f x) := congrFun hf x
    _ = q (g x) := by rw [hx]
    _ = g (p x) := (congrFun hg x).symm

/-- The function `p` on the agreement set. -/
def restrict (hf : Commutes p q f) (hg : Commutes p q g) : Agree f g → Agree f g :=
  fun x => ⟨p x.1, preserved hf hg x.1 x.2⟩

/-- cat.equaliser-examples.idempotents.proof steps 2 to 4. The source of the fork lies in any universe.
Idempotence is used only in the first clause. -/
theorem selfMapFactor (hf : Commutes p q f) (hg : Commutes p q g) :
    (p ∘ p = p → restrict hf hg ∘ restrict hf hg = restrict hf hg) ∧
    Commutes (restrict hf hg) p Subtype.val ∧
    ∀ {W : Type w} (r : W → W) (k : W → X), Commutes r p k → (∀ x, f (k x) = g (k x)) →
      ∃ u : W → Agree f g, (Commutes r (restrict hf hg) u ∧ ∀ x, (u x).1 = k x) ∧
        ∀ u' : W → Agree f g, (∀ x, (u' x).1 = k x) → u' = u := by
  refine ⟨fun idem => funext fun x => Subtype.ext (congrFun idem x.1), rfl, fun r k hk h => ?_⟩
  obtain ⟨u, values, only⟩ := lands f g k h
  refine ⟨u, ⟨funext fun x => Subtype.ext ?_, values⟩, only⟩
  calc
    (u (r x)).1 = k (r x) := values _
    _ = p (k x) := congrFun hk x
    _ = (restrict hf hg (u x)).1 := congrArg p (values x).symm

/-- The agreement set with the restricted idempotent, as an object. -/
def agreeIdem {A B : IdemSet.{w}} (f g : A ⟶ B) : IdemSet.{w} :=
  ⟨Agree (IdemSet.fn f) (IdemSet.fn g), restrict (Arrow.adm f) (Arrow.adm g),
    (selfMapFactor.{w, w, w} (Arrow.adm f) (Arrow.adm g)).1 A.idem⟩

def agreeIdemIn {A B : IdemSet.{w}} (f g : A ⟶ B) : agreeIdem f g ⟶ A :=
  (⟨Subtype.val, rfl⟩ : Arrow _ (agreeIdem f g) A)

theorem idemEqualiser {A B : IdemSet.{w}} (f g : A ⟶ B) : Equaliser (agreeIdemIn f g) f g where
  fork := Arrow.eq fun x => x.2
  mediate S k h := by
    obtain ⟨u, ⟨law, values⟩, only⟩ := (selfMapFactor.{w, w, w} (Arrow.adm f) (Arrow.adm g)).2.2 S.e
      (IdemSet.fn k) (Arrow.adm k) fun x => congrFun (congrArg IdemSet.fn h) x
    exact ⟨⟨u, law⟩, Arrow.eq values, fun u' hu' =>
      Arrow.eq (congrFun (only (IdemSet.fn u') fun x => congrFun (congrArg IdemSet.fn hu') x))⟩

/-- cat.equaliser-examples.idempotents.proof, all steps, the last remark, and the example. The elements
1, 2, 3 are `0, 1, 2`. -/
theorem idempotents :
    (∀ {X : Type u} {Y : Type v} {p : X → X} {q : Y → Y} {f g : X → Y} (hf : Commutes p q f)
      (hg : Commutes p q g),
      (∀ x, f x = g x → f (p x) = g (p x)) ∧ (∀ x, (restrict hf hg x).1 = p x.1) ∧
      (p ∘ p = p → restrict hf hg ∘ restrict hf hg = restrict hf hg) ∧
      Commutes (restrict hf hg) p Subtype.val ∧
      ∀ {W : Type w} (r : W → W) (k : W → X), Commutes r p k → (∀ x, f (k x) = g (k x)) →
        ∃ u : W → Agree f g, (Commutes r (restrict hf hg) u ∧ ∀ x, (u x).1 = k x) ∧
          ∀ u' : W → Agree f g, (∀ x, (u' x).1 = k x) → u' = u) ∧
    (∀ {A B : IdemSet.{w}} (f g : A ⟶ B), Equaliser (agreeIdemIn f g) f g) ∧
    HasEqualisers IdemSet.{w} ∧
    (let p : Fin 3 → Fin 3 := ![0, 0, 2]
      let f : Fin 3 → Fin 2 := ![0, 0, 1]
      let g : Fin 3 → Fin 2 := fun _ => 0
      p ∘ p = p ∧ Commutes p (fun y => y) f ∧ Commutes p (fun y => y) g ∧
      (∀ x, f x = g x ↔ x = 0 ∨ x = 1) ∧ p 0 = 0 ∧ p 1 = 0 ∧ p 1 ≠ 1) :=
  ⟨fun hf hg => ⟨preserved hf hg, fun _ => rfl, selfMapFactor hf hg⟩, idemEqualiser,
    fun _ _ f g => ⟨_, _, idemEqualiser f g⟩,
    ⟨funext (by decide), funext (by decide), rfl, by decide, rfl, rfl, by decide⟩⟩

end Idempotents

/-! ### Arrow categories and slices -/

section ArrowsAndSlices

variable {C : Type u} [Category.{v} C]

/-- cat.equaliser-examples.arrows-and-slices.proof step 1. -/
theorem between {X Y W Z A B : C} {f : X ⟶ Y} {g : W ⟶ Z} {j j' : X ⟶ W} {k k' : Y ⟶ Z}
    (hs : f ≫ k = j ≫ g) (hs' : f ≫ k' = j' ≫ g) {a : A ⟶ X} {b : B ⟶ Y} (ha : a ≫ j = a ≫ j')
    (hb : Equaliser b k k') : ∃! h : A ⟶ B, h ≫ b = a ≫ f := by
  refine hb.mediate A (a ≫ f) ?_
  calc
    (a ≫ f) ≫ k = a ≫ j ≫ g := by rw [Category.assoc, hs]
    _ = (a ≫ j) ≫ g := (Category.assoc _ _ _).symm
    _ = (a ≫ j') ≫ g := by rw [ha]
    _ = a ≫ j' ≫ g := Category.assoc _ _ _
    _ = (a ≫ f) ≫ k' := by rw [Category.assoc, hs']

/-- cat.equaliser-examples.arrows-and-slices.proof steps 2 and 3. -/
theorem squareEqualiser {f g : Ar C} (s s' : f ⟶ g) {A B : C} {a : A ⟶ f.src} {b : B ⟶ f.tar}
    (ha : Equaliser a (Sq.j s) (Sq.j s')) (hb : Equaliser b (Sq.k s) (Sq.k s')) (h : A ⟶ B)
    (hh : h ≫ b = a ≫ f.arr) :
    Equaliser (C := Ar C) (E := ⟨A, B, h⟩) (⟨a, b, hh⟩ : Sq ⟨A, B, h⟩ f) s s' := by
  refine ⟨Sq.eq ha.fork hb.fork, fun T r fork => ?_⟩
  -- Step 2. One factor in each entry.
  obtain ⟨u, hu, onlyu⟩ := ha.mediate T.src (Sq.j r) (congrArg Sq.j fork)
  obtain ⟨w, hw, onlyw⟩ := hb.mediate T.tar (Sq.k r) (congrArg Sq.k fork)
  -- Step 3. Cancel `b`.
  have square : T.arr ≫ w = u ≫ h := by
    refine monic hb _ _ ?_
    calc
      (T.arr ≫ w) ≫ b = T.arr ≫ Sq.k r := by rw [Category.assoc, hw]
      _ = Sq.j r ≫ f.arr := Sq.comm r
      _ = (u ≫ a) ≫ f.arr := by rw [hu]
      _ = u ≫ h ≫ b := by rw [Category.assoc, hh]
      _ = (u ≫ h) ≫ b := (Category.assoc _ _ _).symm
  exact ⟨⟨u, w, square⟩, Sq.eq hu hw, fun m hm =>
    Sq.eq (onlyu (Sq.j m) (congrArg Sq.j hm)) (onlyw (Sq.k m) (congrArg Sq.k hm))⟩

/-- cat.equaliser-examples.arrows-and-slices.proof step 4. -/
theorem sliceEqualiser {X : C} {f g : Sl X} (s s' : f ⟶ g) {E : C} {e : E ⟶ f.dom}
    (he : Equaliser e (Tri.mid s) (Tri.mid s')) :
    Equaliser (C := Sl X) (E := ⟨E, e ≫ f.arr⟩) (⟨e, rfl⟩ : Tri ⟨E, e ≫ f.arr⟩ f) s s' := by
  refine ⟨Tri.eq he.fork, fun D r fork => ?_⟩
  obtain ⟨u, hu, only⟩ := he.mediate D.dom (Tri.mid r) (congrArg Tri.mid fork)
  have triangle : u ≫ e ≫ f.arr = D.arr := by
    calc
      u ≫ e ≫ f.arr = (u ≫ e) ≫ f.arr := (Category.assoc _ _ _).symm
      _ = Tri.mid r ≫ f.arr := by rw [hu]
      _ = D.arr := Tri.comm r
  exact ⟨⟨u, triangle⟩, Tri.eq hu, fun m hm => Tri.eq (only (Tri.mid m) (congrArg Tri.mid hm))⟩

/-- cat.equaliser-examples.arrows-and-slices.proof step 5. -/
theorem allArrows (all : HasEqualisers C) : HasEqualisers (Ar C) ∧ ∀ X : C, HasEqualisers (Sl X) := by
  refine ⟨fun f g s s' => ?_, fun X f g s s' => ?_⟩
  · obtain ⟨A, a, ha⟩ := all _ _ (Sq.j s) (Sq.j s')
    obtain ⟨B, b, hb⟩ := all _ _ (Sq.k s) (Sq.k s')
    obtain ⟨h, hh, _⟩ := between (Sq.comm s) (Sq.comm s') ha.fork hb
    exact ⟨_, _, squareEqualiser s s' ha hb h hh⟩
  · obtain ⟨E, e, he⟩ := all _ _ (Tri.mid s) (Tri.mid s')
    exact ⟨_, _, sliceEqualiser s s' he⟩

/-- cat.equaliser-examples.arrows-and-slices.proof, all steps. -/
theorem arrowsAndSlices :
    (∀ {C : Type u} [Category.{v} C],
      (∀ {f g : Ar C} (s s' : f ⟶ g) {A B : C} {a : A ⟶ f.src} {b : B ⟶ f.tar},
        Equaliser a (Sq.j s) (Sq.j s') → Equaliser b (Sq.k s) (Sq.k s') →
        ∃! h : A ⟶ B, ∃ hh : h ≫ b = a ≫ f.arr,
          Equaliser (C := Ar C) (E := ⟨A, B, h⟩) (⟨a, b, hh⟩ : Sq ⟨A, B, h⟩ f) s s') ∧
      (∀ {f g : Ar C} (s s' : f ⟶ g) {A B : C} {a : A ⟶ f.src} {b : B ⟶ f.tar},
        Equaliser a (Sq.j s) (Sq.j s') → Equaliser b (Sq.k s) (Sq.k s') →
        ∃! h : A ⟶ B, h ≫ b = a ≫ f.arr) ∧
      (∀ {X : C} {f g : Sl X} (s s' : f ⟶ g) {E : C} {e : E ⟶ f.dom},
        Equaliser e (Tri.mid s) (Tri.mid s') →
        Equaliser (C := Sl X) (E := ⟨E, e ≫ f.arr⟩) (⟨e, rfl⟩ : Tri ⟨E, e ≫ f.arr⟩ f) s s') ∧
      (HasEqualisers C → HasEqualisers (Ar C) ∧ ∀ X : C, HasEqualisers (Sl X))) ∧
    HasEqualisers (Ar (Type w)) ∧ ∀ X : Type w, HasEqualisers (Sl X) := by
  have sets : HasEqualisers (Type w) := Equalisers.allExamples.{w, 0, 0}.2.1
  refine ⟨⟨fun {f g} s s' {A B a b} ha hb => ?_, fun {f g} s s' {A B a b} ha hb =>
    between (Sq.comm s) (Sq.comm s') ha.fork hb, sliceEqualiser, allArrows⟩, allArrows sets⟩
  obtain ⟨h, hh, only⟩ := between (Sq.comm s) (Sq.comm s') ha.fork hb
  exact ⟨h, ⟨hh, squareEqualiser s s' ha hb h hh⟩, fun h' ⟨hh', _⟩ => only h' hh'⟩

end ArrowsAndSlices

/-! ### The exercise -/

section Exercise

/-- x.cat.equaliser-examples.three-categories.solution, part (b), read on elements. The sets `P` and `Q`
of the test object lie in any universes. -/
theorem squaresOfSets {X Y W Z : Type u} {f : X → Y} {g : W → Z} {j j' : X → W} {k k' : Y → Z}
    (hs : ∀ x, k (f x) = g (j x)) (hs' : ∀ x, k' (f x) = g (j' x)) :
    ∃ h : Agree j j' → Agree k k', (∀ x, (h x).1 = f x.1) ∧
      ∀ {P : Type v} {Q : Type w} (d : P → Q) (r : P → X) (s : Q → Y), (∀ x, s (d x) = f (r x)) →
        (∀ x, j (r x) = j' (r x)) → (∀ y, k (s y) = k' (s y)) →
        ∃ (m : P → Agree j j') (n : Q → Agree k k'),
          ((∀ x, n (d x) = h (m x)) ∧ (∀ x, (m x).1 = r x) ∧ ∀ y, (n y).1 = s y) ∧
          (∀ m' : P → Agree j j', (∀ x, (m' x).1 = r x) → m' = m) ∧
          ∀ n' : Q → Agree k k', (∀ y, (n' y).1 = s y) → n' = n := by
  -- The function `f` maps the first set into the second.
  have inside (x : X) (hx : j x = j' x) : k (f x) = k' (f x) := by
    calc
      k (f x) = g (j x) := hs x
      _ = g (j' x) := by rw [hx]
      _ = k' (f x) := (hs' x).symm
  refine ⟨fun x => ⟨f x.1, inside x.1 x.2⟩, fun _ => rfl, fun d r s hd hr hk => ?_⟩
  obtain ⟨m, hm, onlym⟩ := lands j j' r hr
  obtain ⟨n, hn, onlyn⟩ := lands k k' s hk
  refine ⟨m, n, ⟨fun x => Subtype.ext ?_, hm, hn⟩, onlym, onlyn⟩
  calc
    (n (d x)).1 = s (d x) := hn _
    _ = f (r x) := hd x
    _ = f (m x).1 := by rw [hm]

/-- x.cat.equaliser-examples.three-categories.solution, part (c), read on elements. -/
theorem trianglesOfSets {X A B : Type u} {f : A → X} {g : B → X} {j j' : A → B}
    (hs : ∀ x, g (j x) = f x) (hs' : ∀ x, g (j' x) = f x) :
    (∀ x : Agree j j', g (j x.1) = f x.1 ∧ g (j' x.1) = f x.1) ∧
    ∀ {D : Type v} (d : D → X) (w : D → A), (∀ z, f (w z) = d z) → (∀ z, j (w z) = j' (w z)) →
      ∃ m : D → Agree j j', ((∀ z, f (m z).1 = d z) ∧ ∀ z, (m z).1 = w z) ∧
        ∀ m' : D → Agree j j', (∀ z, (m' z).1 = w z) → m' = m := by
  refine ⟨fun x => ⟨hs _, hs' _⟩, fun d w hd hw => ?_⟩
  obtain ⟨m, hm, only⟩ := lands j j' w hw
  refine ⟨m, ⟨fun z => ?_, hm⟩, only⟩
  calc
    f (m z).1 = f (w z) := by rw [hm]
    _ = d z := hd z

/-- Part (b) in the arrow category. The object is the restriction of `f` to the two agreement sets. -/
theorem setSquares {f g : Ar (Type u)} (s s' : f ⟶ g) :
    ∃ (h : Agree (⇑(Sq.j s)) (⇑(Sq.j s')) → Agree (⇑(Sq.k s)) (⇑(Sq.k s')))
      (e : EndsExamples.fnAr h ⟶ f), (∀ x, (h x).1 = f.arr x.1) ∧ (∀ x, Sq.j e x = x.1) ∧
      (∀ y, Sq.k e y = y.1) ∧ Equaliser e s s' := by
  obtain ⟨h, values, factor⟩ := squaresOfSets.{u, u, u} (f := ⇑f.arr) (g := ⇑g.arr) (j := ⇑(Sq.j s))
    (j' := ⇑(Sq.j s')) (k := ⇑(Sq.k s)) (k' := ⇑(Sq.k s')) (types_congr_hom (Sq.comm s))
    (types_congr_hom (Sq.comm s'))
  refine ⟨h, (⟨↾Subtype.val, ↾Subtype.val, ConcreteCategory.hom_ext _ _ values⟩ : Sq (EndsExamples.fnAr h) f),
    values, fun _ => rfl, fun _ => rfl, Sq.eq (ConcreteCategory.hom_ext _ _ fun x => x.2)
      (ConcreteCategory.hom_ext _ _ fun y => y.2), fun T r fork => ?_⟩
  obtain ⟨m, n, ⟨square, hm, hn⟩, onlym, onlyn⟩ := factor ⇑T.arr ⇑(Sq.j r) ⇑(Sq.k r)
    (types_congr_hom (Sq.comm r)) (types_congr_hom (congrArg Sq.j fork)) (types_congr_hom (congrArg Sq.k fork))
  exact ⟨⟨↾m, ↾n, ConcreteCategory.hom_ext _ _ square⟩, Sq.eq (ConcreteCategory.hom_ext _ _ hm)
    (ConcreteCategory.hom_ext _ _ hn), fun e he => Sq.eq
      (ConcreteCategory.hom_ext _ _ (congrFun (onlym ⇑(Sq.j e) (types_congr_hom (congrArg Sq.j he)))))
      (ConcreteCategory.hom_ext _ _ (congrFun (onlyn ⇑(Sq.k e) (types_congr_hom (congrArg Sq.k he)))))⟩

/-- Part (c) in the slice. The object is the restriction of `f` to the agreement set. -/
theorem setTriangles {X : Type u} {f g : Sl X} (s s' : f ⟶ g) :
    ∃ e : (⟨Agree (⇑(Tri.mid s)) (⇑(Tri.mid s')), ↾fun x => f.arr x.1⟩ : Sl X) ⟶ f,
      (∀ x, Tri.mid e x = x.1) ∧ Equaliser e s s' := by
  obtain ⟨_, factor⟩ := trianglesOfSets.{u, u} (f := ⇑f.arr) (g := ⇑g.arr) (j := ⇑(Tri.mid s))
    (j' := ⇑(Tri.mid s')) (types_congr_hom (Tri.comm s)) (types_congr_hom (Tri.comm s'))
  refine ⟨(⟨↾Subtype.val, rfl⟩ : Tri (⟨Agree (⇑(Tri.mid s)) (⇑(Tri.mid s')), ↾fun x => f.arr x.1⟩ : Sl X) f),
    fun _ => rfl, Tri.eq (ConcreteCategory.hom_ext _ _ fun x => x.2), fun D r fork => ?_⟩
  obtain ⟨m, ⟨triangle, hm⟩, only⟩ := factor ⇑D.arr ⇑(Tri.mid r) (types_congr_hom (Tri.comm r))
    (types_congr_hom (congrArg Tri.mid fork))
  exact ⟨⟨↾m, ConcreteCategory.hom_ext _ _ triangle⟩, Tri.eq (ConcreteCategory.hom_ext _ _ hm), fun e he =>
    Tri.eq (ConcreteCategory.hom_ext _ _
      (congrFun (only ⇑(Tri.mid e) (types_congr_hom (congrArg Tri.mid he)))))⟩

/-- x.cat.equaliser-examples.three-categories.solution, parts (a), (b) and (c). -/
theorem threeCategories :
    ((∀ {A B : IdemSet.{u}} (f g : A ⟶ B), Equaliser (agreeIdemIn f g) f g) ∧ HasEqualisers IdemSet.{u}) ∧
    ((∀ {f g : Ar (Type u)} (s s' : f ⟶ g),
      ∃ (h : Agree (⇑(Sq.j s)) (⇑(Sq.j s')) → Agree (⇑(Sq.k s)) (⇑(Sq.k s')))
        (e : EndsExamples.fnAr h ⟶ f), (∀ x, (h x).1 = f.arr x.1) ∧ (∀ x, Sq.j e x = x.1) ∧
        (∀ y, Sq.k e y = y.1) ∧ Equaliser e s s') ∧ HasEqualisers (Ar (Type u))) ∧
    (∀ {X : Type u} {f g : Sl X} (s s' : f ⟶ g),
      ∃ e : (⟨Agree (⇑(Tri.mid s)) (⇑(Tri.mid s')), ↾fun x => f.arr x.1⟩ : Sl X) ⟶ f,
        (∀ x, Tri.mid e x = x.1) ∧ Equaliser e s s') ∧ ∀ X : Type u, HasEqualisers (Sl X) := by
  refine ⟨⟨idemEqualiser, fun _ _ f g => ⟨_, _, idemEqualiser f g⟩⟩, ⟨setSquares, fun _ _ s s' => ?_⟩,
    setTriangles, fun _ _ _ s s' => ?_⟩
  · obtain ⟨_, e, _, _, _, he⟩ := setSquares s s'
    exact ⟨_, e, he⟩
  · obtain ⟨e, _, he⟩ := setTriangles s s'
    exact ⟨_, e, he⟩

end Exercise

end Arche.Lessons.Category.EqualiserExamples
