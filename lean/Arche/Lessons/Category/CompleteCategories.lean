import Arche.Lessons.Category.FiniteLimits
import Arche.Lessons.Category.SetsWithProperty
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
Which standard categories are complete (issue 515). In Lean, `f ≫ g` is the prose `g ∘ f`. Limits are
those of `Universal`. The products and equalisers are written out or come from earlier certificates.
Mathlib's limits, its instances `HasLimits`, its limits of algebras and spaces, and its complete lattices
are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CompleteCategories

open scoped Topology
open CategoryTheory Arche.Lessons.Category.Universal FamiliarLimits FiniteLimits
open Equalisers (HasEqualisers)
open FiniteProducts (HasBinaryProducts)
open EqualiserExamples (Agree lands agreeGroup groupFactor groupEqualiser monEqualiser cut)
open OneObjectMonoids (Mon MonoidMap)
open PullbackLaws (Cor CorEdge corner)

universe v u w t s

/-! ### cat.complete.algebras, products -/

section Products

/-- cat.complete.algebras.proof step 1. The laws of a monoid hold at each index. -/
@[reducible] def productMonoid {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)] :
    Monoid (∀ j, M j) where
  mul x y := fun j => x j * y j
  one := fun _ => 1
  mul_assoc x y z := funext fun j => mul_assoc (x j) (y j) (z j)
  one_mul x := funext fun j => one_mul (x j)
  mul_one x := funext fun j => mul_one (x j)
  npow n x := fun j => x j ^ n
  npow_zero x := funext fun j => pow_zero (x j)
  npow_succ n x := funext fun j => pow_succ (x j) n

/-- The projections are homomorphisms, by the definition of the operation. -/
def monoidProjection {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)] (k : J) :
    letI := productMonoid M; MonoidMap (∀ j, M j) (M k) :=
  letI := productMonoid M
  ⟨fun x => x k, fun _ _ => rfl, rfl⟩

/-- cat.complete.algebras.proof step 1, for monoids and index sets in any universes. -/
theorem monoidPairing {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)] {W : Type s} [Monoid W]
    (a : ∀ j, MonoidMap W (M j)) :
    letI := productMonoid M
    ∃! u : MonoidMap W (∀ j, M j), ∀ k, (monoidProjection M k).after u = a k := by
  let _ := productMonoid M
  -- The only candidate.
  obtain ⟨u, hu, only⟩ := FamilyProducts.setPairing fun j => (a j).val
  have value (x : W) (j : J) : u x j = (a j).val x := congrFun (hu j) x
  -- It is a homomorphism, checked at each coordinate.
  refine ⟨⟨u, fun x y => funext fun j => ?_, funext fun j => ?_⟩,
    fun k => MonoidMap.ext fun x => value x k, fun u' hu' => MonoidMap.ext fun x => ?_⟩
  · calc
      u (x * y) j = (a j).val (x * y) := value _ j
      _ = (a j).val x * (a j).val y := (a j).product x y
      _ = u x j * u y j := by rw [value, value]
  · exact (value 1 j).trans (a j).unit
  · exact congrFun (only u'.val fun k => congrArg MonoidMap.val (hu' k)) x

/-- The product as an object. -/
def productMon {J : Type u} (M : J → Mon.{u}) : Mon.{u} :=
  @Mon.mk (∀ j, (M j).carrier) (productMonoid _)

theorem monProduct {J : Type u} (M : J → Mon.{u}) :
    FamilyProduct (C := Mon.{u}) (P := productMon M) (X := M)
      (fun k => monoidProjection (fun j => (M j).carrier) k) :=
  fun _ a => monoidPairing (fun j => (M j).carrier) a

/-- grp.products.product-universal-property-family, for groups in any universes. -/
theorem groupPairing {J : Type w} (G : J → Type v) [∀ j, Group (G j)] {K : Type s} [Group K]
    (a : ∀ j, K →* G j) :
    ∃! u : K →* (∀ j, G j), ∀ k, (Pi.evalMonoidHom G k).comp u = a k := by
  obtain ⟨u, hu, only⟩ := FamilyProducts.setPairing fun j => (a j : K → G j)
  have value (x : K) (j : J) : u x j = a j x := congrFun (hu j) x
  refine ⟨MonoidHom.mk' u fun x y => funext fun j => ?_, fun k => MonoidHom.ext fun x => value x k,
    fun u' hu' => MonoidHom.ext fun x => ?_⟩
  · calc
      u (x * y) j = a j (x * y) := value _ j
      _ = a j x * a j y := map_mul (a j) x y
      _ = u x j * u y j := by rw [value, value]
  · exact congrFun (only u' fun k => funext fun y => DFunLike.congr_fun (hu' k) y) x

theorem grpProduct {J : Type u} (G : J → GrpCat.{u}) :
    FamilyProduct (P := GrpCat.of (∀ j, G j)) (X := G)
      (fun k => GrpCat.ofHom (Pi.evalMonoidHom (fun j => G j) k)) := by
  intro S a
  obtain ⟨u, hu, only⟩ := groupPairing (fun j => G j) fun j => (a j).hom
  exact ⟨GrpCat.ofHom u, fun k => GrpCat.hom_ext (hu k), fun u' hu' =>
    GrpCat.hom_ext (only u'.hom fun k => congrArg GrpCat.Hom.hom (hu' k))⟩

/-- cat.complete.algebras.proof step 2. The law `xy = yx` holds index by index. -/
@[reducible] def abelianProduct {J : Type w} (A : J → Type v) [∀ j, CommGroup (A j)] :
    CommGroup (∀ j, A j) :=
  { (inferInstance : Group (∀ j, A j)) with
    mul_comm := fun x y => funext fun j => mul_comm (x j) (y j) }

/-- cat.complete.algebras.proof step 2. The property tested with all groups holds for the abelian ones. -/
theorem abProduct {J : Type u} (A : J → CommGrpCat.{u}) :
    letI := abelianProduct fun j => A j
    FamilyProduct (P := CommGrpCat.of (∀ j, A j)) (X := A)
      (fun k => CommGrpCat.ofHom (Pi.evalMonoidHom (fun j => A j) k)) := by
  intro S a
  obtain ⟨u, hu, only⟩ := groupPairing (fun j => A j) fun j => (a j).hom
  exact ⟨CommGrpCat.ofHom u, fun k => CommGrpCat.hom_ext (hu k), fun u' hu' =>
    CommGrpCat.hom_ext (only u'.hom fun k => congrArg CommGrpCat.Hom.hom (hu' k))⟩

/-- The product of rings as an object, with its projections. -/
def productRng {J : Type u} (R : J → RingCat.{u}) : RingCat.{u} :=
  @RingCat.of (∀ j, R j) (FamilyProducts.productRing fun j => R j)

def ringLeg {J : Type u} (R : J → RingCat.{u}) (k : J) : productRng R ⟶ R k :=
  @RingCat.ofHom _ _ (FamilyProducts.productRing fun j => R j) _
    (FamilyProducts.ringProjection (fun j => R j) k)

theorem rngProduct {J : Type u} (R : J → RingCat.{u}) : FamilyProduct (ringLeg R) :=
  FamilyProducts.ringProduct R

/-- The product of commutative rings, by cat.families.rings-and-spaces. -/
@[reducible] def productCommRing {J : Type w} (R : J → Type v) [∀ j, CommRing (R j)] :
    CommRing (∀ j, R j) :=
  { FamilyProducts.productRing R with
    mul_comm := fun x y => funext fun j => mul_comm (x j) (y j) }

def productCommRng {J : Type u} (R : J → CommRingCat.{u}) : CommRingCat.{u} :=
  @CommRingCat.of (∀ j, R j) (productCommRing fun j => R j)

def commRingLeg {J : Type u} (R : J → CommRingCat.{u}) (k : J) : productCommRng R ⟶ R k :=
  @CommRingCat.ofHom _ _ (productCommRing fun j => R j) _
    (FamilyProducts.ringProjection (fun j => R j) k)

theorem commRingProduct {J : Type u} (R : J → CommRingCat.{u}) : FamilyProduct (commRingLeg R) := by
  intro S a
  obtain ⟨u, hu, only⟩ := FamilyProducts.ringPairing (fun j => R j) fun j => (a j).hom
  exact ⟨@CommRingCat.ofHom _ _ _ (productCommRing fun j => R j) u,
    fun k => CommRingCat.hom_ext (hu k), fun u' hu' =>
    CommRingCat.hom_ext (only u'.hom fun k => congrArg CommRingCat.Hom.hom (hu' k))⟩

end Products

/-! ### cat.complete.algebras, equalisers -/

section AbelianEqualisers

/-- cat.complete.algebras.proof step 2. A subgroup of an abelian group is abelian, and the property
tested with all groups holds for the abelian ones. -/
theorem abEqualiser {A B : CommGrpCat.{u}} (f g : A ⟶ B) :
    Equaliser (E := CommGrpCat.of (agreeGroup f.hom g.hom))
      (CommGrpCat.ofHom (agreeGroup f.hom g.hom).subtype) f g where
  fork := CommGrpCat.hom_ext (MonoidHom.ext fun x => x.2)
  mediate S k h := by
    obtain ⟨u, values, only⟩ := groupFactor f.hom g.hom k.hom fun x =>
      DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom h) x
    exact ⟨CommGrpCat.ofHom u, CommGrpCat.hom_ext (MonoidHom.ext values), fun u' hu' =>
      CommGrpCat.hom_ext (only u'.hom fun x =>
        DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom hu') x)⟩

end AbelianEqualisers

section RingEqualisers
variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- cat.complete.algebras.proof step 3 (subring). -/
theorem ringClosed (f g : R →+* S) :
    f 1 = g 1 ∧ ∀ r r', f r = g r → f r' = g r' →
      f (r - r') = g (r - r') ∧ f (r * r') = g (r * r') := by
  refine ⟨(map_one f).trans (map_one g).symm, fun r r' h h' => ⟨?_, ?_⟩⟩
  · calc
      f (r - r') = f r - f r' := map_sub f r r'
      _ = g r - g r' := by rw [h, h']
      _ = g (r - r') := (map_sub g r r').symm
  · calc
      f (r * r') = f r * f r' := map_mul f r r'
      _ = g r * g r' := by rw [h, h']
      _ = g (r * r') := (map_mul g r r').symm

/-- The subring where `f` and `g` agree. It is closed under differences, so it contains 0, negatives
and sums. -/
def agreeRing (f g : R →+* S) : Subring R := by
  have sub {r r' : R} (h : f r = g r) (h' : f r' = g r') := ((ringClosed f g).2 r r' h h').1
  have zero : f 0 = g 0 := by
    have := sub (ringClosed f g).1 (ringClosed f g).1
    rwa [sub_self] at this
  have neg {r : R} (h : f r = g r) : f (-r) = g (-r) := by
    have := sub zero h
    rwa [zero_sub] at this
  exact
    { carrier := {r | f r = g r}
      one_mem' := (ringClosed f g).1
      mul_mem' := fun h h' => ((ringClosed f g).2 _ _ h h').2
      zero_mem' := zero
      neg_mem' := neg
      add_mem' := fun {r r'} h h' => by
        have := sub h (neg h')
        rwa [sub_neg_eq_add] at this }

theorem mem_agreeRing (f g : R →+* S) (r : R) : r ∈ agreeRing f g ↔ f r = g r := Iff.rfl

/-- cat.complete.algebras.proof step 4 (rings), for a source of the fork in any universe. -/
theorem ringFactor (f g : R →+* S) {W : Type w} [Ring W] (k : W →+* R) (h : ∀ x, f (k x) = g (k x)) :
    ∃ u : W →+* agreeRing f g, (∀ x, (u x).1 = k x) ∧
      ∀ u' : W →+* agreeRing f g, (∀ x, (u' x).1 = k x) → u' = u := by
  -- All values lie in `E`, so there is exactly one function.
  obtain ⟨u, values, only⟩ := lands f g k h
  let u₁ : W → agreeRing f g := u
  have value (x : W) : (u₁ x).1 = k x := values x
  -- Sums, products and 1 in `E` are those of `R`.
  refine ⟨⟨⟨⟨u₁, Subtype.ext ?_⟩, fun x y => Subtype.ext ?_⟩, Subtype.ext ?_, fun x y => Subtype.ext ?_⟩,
    values, fun u' hu' => RingHom.ext fun x => congrFun (only (fun x => u' x) hu') x⟩
  · exact (value 1).trans (map_one k)
  · exact (value _).trans ((map_mul k x y).trans (congrArg₂ _ (value x) (value y)).symm)
  · exact (value 0).trans (map_zero k)
  · exact (value _).trans ((map_add k x y).trans (congrArg₂ _ (value x) (value y)).symm)

end RingEqualisers

theorem ringEqualiser {A B : RingCat.{u}} (f g : A ⟶ B) :
    Equaliser (E := RingCat.of (agreeRing f.hom g.hom))
      (RingCat.ofHom (agreeRing f.hom g.hom).subtype) f g where
  fork := RingCat.hom_ext (RingHom.ext fun x => x.2)
  mediate S k h := by
    obtain ⟨u, values, only⟩ := ringFactor f.hom g.hom k.hom fun x =>
      DFunLike.congr_fun (congrArg RingCat.Hom.hom h) x
    exact ⟨RingCat.ofHom u, RingCat.hom_ext (RingHom.ext values), fun u' hu' =>
      RingCat.hom_ext (only u'.hom fun x => DFunLike.congr_fun (congrArg RingCat.Hom.hom hu') x)⟩

theorem commRingEqualiser {A B : CommRingCat.{u}} (f g : A ⟶ B) :
    Equaliser (E := CommRingCat.of (agreeRing f.hom g.hom))
      (CommRingCat.ofHom (agreeRing f.hom g.hom).subtype) f g where
  fork := CommRingCat.hom_ext (RingHom.ext fun x => x.2)
  mediate S k h := by
    obtain ⟨u, values, only⟩ := ringFactor f.hom g.hom k.hom fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x
    exact ⟨CommRingCat.ofHom u, CommRingCat.hom_ext (RingHom.ext values), fun u' hu' =>
      CommRingCat.hom_ext (only u'.hom fun x =>
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu') x)⟩

/-- cat.complete.algebras, the example. The identity and the conjugation of the complex numbers agree
at the real numbers, and the inclusion of the real numbers is an equaliser. -/
theorem realNumbers :
    (∀ z : ℂ, RingHom.id ℂ z = starRingEnd ℂ z ↔ ∃ r : ℝ, (r : ℂ) = z) ∧
    Equaliser (C := RingCat.{0}) (E := RingCat.of ℝ) (RingCat.ofHom Complex.ofRealHom)
      (RingCat.ofHom (RingHom.id ℂ)) (RingCat.ofHom (starRingEnd ℂ)) := by
  have agree (z : ℂ) : RingHom.id ℂ z = starRingEnd ℂ z ↔ ∃ r : ℝ, (r : ℂ) = z := by
    refine (eq_comm.trans Complex.conj_eq_iff_real).trans ?_
    exact exists_congr fun r => eq_comm
  refine ⟨agree, RingCat.hom_ext (RingHom.ext fun r => (agree r).mpr ⟨r, rfl⟩), fun W k hk => ?_⟩
  -- Every value of `k` is a real number, and only one.
  have real (x : W) : ((k.hom x).re : ℂ) = k.hom x := by
    obtain ⟨r, hr⟩ := (agree (k.hom x)).mp (DFunLike.congr_fun (congrArg RingCat.Hom.hom hk) x)
    rw [← hr, Complex.ofReal_re]
  have inj := Complex.ofReal_injective
  let u : W →+* ℝ :=
    { toFun := fun x => (k.hom x).re
      map_one' := inj (by rw [real, map_one, Complex.ofReal_one])
      map_mul' := fun x y => inj (by rw [real, map_mul, Complex.ofReal_mul, real, real])
      map_zero' := inj (by rw [real, map_zero, Complex.ofReal_zero])
      map_add' := fun x y => inj (by rw [real, map_add, Complex.ofReal_add, real, real]) }
  refine ⟨RingCat.ofHom u, RingCat.hom_ext (RingHom.ext real), fun u' hu' => ?_⟩
  refine RingCat.hom_ext (RingHom.ext fun x => inj ?_)
  exact (DFunLike.congr_fun (congrArg RingCat.Hom.hom hu') x).trans (real x).symm

/-- cat.complete.algebras.proof, clauses 1 to 3 and the example. -/
theorem algebras :
    ((∀ {J : Type w} (M : J → Type v) [∀ j, Monoid (M j)] {W : Type s} [Monoid W]
        (a : ∀ j, MonoidMap W (M j)),
        letI := productMonoid M
        ∃! u : MonoidMap W (∀ j, M j), ∀ k, (monoidProjection M k).after u = a k) ∧
      ∀ {J : Type u} (M : J → Mon.{u}), FamilyProduct (C := Mon.{u}) (P := productMon M) (X := M)
        (fun k => monoidProjection (fun j => (M j).carrier) k)) ∧
    ((∀ {J : Type w} (A : J → Type v) [∀ j, Group (A j)], (∀ j (x y : A j), x * y = y * x) →
        ∀ x y : ∀ j, A j, x * y = y * x) ∧
      (∀ {J : Type u} (A : J → CommGrpCat.{u}),
        letI := abelianProduct fun j => A j
        FamilyProduct (P := CommGrpCat.of (∀ j, A j)) (X := A)
          (fun k => CommGrpCat.ofHom (Pi.evalMonoidHom (fun j => A j) k))) ∧
      ∀ {A B : CommGrpCat.{u}} (f g : A ⟶ B),
        Equaliser (E := CommGrpCat.of (agreeGroup f.hom g.hom))
          (CommGrpCat.ofHom (agreeGroup f.hom g.hom).subtype) f g) ∧
    ((∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f g : R →+* S),
        (∀ r, r ∈ agreeRing f g ↔ f r = g r) ∧
        ((∀ r r' : R, r * r' = r' * r) → ∀ e e' : agreeRing f g, e * e' = e' * e) ∧
        ∀ {W : Type w} [Ring W] (k : W →+* R), (∀ x, f (k x) = g (k x)) →
          ∃ u : W →+* agreeRing f g, (∀ x, (u x).1 = k x) ∧
            ∀ u' : W →+* agreeRing f g, (∀ x, (u' x).1 = k x) → u' = u) ∧
      (∀ {A B : RingCat.{u}} (f g : A ⟶ B), Equaliser (E := RingCat.of (agreeRing f.hom g.hom))
        (RingCat.ofHom (agreeRing f.hom g.hom).subtype) f g) ∧
      (∀ {A B : CommRingCat.{u}} (f g : A ⟶ B),
        Equaliser (E := CommRingCat.of (agreeRing f.hom g.hom))
          (CommRingCat.ofHom (agreeRing f.hom g.hom).subtype) f g)) ∧
    (∀ z : ℂ, RingHom.id ℂ z = starRingEnd ℂ z ↔ ∃ r : ℝ, (r : ℂ) = z) ∧
    Equaliser (C := RingCat.{0}) (E := RingCat.of ℝ) (RingCat.ofHom Complex.ofRealHom)
      (RingCat.ofHom (RingHom.id ℂ)) (RingCat.ofHom (starRingEnd ℂ)) :=
  ⟨⟨monoidPairing, monProduct⟩, ⟨fun _ _ h _ _ => funext fun j => h j _ _, abProduct, abEqualiser⟩,
    ⟨fun f g => ⟨mem_agreeRing f g, fun h e e' => Subtype.ext (h e.1 e'.1), ringFactor f g⟩,
      ringEqualiser, commRingEqualiser⟩, realNumbers⟩

/-! ### cat.complete.standard -/

section Standard

/-- A family with one element for each index is *matching* when every edge sends one entry to the
other. `act e` is the function on the edge `e`. -/
def Matching {J : Type w} [Quiver.{t} J] {X : J → Type v} (act : ∀ {k l : J}, (k ⟶ l) → X k → X l)
    (x : ∀ j, X j) : Prop :=
  ∀ {k l : J} (e : k ⟶ l), act e (x k) = x l

/-- cat.complete.standard.proof step 3 (formula). The two arrows agree at `x` exactly when `x` is a
matching family. -/
theorem matching_iff {J : Type w} [Quiver.{t} J] {X : J → Type v}
    {act : ∀ {k l : J}, (k ⟶ l) → X k → X l} {a b : (∀ j, X j) → ∀ e : Edge J, X e.2.1}
    (ha : ∀ x e, a x e = x e.2.1) (hb : ∀ x e, b x e = act e.2.2 (x e.1)) (x : ∀ j, X j) :
    a x = b x ↔ Matching act x := by
  -- Two elements of `Q` are equal exactly when they agree at every edge.
  constructor
  · intro h k l e
    have at_e := congrFun h ⟨k, l, e⟩
    rw [ha, hb] at at_e
    exact at_e.symm
  · intro h
    funext e
    rw [ha, hb]
    exact (h e.2.2).symm

variable {J : Type u} [Quiver.{u} J]

/-- The equaliser of two functions, cut out by any condition that says where they agree. -/
theorem setEqualiser {X Y : Type u} (f g : X ⟶ Y) {L : X → Prop} (hL : ∀ x, f x = g x ↔ L x) :
    Equaliser (C := Type u) (E := {x // L x}) (↾Subtype.val) f g where
  fork := by
    ext x
    exact (hL x.1).mpr x.2
  mediate S k h := by
    refine ⟨↾(fun s => ⟨k s, (hL _).mp (types_congr_hom h s)⟩), rfl, fun u hu => ?_⟩
    ext s
    exact congrArg (fun m : S ⟶ X => m s) hu

theorem setMatching (D : Diagram J (Type u)) :
    Limit D (L := {x : ∀ j, D.obj j // Matching (fun e => D.map e) x})
      (fun j => ↾(fun x => x.1 j)) := by
  have hP := FamilyProducts.setProduct D.obj
  have hQ := FamilyProducts.setProduct fun e : Edge J => D.obj e.2.1
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := twoArrows D (fun j => ↾(fun f : ∀ j, D.obj j => f j)) hQ
  exact limitOfEqualiser D hP hQ ha hb (setEqualiser a b
    (matching_iff (X := D.obj) (act := fun e => D.map e) (fun x e => types_congr_hom (ha e) x) fun x e => types_congr_hom (hb e) x))

/-- The matching families of monoids, with the operation coordinate by coordinate. -/
theorem monMatching (D : Diagram J Mon.{u}) :
    let X := fun j => (D.obj j).carrier
    let act := fun {k l : J} (e : k ⟶ l) => (D.map e).val
    ∃ m : Monoid {x : ∀ j, X j // Matching act x},
      (∀ x y j, (m.mul x y).1 j = x.1 j * y.1 j) ∧ (∀ j, m.one.1 j = 1) ∧
      ∃ l : ∀ j, (@Mon.mk _ m) ⟶ D.obj j, (∀ j x, (l j).val x = x.1 j) ∧ Limit D l := by
  intro X act
  have hP := monProduct D.obj
  have hQ := monProduct fun e : Edge J => D.obj e.2.1
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ :=
    twoArrows D (P := productMon D.obj)
      (fun j => monoidProjection (fun j => (D.obj j).carrier) j) hQ
  have test := matching_iff (act := act)
    (fun x e => congrFun (congrArg MonoidMap.val (ha e)) x)
    fun x e => congrFun (congrArg MonoidMap.val (hb e)) x
  have lim := limitOfEqualiser D hP hQ ha hb (monEqualiser a b)
  have same : (fun x => a.val x = b.val x) = Matching act := funext fun x => propext (test x)
  rw [← same]
  exact ⟨EqualiserExamples.agreeMonoid a b, fun _ _ _ => rfl, fun _ => rfl, _, fun _ _ => rfl, lim⟩

theorem grpMatching (D : Diagram J GrpCat.{u}) :
    ∃ L : Subgroup (∀ j, D.obj j), (∀ x, x ∈ L ↔ Matching (fun e => D.map e) x) ∧
      Limit D (L := GrpCat.of L)
        (fun j => GrpCat.ofHom ((Pi.evalMonoidHom (fun j => D.obj j) j).comp L.subtype)) := by
  have hP := grpProduct D.obj
  have hQ := grpProduct fun e : Edge J => D.obj e.2.1
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ :=
    twoArrows D (fun j => GrpCat.ofHom (Pi.evalMonoidHom (fun j => D.obj j) j)) hQ
  exact ⟨agreeGroup a.hom b.hom,
    matching_iff (fun x e => DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ha e)) x)
      fun x e => DFunLike.congr_fun (congrArg GrpCat.Hom.hom (hb e)) x,
    limitOfEqualiser D hP hQ ha hb (groupEqualiser a b)⟩

theorem abMatching (D : Diagram J CommGrpCat.{u}) :
    ∃ L : Subgroup (∀ j, D.obj j), (∀ x, x ∈ L ↔ Matching (fun e => D.map e) x) ∧
      Limit D (L := CommGrpCat.of L)
        (fun j => CommGrpCat.ofHom ((Pi.evalMonoidHom (fun j => D.obj j) j).comp L.subtype)) := by
  have hP := abProduct D.obj
  have hQ := abProduct fun e : Edge J => D.obj e.2.1
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ :=
    twoArrows D (fun j => CommGrpCat.ofHom (Pi.evalMonoidHom (fun j => D.obj j) j)) hQ
  exact ⟨agreeGroup a.hom b.hom,
    matching_iff (fun x e => DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom (ha e)) x)
      fun x e => DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom (hb e)) x,
    limitOfEqualiser D hP hQ ha hb (abEqualiser a b)⟩

theorem ringMatching (D : Diagram J RingCat.{u}) :
    ∃ L : Subring (productRng D.obj),
      (∀ x : ∀ j, D.obj j, (show productRng D.obj from x) ∈ L ↔ Matching (fun e => D.map e) x) ∧
      Limit D (L := RingCat.of L)
        (fun j => RingCat.ofHom ((ringLeg D.obj j).hom.comp L.subtype)) := by
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ :=
    twoArrows D (ringLeg D.obj) (rngProduct fun e : Edge J => D.obj e.2.1)
  exact ⟨agreeRing a.hom b.hom,
    fun x => matching_iff (X := fun j => D.obj j) (act := fun e => D.map e)
      (a := fun x => a.hom x) (b := fun x => b.hom x)
      (fun x e => DFunLike.congr_fun (congrArg RingCat.Hom.hom (ha e)) x)
      (fun x e => DFunLike.congr_fun (congrArg RingCat.Hom.hom (hb e)) x) x,
    limitOfEqualiser D (rngProduct D.obj) (rngProduct _) ha hb (ringEqualiser a b)⟩

theorem commRingMatching (D : Diagram J CommRingCat.{u}) :
    ∃ L : Subring (productCommRng D.obj),
      (∀ x : ∀ j, D.obj j, (show productCommRng D.obj from x) ∈ L ↔ Matching (fun e => D.map e) x) ∧
      Limit D (L := CommRingCat.of L)
        (fun j => CommRingCat.ofHom ((commRingLeg D.obj j).hom.comp L.subtype)) := by
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ :=
    twoArrows D (commRingLeg D.obj) (commRingProduct fun e : Edge J => D.obj e.2.1)
  exact ⟨agreeRing a.hom b.hom,
    fun x => matching_iff (X := fun j => D.obj j) (act := fun e => D.map e)
      (a := fun x => a.hom x) (b := fun x => b.hom x)
      (fun x e => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (ha e)) x)
      (fun x e => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hb e)) x) x,
    limitOfEqualiser D (commRingProduct D.obj) (commRingProduct _) ha hb (commRingEqualiser a b)⟩

/-- The matching families of points, with the sets `U ∩ L` for `U` open in the product. -/
theorem topMatching (D : Diagram J TopCat.{u}) :
    ∃ T : TopologicalSpace {x : ∀ j, D.obj j // Matching (fun e => D.map e) x},
      (∀ V, IsOpen[T] V ↔ ∃ U : Set (∀ j, D.obj j), IsOpen U ∧ V = {x | x.1 ∈ U}) ∧
      ∃ l : ∀ j, @TopCat.of _ T ⟶ D.obj j, (∀ j x, l j x = x.1 j) ∧ Limit D l := by
  have hP := FamilyProducts.spaceProduct D.obj
  have hQ := FamilyProducts.spaceProduct fun e : Edge J => D.obj e.2.1
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := twoArrows D (fun k =>
    TopCat.ofHom ⟨fun f : ∀ j, D.obj j => f k, continuous_pi_iff.mp continuous_id k⟩) hQ
  have test := matching_iff (act := fun e => D.map e)
    (fun x e => ConcreteCategory.congr_hom (ha e) x) fun x e => ConcreteCategory.congr_hom (hb e) x
  have lim := limitOfEqualiser D hP hQ ha hb (EqualiserExamples.spaceEqualiser a b)
  obtain same : (fun x => a x = b x) = Matching (fun e => D.map e) :=
    funext fun x => propext (test x)
  rw [← same]
  exact ⟨cut (fun x => a x) (fun x => b x), fun _ => Iff.rfl, _, fun _ _ => rfl, lim⟩

/-- cat.complete.standard.proof steps 1 and 2. The shapes may lie in any universes `w` and `t`. -/
theorem sixComplete :
    Complete.{u, u+1, w, t, u} (Type u) ∧ Complete.{u, u+1, w, t, u} Mon.{u} ∧
    Complete.{u, u+1, w, t, u} GrpCat.{u} ∧ Complete.{u, u+1, w, t, u} CommGrpCat.{u} ∧
    Complete.{u, u+1, w, t, u} RingCat.{u} ∧ Complete.{u, u+1, w, t, u} CommRingCat.{u} ∧
    Complete.{u, u+1, w, t, u} TopCat.{u} :=
  ⟨smallFromProducts (fun _ X => ⟨_, _, FamilyProducts.setProduct X⟩) 
      fun _ _ f g => ⟨_, _, setEqualiser f g fun _ => Iff.rfl⟩,
    smallFromProducts (fun _ M => ⟨_, _, monProduct M⟩) fun _ _ f g => ⟨_, _, monEqualiser f g⟩,
    smallFromProducts (fun _ G => ⟨_, _, grpProduct G⟩) fun _ _ f g => ⟨_, _, groupEqualiser f g⟩,
    smallFromProducts (fun _ A => ⟨_, _, abProduct A⟩) fun _ _ f g => ⟨_, _, abEqualiser f g⟩,
    smallFromProducts (fun _ R => ⟨_, _, FamilyProducts.ringProduct R⟩)
      fun _ _ f g => ⟨_, _, ringEqualiser f g⟩,
    smallFromProducts (fun _ R => ⟨_, _, commRingProduct R⟩)
      fun _ _ f g => ⟨_, _, commRingEqualiser f g⟩,
    smallFromProducts (fun _ X => ⟨_, _, FamilyProducts.spaceProduct X⟩)
      fun _ _ f g => ⟨_, _, EqualiserExamples.spaceEqualiser f g⟩⟩

/-- cat.complete.standard.proof. The seven categories are complete, and the limit of a diagram whose
indices and edges lie in the universe of the category consists of the matching families. -/
theorem standard :
    (Complete.{u, u+1, w, t, u} (Type u) ∧ Complete.{u, u+1, w, t, u} Mon.{u} ∧
      Complete.{u, u+1, w, t, u} GrpCat.{u} ∧ Complete.{u, u+1, w, t, u} CommGrpCat.{u} ∧
      Complete.{u, u+1, w, t, u} RingCat.{u} ∧ Complete.{u, u+1, w, t, u} CommRingCat.{u} ∧
      Complete.{u, u+1, w, t, u} TopCat.{u}) ∧
    ∀ {J : Type u} [Quiver.{u} J],
    (∀ (D : Diagram J (Type u)),
      Limit D (L := {x : ∀ j, D.obj j // Matching (fun e => D.map e) x})
        (fun j => ↾(fun x => x.1 j))) ∧
    (∀ (D : Diagram J Mon.{u}),
      let X := fun j => (D.obj j).carrier
      let act := fun {k l : J} (e : k ⟶ l) => (D.map e).val
      ∃ m : Monoid {x : ∀ j, X j // Matching act x},
        (∀ x y j, (m.mul x y).1 j = x.1 j * y.1 j) ∧ (∀ j, m.one.1 j = 1) ∧
        ∃ l : ∀ j, (@Mon.mk _ m) ⟶ D.obj j, (∀ j x, (l j).val x = x.1 j) ∧ Limit D l) ∧
    (∀ (D : Diagram J GrpCat.{u}),
      ∃ L : Subgroup (∀ j, D.obj j), (∀ x, x ∈ L ↔ Matching (fun e => D.map e) x) ∧
        Limit D (L := GrpCat.of L)
          (fun j => GrpCat.ofHom ((Pi.evalMonoidHom (fun j => D.obj j) j).comp L.subtype))) ∧
    (∀ (D : Diagram J CommGrpCat.{u}),
      ∃ L : Subgroup (∀ j, D.obj j), (∀ x, x ∈ L ↔ Matching (fun e => D.map e) x) ∧
        Limit D (L := CommGrpCat.of L)
          (fun j => CommGrpCat.ofHom ((Pi.evalMonoidHom (fun j => D.obj j) j).comp L.subtype))) ∧
    (∀ (D : Diagram J RingCat.{u}),
      ∃ L : Subring (productRng D.obj),
        (∀ x : ∀ j, D.obj j, (show productRng D.obj from x) ∈ L ↔ Matching (fun e => D.map e) x) ∧
        Limit D (L := RingCat.of L)
          (fun j => RingCat.ofHom ((ringLeg D.obj j).hom.comp L.subtype))) ∧
    (∀ (D : Diagram J CommRingCat.{u}),
      ∃ L : Subring (productCommRng D.obj),
        (∀ x : ∀ j, D.obj j, (show productCommRng D.obj from x) ∈ L ↔ Matching (fun e => D.map e) x) ∧
        Limit D (L := CommRingCat.of L)
          (fun j => CommRingCat.ofHom ((commRingLeg D.obj j).hom.comp L.subtype))) ∧
    (∀ (D : Diagram J TopCat.{u}),
      ∃ T : TopologicalSpace {x : ∀ j, D.obj j // Matching (fun e => D.map e) x},
        (∀ V, IsOpen[T] V ↔ ∃ U : Set (∀ j, D.obj j), IsOpen U ∧ V = {x | x.1 ∈ U}) ∧
        ∃ l : ∀ j, @TopCat.of _ T ⟶ D.obj j, (∀ j x, l j x = x.1 j) ∧ Limit D l) :=
  ⟨sixComplete, setMatching, monMatching, grpMatching, abMatching, ringMatching, commRingMatching,
    topMatching⟩

/-- cat.complete.corner-of-three, the description in sets. -/
theorem triples {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z) (x : ∀ j, (corner f g).obj j) :
    Matching (fun e => (corner f g).map e) x ↔ f (x .left) = x .corner ∧ g (x .right) = x .corner := by
  constructor
  · exact fun h => ⟨h CorEdge.f, h CorEdge.g⟩
  · rintro ⟨hf, hg⟩ _ _ (_ | _)
    · exact hf
    · exact hg

/-- The two reductions modulo 2. -/
def fourToTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
def sixToTwo : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide) _

/-- cat.complete.standard, the example. The matching families of the corner are the pairs with both
entries even or both odd, and there are twelve. -/
theorem twelve :
    let D : Diagram Cor RingCat.{0} := corner (X := RingCat.of (ZMod 4)) (Y := RingCat.of (ZMod 6))
      (Z := RingCat.of (ZMod 2)) (RingCat.ofHom fourToTwo) (RingCat.ofHom sixToTwo)
    (∀ x : ∀ j, D.obj j, Matching (fun e => D.map e) x ↔
      fourToTwo (x .left) = x .corner ∧ sixToTwo (x .right) = x .corner) ∧
    (∀ (a : ZMod 4) (b : ZMod 6), fourToTwo a = sixToTwo b ↔ a.val % 2 = b.val % 2) ∧
    Nat.card {x : ∀ j, D.obj j // Matching (fun e => D.map e) x} = 12 := by
  intro D
  have equations (x : ∀ j, D.obj j) : Matching (fun e => D.map e) x ↔
      fourToTwo (x .left) = x .corner ∧ sixToTwo (x .right) = x .corner := by
    constructor
    · exact fun h => ⟨h CorEdge.f, h CorEdge.g⟩
    · rintro ⟨hf, hg⟩ _ _ (_ | _)
      · exact hf
      · exact hg
  refine ⟨equations, by decide, ?_⟩
  -- The third entry is determined.
  let back (p : ZMod 4 × ZMod 6) : ∀ j, D.obj j
    | .left => p.1
    | .right => p.2
    | .corner => fourToTwo p.1
  let pairs : {x : ∀ j, D.obj j // Matching (fun e => D.map e) x} ≃
      {p : ZMod 4 × ZMod 6 // fourToTwo p.1 = sixToTwo p.2} :=
    { toFun := fun x => ⟨(x.1 .left, x.1 .right),
        ((equations _).mp x.2).1.trans ((equations _).mp x.2).2.symm⟩
      invFun := fun p => ⟨back p.1, (equations (back p.1)).mpr ⟨rfl, p.2.symm⟩⟩
      left_inv := fun x => Subtype.ext (funext fun
        | .left => rfl | .right => rfl | .corner => ((equations _).mp x.2).1)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr pairs, Nat.card_eq_fintype_card]
  decide

/-- cat.complete.complete, the paragraphs on size. Sets have all limits that are small for their own
universe. They do not have all limits that are small for the next universe, as the family that gives
`{0, 1}` to every ordinal number shows. -/
theorem universeMatters :
    Complete.{u, u+1, u+1, u+1, u} (Type u) ∧ ¬ Complete.{u, u+1, u+1, u+1, u+1} (Type u) ∧
    ¬ HasLimit (family fun _ : Ordinal.{u} => ULift.{u} Bool) := by
  have none : ¬ HasLimit (family fun _ : Ordinal.{u} => ULift.{u} Bool) := by
    rintro ⟨L, l, h⟩
    exact FamilyProducts.sizeLimit.{u, u+1}.2.2.2.1 ⟨L, l, ((noEdge _).2 l).mp h⟩
  refine ⟨sixComplete.1, fun h => ?_, none⟩
  obtain ⟨P, p, hp⟩ := (productsFromSmall h).1 Ordinal.{u} fun _ => ULift.{u} Bool
  exact FamilyProducts.sizeLimit.{u, u+1}.2.2.2.1 ⟨P, p, hp⟩

end Standard

/-! ### cat.complete.finite-sets -/

section FiniteSets

open SetsWithProperty

/-- cat.complete.finite-sets.proof step 1 (finite). -/
theorem finSetLimits : FinitelyComplete.{u, u+1, w, t} FinSets.{u} := by
  refine finiteFromTwo ⟨⟨PUnit, inferInstance⟩, fun _ => ⟨arrow fun _ => .unit, fun _ => rfl⟩⟩ ?_ ?_
  · -- The Cartesian product is finite, and it is a product among all sets.
    intro X Y
    have _ : Finite X.1 := X.2
    have _ : Finite Y.1 := Y.2
    refine ⟨⟨X.1 × Y.1, inferInstance⟩, arrow Prod.fst, arrow Prod.snd, fun S a b => ?_⟩
    obtain ⟨u, hu, only⟩ := ProductArrows.setBinary X.1 Y.1 S.1 (↾(fn a)) (↾(fn b))
    exact ⟨arrow u, ⟨arrow_eq (types_congr_hom hu.1), arrow_eq (types_congr_hom hu.2)⟩, fun u' hu' =>
      arrow_eq (types_congr_hom (only (↾(fn u'))
        ⟨congrArg (fun m => ↾(fn m)) hu'.1, congrArg (fun m => ↾(fn m)) hu'.2⟩))⟩
  · -- The agreement set is finite, and it is an equaliser among all sets.
    intro X Y f g
    have _ : Finite X.1 := X.2
    obtain ⟨fork, factor⟩ := Forks.equaliser (fn f) (fn g)
    refine ⟨⟨{x // fn f x = fn g x}, inferInstance⟩, arrow (Forks.includeRow (fn f) (fn g)),
      arrow_eq (congrFun fork), fun S k hk => ?_⟩
    obtain ⟨u, hu, only⟩ := factor S.1 (fn k) (congrArg fn hk)
    exact ⟨arrow u, arrow_eq (congrFun hu), fun u' hu' =>
      arrow_eq (congrFun (only (fn u') (congrArg fn hu')))⟩

/-- cat.complete.finite-sets.proof steps 2 and 3 (elements, different). -/
theorem noProduct {P : FinSets.{u}}
    (p : ∀ _ : ℕ, P ⟶ (⟨ULift Bool, inferInstance⟩ : FinSets.{u})) : ¬ FamilyProduct p := by
  intro h
  -- Step 2. One element for each natural number.
  have point (k : ℕ) : ∃ x : P.1, fn (p k) x = ⟨true⟩ ∧ ∀ n, n ≠ k → fn (p n) x = ⟨false⟩ := by
    obtain ⟨u, hu, _⟩ := h ⟨PUnit, inferInstance⟩ fun n => arrow fun _ => ⟨decide (n = k)⟩
    have value (n : ℕ) : fn (p n) (fn u .unit) = ⟨decide (n = k)⟩ := congrFun (congrArg fn (hu n)) .unit
    exact ⟨fn u .unit, (value k).trans (by simp), fun n hn => (value n).trans (by simp [hn])⟩
  choose x one zero using point
  -- Step 3. They are all different.
  have different : Function.Injective x := by
    intro k l same
    by_contra ne
    have values : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := by
      calc
        ⟨true⟩ = fn (p k) (x k) := (one k).symm
        _ = fn (p k) (x l) := by rw [same]
        _ = ⟨false⟩ := zero l k ne
    exact Bool.noConfusion (congrArg ULift.down values)
  have _ : Finite P.1 := P.2
  exact not_injective_infinite_finite x different

/-- cat.complete.finite-sets.proof, both clauses. -/
theorem finiteSets :
    FinitelyComplete.{u, u+1, w, t} FinSets.{u} ∧
    (¬ ∃ (P : FinSets.{u}) (p : ∀ _ : ℕ, P ⟶ (⟨ULift Bool, inferInstance⟩ : FinSets.{u})),
      FamilyProduct p) ∧
    ¬ Complete.{u, u+1, 0, 0, s} FinSets.{u} := by
  refine ⟨finSetLimits, fun ⟨_, p, hp⟩ => noProduct p hp, fun h => ?_⟩
  have none : IsEmpty (Edge (Points ℕ)) := ⟨fun e => isEmptyElim e.2.2⟩
  have : Small.{s} (Points ℕ) := inferInstanceAs (Small.{s} ℕ)
  obtain ⟨P, p, hp⟩ := h (Points ℕ) (family fun _ => ⟨ULift Bool, inferInstance⟩)
  exact noProduct p (((noEdge _).2 p).mp hp)

end FiniteSets

/-! ### cat.complete.poset -/

section Orders

variable {P : Type u} [Preorder P]

/-- cat.complete.poset.proof step 1 (cones). Cones are lower bounds, and there is one at most. -/
theorem cones {J : Type w} [Quiver.{t} J] (D : Diagram J P) (b : P) :
    ((∃ a : ∀ j, b ⟶ D.obj j, Cone D a) ↔ b ∈ lowerBounds (Set.range D.obj)) ∧
    ∀ a a' : ∀ j, b ⟶ D.obj j, a = a' := by
  refine ⟨⟨?_, fun h => ?_⟩, fun _ _ => Subsingleton.elim _ _⟩
  · rintro ⟨a, _⟩ _ ⟨j, rfl⟩
    exact leOfHom (a j)
  · exact ⟨fun j => homOfLE (h ⟨j, rfl⟩), fun _ => Subsingleton.elim _ _⟩

/-- cat.complete.poset.proof step 2 (limits), clause 1. -/
theorem limits_iff {J : Type w} [Quiver.{t} J] (D : Diagram J P) (l : P) :
    (∃ a : ∀ j, l ⟶ D.obj j, Limit D a) ↔ IsGLB (Set.range D.obj) l := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨(cones D l).1.mp ⟨a, h.cone⟩, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := (cones D b).1.mpr hb
    obtain ⟨u, _, _⟩ := h.mediate b c hc
    exact leOfHom u
  · rintro ⟨below, greatest⟩
    obtain ⟨a, ha⟩ := (cones D l).1.mpr below
    refine ⟨a, ha, fun b c hc => ?_⟩
    have le : b ≤ l := greatest ((cones D b).1.mp ⟨c, hc⟩)
    exact ⟨homOfLE le, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

theorem equalisers : HasEqualisers P := (Equalisers.thin fun _ _ _ _ => Subsingleton.elim _ _).1

theorem binary_iff : HasBinaryProducts P ↔ ∀ a b : P, ∃ m, IsGLB {a, b} m := by
  have each (a b m : P) : (∃ (p : m ⟶ a) (q : m ⟶ b), Product p q) ↔ IsGLB {a, b} m := by
    constructor
    · rintro ⟨p, q, h⟩
      refine ⟨?_, fun s hs => (FiniteProducts.order_product p q).mp h s (hs (by simp)) (hs (by simp))⟩
      rintro _ (rfl | rfl)
      · exact leOfHom p
      · exact leOfHom q
    · rintro ⟨below, greatest⟩
      refine ⟨homOfLE (below (by simp)), homOfLE (below (by simp)),
        (FiniteProducts.order_product _ _).mpr fun s ha hb => greatest ?_⟩
      rintro _ (rfl | rfl)
      · exact ha
      · exact hb
  exact forall_congr' fun a => forall_congr' fun b => exists_congr fun m => each a b m

/-- cat.complete.poset.proof step 3 (finite), clause 2. -/
theorem finite_iff : FinitelyComplete.{u, u, w, t} P ↔
    (∃ g : P, ∀ x, x ≤ g) ∧ ∀ a b : P, ∃ m, IsGLB {a, b} m := by
  rw [(finiteLimits P).1, ← binary_iff]
  have top : (∃ T : P, Terminal T) ↔ ∃ g : P, ∀ x, x ≤ g :=
    exists_congr fun T => TerminalObjects.terminal_iff T
  rw [top]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, equalisers⟩⟩

/-- cat.complete.poset.proof step 4 (small), clause 3. The order may lie in any universe, and `S` is
a set when it is in bijection with a type of the universe `s`. -/
theorem complete_iff : Complete.{u, u, u, t, s} P ↔
    ∀ S : Set P, Small.{s} S → ∃ m, IsGLB S m := by
  constructor
  · intro h S small
    let _ : Quiver.{t} S := ⟨fun _ _ => PEmpty⟩
    let D : Diagram S P := ⟨Subtype.val, fun e => e.elim⟩
    have : IsEmpty (Edge S) := ⟨fun e => PEmpty.elim e.2.2⟩
    obtain ⟨m, a, hm⟩ := h S D
    have bound := (limits_iff D m).mp ⟨a, hm⟩
    have all : Set.range D.obj = S := Subtype.range_coe
    exact ⟨m, all ▸ bound⟩
  · intro h J _ _ _ D
    obtain ⟨m, hm⟩ := h (Set.range D.obj) inferInstance
    exact ⟨m, (limits_iff D m).mpr hm⟩

/-- cat.complete.poset.proof step 4. If the elements form a set, all subsets are small, and then least
upper bounds exist as well, as greatest lower bounds of the sets of upper bounds. -/
theorem completeLattice [Small.{s} P] : (Complete.{u, u, u, t, s} P ↔ ∀ S : Set P, ∃ m, IsGLB S m) ∧
    ((∀ S : Set P, ∃ m, IsGLB S m) ↔ ∀ S : Set P, (∃ m, IsGLB S m) ∧ ∃ m, IsLUB S m) := by
  refine ⟨complete_iff.trans ⟨fun h S => h S inferInstance, fun h S _ => h S⟩,
    fun h S => ⟨h S, ?_⟩, fun h S => (h S).1⟩
  obtain ⟨m, hm⟩ := h (upperBounds S)
  exact ⟨m, fun x hx => hm.2 fun u hu => hu hx, hm.1⟩

end Orders

/-- Two elements with no relation between them. -/
inductive Apart
  | a
  | b

instance : PartialOrder Apart where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- The integers `n ≤ 0` with their usual order. -/
abbrev Below := {n : ℤ // n ≤ 0}

theorem belowFinite : (∃ g : Below, ∀ x, x ≤ g) ∧ ∀ a b : Below, ∃ m, IsGLB {a, b} m := by
  refine ⟨⟨⟨0, le_rfl⟩, fun x => x.2⟩, fun a b => ?_⟩
  -- The smaller of two numbers.
  rcases le_total a b with h | h
  · refine ⟨a, ?_, fun s hs => hs (by simp)⟩
    rintro _ (rfl | rfl)
    · exact le_rfl
    · exact h
  · refine ⟨b, ?_, fun s hs => hs (by simp)⟩
    rintro _ (rfl | rfl)
    · exact h
    · exact le_rfl

/-- No integer is below all integers `n ≤ 0`. -/
theorem belowNoLeast : ¬ ∃ m : Below, ∀ x, m ≤ x := by
  rintro ⟨⟨m, hm⟩, h⟩
  have : m ≤ m - 1 := h ⟨m - 1, by omega⟩
  omega

/-- cat.complete.poset.proof, clauses 1 to 3, the examples, and the sentence on equalisers. Clauses 1
and 2 and the first part of clause 3 do not use antisymmetry. -/
theorem poset :
    (∀ {P : Type u} [Preorder P] {J : Type w} [Quiver.{t} J] (D : Diagram J P) (l : P),
      ((∃ a : ∀ j, l ⟶ D.obj j, Limit D a) ↔ IsGLB (Set.range D.obj) l) ∧
      (IsEmpty J → ((∃ a : ∀ j, l ⟶ D.obj j, Limit D a) ↔ ∀ b, b ≤ l))) ∧
    (∀ (P : Type u) [Preorder P], FinitelyComplete.{u, u, w, t} P ↔
      (∃ g : P, ∀ x, x ≤ g) ∧ ∀ a b : P, ∃ m, IsGLB {a, b} m) ∧
    ((∀ (P : Type u) [Preorder P], Complete.{u, u, u, t, s} P ↔
        ∀ S : Set P, Small.{s} S → ∃ m, IsGLB S m) ∧
      ∀ (P : Type u) [PartialOrder P] [Small.{s} P], Complete.{u, u, u, t, s} P ↔
        ∀ S : Set P, (∃ m, IsGLB S m) ∧ ∃ m, IsLUB S m) ∧
    (¬ FinitelyComplete.{0, 0, w, t} Apart ∧ (¬ ∃ T : Apart, Terminal T) ∧
      ¬ ∃ (m : Apart) (p : m ⟶ .a) (q : m ⟶ .b), Product p q) ∧
    (HasBinaryProducts ℕ ∧ ¬ FinitelyComplete.{0, 0, w, t} ℕ) ∧
    (FinitelyComplete.{0, 0, w, t} Below ∧ ¬ Complete.{0, 0, 0, t, s} Below) ∧
    ∀ (P : Type u) [PartialOrder P], HasEqualisers P := by
  have apart : ¬ ∃ T : Apart, Terminal T := by
    rintro ⟨T, hT⟩
    have below := (TerminalObjects.terminal_iff T).mp hT
    exact Apart.noConfusion ((below .a).trans (below .b).symm)
  refine ⟨fun D l => ⟨limits_iff D l, fun none => ?_⟩, fun P _ => finite_iff,
    ⟨fun P _ => complete_iff, fun P _ _ =>
      have h := completeLattice.{u, t, s} (P := P)
      h.1.trans h.2⟩,
    ⟨fun h => apart (smallShapes h).1, apart, ?_⟩,
    ⟨FiniteProducts.naturalNumbers.2.1, fun h => FiniteProducts.naturalNumbers.2.2.1 (smallShapes h).1⟩,
    ⟨finite_iff.mpr belowFinite, fun h => ?_⟩, fun P _ => equalisers⟩
  · rw [limits_iff, Set.range_eq_empty]
    exact ⟨fun h b => h.2 fun _ hx => hx.elim, fun h => ⟨fun _ hx => hx.elim, fun b _ => h b⟩⟩
  · rintro ⟨m, p, q, _⟩
    exact Apart.noConfusion ((leOfHom p).symm.trans (leOfHom q))
  · -- The set of all of them has no lower bound.
    obtain ⟨m, hm⟩ := complete_iff.mp h Set.univ inferInstance
    exact belowNoLeast ⟨m, fun x => hm.1 trivial⟩

end Arche.Lessons.Category.CompleteCategories
