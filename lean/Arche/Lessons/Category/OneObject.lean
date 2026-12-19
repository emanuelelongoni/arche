import Arche.Lessons.Category.Thin
import Mathlib.Algebra.Group.Defs

/-! Composition is in diagram order. The second arrow is the left factor. -/

set_option autoImplicit false

namespace Arche.Lessons.Category.OneObject

open Arche.Lessons.Category.Thin

universe u v w x

variable {M : Type w} [Monoid M]

/-- cat.group.one-object.proof step 1. Both arrows have the prescribed ends. -/
def composite (g h : M) : M := h * g

/-- cat.group.one-object.proof step 2. Rebracket without exchanging factors. -/
theorem associative (g h k : M) :
    composite (composite g h) k = composite g (composite h k) :=
  (mul_assoc k h g).symm

/-- cat.group.one-object.proof step 3. The two identity laws. -/
theorem identities (g : M) : composite g 1 = g ∧ composite 1 g = g :=
  ⟨one_mul g, mul_one g⟩

/-- cat.group.one-object.proof steps 1–3. Specialize the constant family to a singleton below. -/
def oneObject (P : Type u) (M : Type w) [Monoid M] : CatOn (fun _ _ : P => M) where
  id _ := 1
  comp := composite
  id_comp g := (identities g).2
  comp_id g := (identities g).1
  assoc := associative

/-- cat.group.one-object.proof step 4. Test either law on the unit. -/
theorem identityForced (i : M) :
    ((∀ g, composite g i = g) → i = 1) ∧ ((∀ g, composite i g = g) → i = 1) :=
  ⟨fun h => (mul_one i).symm.trans (h 1), fun h => (one_mul i).symm.trans (h 1)⟩

variable {P : Type u} {Q : Type v} {G : Type w} {H : Type x} [Group G] [Group H]

/-- cat.group.one-object.proof step 5. Both equations at the chosen object. -/
theorem inverseArrow (p : P) (g : G) :
    IsInverse (oneObject P G) (a := p) (b := p) g g⁻¹ :=
  ⟨inv_mul_cancel g, mul_inv_cancel g⟩

/-- cat.group.one-object.proof step 6. Multiply on the right or on the left. -/
theorem inverseForced (g h : G) :
    (composite g h = 1 → h = g⁻¹) ∧ (composite h g = 1 → h = g⁻¹) := by
  constructor
  · intro e
    calc
      h = h * (g * g⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (h * g) * g⁻¹ := (mul_assoc _ _ _).symm
      _ = 1 * g⁻¹ := congrArg (· * g⁻¹) e
      _ = g⁻¹ := one_mul _
  · intro e
    calc
      h = (g⁻¹ * g) * h := by rw [inv_mul_cancel, one_mul]
      _ = g⁻¹ * (g * h) := mul_assoc _ _ _
      _ = g⁻¹ * 1 := congrArg (g⁻¹ * ·) e
      _ = g⁻¹ := mul_one _

/-- cat.group.one-object steps 1–6, including the trivial group. -/
theorem groupAsCategory (P : Type u) [Unique P] (G : Type w) [Group G] :
    let K := oneObject P G
    let p : P := default
    let c := @K.comp p p p
    (∀ a : P, a = p) ∧ K.id p = 1 ∧ (∀ g h, c h g = g * h) ∧
    (∀ g, c g (K.id p) = g ∧ c (K.id p) g = g) ∧
    (∀ g h k, c (c g h) k = c g (c h k)) ∧
    (∀ i, ((∀ g, c g i = g) → i = 1) ∧ ((∀ g, c i g = g) → i = 1)) ∧
    (∀ g, c g g⁻¹ = K.id p ∧ c g⁻¹ g = K.id p) ∧
    (∀ g h, (c g h = K.id p → h = g⁻¹) ∧ (c h g = K.id p → h = g⁻¹)) ∧
    ((∀ g : G, g = 1) → ∀ g : G, g = K.id p) :=
  ⟨fun _ => Subsingleton.elim _ _, rfl, fun _ _ => rfl, identities, associative, identityForced,
    inverseArrow (default : P), inverseForced, fun h => h⟩

/-- cat.group.functors.proof steps 1–3. Endpoints are part of the type of map. -/
structure Functor {A : P → P → Type w} {B : Q → Q → Type x}
    (K : CatOn A) (L : CatOn B) where
  obj : P → Q
  map : ∀ {a b}, A a b → B (obj a) (obj b)
  map_id : ∀ a, map (K.id a) = L.id (obj a)
  map_comp : ∀ {a b c} (g : A a b) (h : A b c), map (K.comp g h) = L.comp (map g) (map h)

/-- cat.group.functors.proof step 1. Only the product rule is assumed. -/
structure ProductMap (G : Type w) (H : Type x) [Mul G] [Mul H] where
  val : G → H
  product : ∀ a b, val (a * b) = val a * val b

/-- cat.group.functors.proof step 1. First g, then h. -/
theorem preservesComposite (f : ProductMap G H) (g h : G) :
    f.val (composite g h) = composite (f.val g) (f.val h) :=
  f.product h g

/-- cat.group.functors.proof step 2. Multiply the idempotence equation on the left. -/
theorem preservesIdentity (f : ProductMap G H) : f.val 1 = 1 := by
  let y := f.val 1
  have square : y = y * y :=
    (congrArg f.val (one_mul (1 : G)).symm).trans (f.product 1 1)
  symm
  calc
    1 = y⁻¹ * y := (inv_mul_cancel y).symm
    _ = y⁻¹ * (y * y) := congrArg (y⁻¹ * ·) square
    _ = (y⁻¹ * y) * y := (mul_assoc _ _ _).symm
    _ = y := by rw [inv_mul_cancel, one_mul]

/-- cat.group.functors.proof steps 1–2. Send every object to the unique target. -/
def toFunctor (P : Type u) (Q : Type v) [Unique Q] (f : ProductMap G H) :
    Functor (oneObject P G) (oneObject Q H) where
  obj _ := default
  map := f.val
  map_id _ := preservesIdentity f
  map_comp := preservesComposite f

/-- cat.group.functors.proof step 4. Object and arrow functions determine a functor. -/
theorem functorExt {F D : Functor (oneObject P G) (oneObject Q H)}
    (ho : F.obj = D.obj) (ha : @F.map = @D.map) : F = D := by
  cases F
  cases D
  dsimp only at ho ha
  cases ho
  cases ha
  rfl

variable [Unique P] [Unique Q]

/-- cat.group.functors.proof step 3. Use only composition preservation. -/
def toMap (F : Functor (oneObject P G) (oneObject Q H)) : ProductMap G H where
  val := @F.map default default
  product g h := @F.map_comp default default default h g

/-- cat.group.functors.proof step 4. The original function is unchanged. -/
theorem mapRoundTrip (P : Type u) (Q : Type v) [Unique P] [Unique Q] (f : ProductMap G H) :
    toMap (toFunctor P Q f) = f := rfl

/-- cat.group.functors.proof step 4. Reduce both source endpoints to default. -/
theorem functorRoundTrip (F : Functor (oneObject P G) (oneObject Q H)) :
    toFunctor P Q (toMap F) = F := by
  apply functorExt
  · exact funext fun _ => Subsingleton.elim _ _
  · funext a b
    rw [Subsingleton.elim a (default : P), Subsingleton.elim b (default : P)]
    rfl

/-- cat.group.functors.proof step 5. Map both equations before invoking uniqueness. -/
theorem preservesInverse (F : Functor (oneObject P G) (oneObject Q H)) (g : G) :
    let a := @F.map default default
    IsInverse (oneObject Q H) (a := default) (b := default) (a g) (a g⁻¹) ∧
      a g⁻¹ = (a g)⁻¹ := by
  let a := @F.map default default
  have e := inverseArrow (default : P) g
  have transport (r s : G) (h : composite r s = 1) : composite (a r) (a s) = 1 :=
    (@F.map_comp default default default r s).symm.trans
      ((congrArg a h).trans (F.map_id default))
  have left := transport g g⁻¹ e.1
  have right := transport g⁻¹ g e.2
  exact ⟨⟨left, right⟩, (inverseForced _ _).1 left⟩

/-- cat.group.functors steps 1–5. Both constructions, their laws and inverse arrows. -/
theorem homomorphismsAreFunctors (P : Type u) (Q : Type v) [Unique P] [Unique Q]
    (G : Type w) (H : Type x) [Group G] [Group H] :
    let K := oneObject P G
    let L := oneObject Q H
    let p : P := default
    let q : Q := default
    let c := @K.comp p p p
    let d := @L.comp q q q
    (∀ f : ProductMap G H,
      let F := toFunctor P Q f
      let a := @F.map p p
      F.obj p = q ∧ (∀ g, a g = f.val g) ∧
      (∀ g h, a (c h g) = d (a h) (a g)) ∧ a (K.id p) = L.id q) ∧
    (∀ F : Functor K L, (∀ g, (toMap F).val g = @F.map p p g) ∧
      (∀ g h, (toMap F).val (g * h) = (toMap F).val g * (toMap F).val h)) ∧
    (∀ f : ProductMap G H, toMap (toFunctor P Q f) = f) ∧
    (∀ F : Functor K L, toFunctor P Q (toMap F) = F) ∧
    (∀ (F : Functor K L) (g : G),
      let a := @F.map p p
      (d (a g) (a g⁻¹) = L.id q ∧ d (a g⁻¹) (a g) = L.id q) ∧ a g⁻¹ = (a g)⁻¹) :=
  ⟨fun f => ⟨rfl, fun _ => rfl, fun g h => preservesComposite f h g, preservesIdentity f⟩,
    fun F => ⟨fun _ => rfl, (toMap F).product⟩, mapRoundTrip P Q, functorRoundTrip,
    preservesInverse⟩

end Arche.Lessons.Category.OneObject
