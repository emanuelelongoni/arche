import Arche.Lessons.Toposes.Shared
import Arche.Lessons.Category.ExponentialExamples
import Arche.Lessons.Category.ClassifierExamples
import Mathlib.CategoryTheory.Sites.Sieves.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Graphs, sets with an action, presheaves and sheaves of sets form toposes. Mathlib's limits,
exponentials and classifiers of these categories are not used. From Mathlib come the functor category,
the sieves on an object and the lattice of open sets.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.Examples

open CategoryTheory Opposite Arche.PairCodes Arche.Lessons.Category Arche.Lessons.Category.Universal
  ProductArrows SubobjectMeets Classifiers Transposes PowerObjects Shared

universe u v w v' u'

/-! ### Subobjects as an ordered set -/

/-- The classes of subobjects are described by an ordered set `B`, if a function on the monic arrows
respects and reflects the order and is onto. -/
theorem sub_order {C : Type u'} [Category.{v'} C] {X : C} {B : Type v} [PartialOrder B] (F : Monic X → B)
    (le : ∀ a b, a.Le b ↔ F a ≤ F b) (onto : Function.Surjective F) :
    ∃ e : SubobjectMeets.Sub X ≃ B, (∀ m, e (cls m) = F m) ∧ ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b := by
  let k : SubobjectMeets.Sub X → B :=
    Quotient.lift F fun a b h => le_antisymm ((le a b).mp h.1) ((le b a).mp h.2)
  have order (a b : SubobjectMeets.Sub X) : SubobjectMeets.Sub.Le a b ↔ k a ≤ k b := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    exact le a b
  have bij : Function.Bijective k := by
    refine ⟨fun a b e => cls_antisymm ((order a b).mpr e.le) ((order b a).mpr e.ge), fun b => ?_⟩
    obtain ⟨a, rfl⟩ := onto b
    exact ⟨cls a, rfl⟩
  exact ⟨Equiv.ofBijective k bij, fun _ => rfl, order⟩

/-! ### Step 1. Graphs -/

theorem graphs : Topos MultigraphCategory.Graph.{v, v} where
  limits := complete ⟨_, ClassifierExamples.Graphs.terminal⟩ ClassifierExamples.graphs.2.1
  exponentials := ExponentialExamples.graphs.{v, v, v, v, v, v}.2.2.1
  classifier := ⟨_, _, _, ClassifierExamples.Graphs.classifier⟩

/-! ### Step 2. Sets with an action -/

section Actions

variable (G : Type w) [Group G]

/-- A set with an action of `G` from the left. -/
structure GSet : Type (max w (u + 1)) where
  carrier : Type u
  act : MulAction G carrier

variable {G}

attribute [instance] GSet.act

@[ext] structure GSet.Hom (X Y : GSet.{u} G) where
  fn : X.carrier → Y.carrier
  map : ∀ (g : G) x, fn (g • x) = g • fn x

instance : Category (GSet.{u} G) where
  Hom := GSet.Hom
  id X := ⟨id, fun _ _ => rfl⟩
  comp f k := ⟨k.fn ∘ f.fn, fun g x => (congrArg k.fn (f.map g x)).trans (k.map g _)⟩

variable {X Y Z T : GSet.{u} G}

def GSet.arrow (f : X.carrier → Y.carrier) (h : ∀ (g : G) x, f (g • x) = g • f x) : X ⟶ Y :=
  GSet.Hom.mk f h

def GSet.fn (f : X ⟶ Y) : X.carrier → Y.carrier := GSet.Hom.fn f

theorem GSet.map (f : X ⟶ Y) (g : G) (x : X.carrier) : GSet.fn f (g • x) = g • GSet.fn f x :=
  GSet.Hom.map f g x

theorem GSet.eq {f k : X ⟶ Y} (h : ∀ x, GSet.fn f x = GSet.fn k x) : f = k :=
  GSet.Hom.ext (funext h)

theorem GSet.at {f k : X ⟶ Y} (h : f = k) (x : X.carrier) : GSet.fn f x = GSet.fn k x := by rw [h]

namespace GSets

open GSet (arrow fn)

def one : GSet.{u} G := ⟨PUnit, { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }⟩

theorem terminal : Terminal (one.{u} (G := G)) := fun _ =>
  ⟨arrow (fun _ => .unit) fun _ _ => rfl, fun _ => GSet.eq fun _ => rfl⟩

/-- Limits are formed as for sets. -/
def pairs (f : X ⟶ Z) (k : Y ⟶ Z) : GSet.{u} G where
  carrier := {a : X.carrier × Y.carrier // fn f a.1 = fn k a.2}
  act :=
    { smul := fun g a => ⟨(g • a.1.1, g • a.1.2), by rw [GSet.map, GSet.map, a.2]⟩
      one_smul := fun a => Subtype.ext (Prod.ext (one_smul G _) (one_smul G _))
      mul_smul := fun g h a => Subtype.ext (Prod.ext (mul_smul g h _) (mul_smul g h _)) }

theorem pairs_pullback (f : X ⟶ Z) (k : Y ⟶ Z) : Pullback f k
    (arrow (X := pairs f k) (fun a => a.1.1) fun _ _ => rfl)
    (arrow (X := pairs f k) (fun a => a.1.2) fun _ _ => rfl) := by
  refine ⟨GSet.eq fun a => a.2, fun T a b e => ⟨arrow (fun t => ⟨(fn a t, fn b t), GSet.at e t⟩)
    fun g t => Subtype.ext (Prod.ext (GSet.map a g t) (GSet.map b g t)), ⟨rfl, rfl⟩, ?_⟩⟩
  rintro m ⟨rfl, rfl⟩
  rfl

theorem pullbacks : TradingLimits.HasPullbacks (GSet.{u} G) := fun f k => ⟨_, _, _, pairs_pullback f k⟩

def times (X Y : GSet.{u} G) : GSet.{u} G where
  carrier := X.carrier × Y.carrier
  act :=
    { smul := fun g a => (g • a.1, g • a.2)
      one_smul := fun _ => Prod.ext (one_smul G _) (one_smul G _)
      mul_smul := fun g h _ => Prod.ext (mul_smul g h _) (mul_smul g h _) }

def choice : Choice (GSet.{u} G) where
  prod := times
  fst _ _ := arrow Prod.fst fun _ _ => rfl
  snd _ _ := arrow Prod.snd fun _ _ => rfl
  binary X Y S a b := by
    refine ⟨arrow (fun s => (fn a s, fn b s)) fun g s => Prod.ext (GSet.map a g s) (GSet.map b g s),
      ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨rfl, rfl⟩
    rfl

/-- All functions `u : Y → Z`, with `(g u)(y) = g u(g⁻¹ y)`. -/
def power (Y Z : GSet.{u} G) : GSet.{u} G where
  carrier := Y.carrier → Z.carrier
  act :=
    { smul := fun g u y => g • u (g⁻¹ • y)
      one_smul := fun u => funext fun y => by
        change (1 : G) • u ((1 : G)⁻¹ • y) = u y
        rw [inv_one, one_smul, one_smul]
      mul_smul := fun g h u => funext fun y => by
        change (g * h) • u ((g * h)⁻¹ • y) = g • h • u (h⁻¹ • g⁻¹ • y)
        rw [mul_smul, mul_inv_rev, mul_smul] }

theorem power_act (g : G) (u : (power Y Z).carrier) (y : Y.carrier) : (g • u) y = g • u (g⁻¹ • y) := rfl

def ev (Y Z : GSet.{u} G) : times (power Y Z) Y ⟶ Z := arrow (fun a => a.1 a.2) fun g a => by
  change (g • a.1) (g • a.2) = g • a.1 a.2
  rw [power_act, inv_smul_smul]

/-- `f(gx, gy) = g f(x, y)` for all `g`, `x`, `y` if and only if `f̂(gx) = g f̂(x)`. -/
theorem transpose_iff (f : T.carrier × Y.carrier → Z.carrier) :
    (∀ (g : G) x y, f (g • x, g • y) = g • f (x, y)) ↔
      ∀ (g : G) x, (fun y => f (g • x, y)) = (g • (show (power Y Z).carrier from fun y => f (x, y)) :
        (power Y Z).carrier) := by
  constructor
  · intro h g x
    refine funext fun y => ?_
    rw [power_act, ← h, smul_inv_smul]
  · intro h g x y
    have := congrFun (h g x) (g • y)
    rwa [power_act, inv_smul_smul] at this

theorem power_exp (Y Z : GSet.{u} G) : IsExp choice (E := power Y Z) (B := Y) (K := Z) (ev Y Z) := by
  intro T f
  have read (h : T ⟶ power Y Z) (x : T.carrier) (y : Y.carrier) :
      fn (cross choice h Y ≫ ev Y Z) (x, y) = fn h x y := by
    have shape : cross choice h Y = (arrow (fun a => (fn h a.1, a.2)) fun g a =>
        Prod.ext (GSet.map h g a.1) rfl : times T Y ⟶ times (power Y Z) Y) := cross_eq _ _ _ rfl rfl
    rw [shape]
    rfl
  refine ⟨arrow (Y := power Y Z) (fun x y => fn f (x, y)) ((transpose_iff (fn f)).mp fun g x y =>
    GSet.map f g (x, y)), GSet.eq fun a => read _ a.1 a.2, fun h e => GSet.eq fun x => funext fun y => ?_⟩
  exact (read h x y).symm.trans (GSet.at e (x, y))

theorem mono_iff (s : X ⟶ Y) : Mono s ↔ Function.Injective (fn s) := by
  constructor
  · intro h a b e
    have := h.right_cancellation _ _ (pairs_pullback s s).comm
    exact GSet.at this ⟨(a, b), e⟩
  · exact fun h => ⟨fun a b e => GSet.eq fun x => h (GSet.at e x)⟩

/-- The truth values `⊤` and `⊥`, with the trivial action. -/
def truth : GSet.{u} G :=
  ⟨ULift Bool, { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }⟩

def yes : one.{u} (G := G) ⟶ truth := arrow (fun _ => ⟨true⟩) fun _ _ => rfl

/-- A subset that is stable under `G`. -/
def Stable (X : GSet.{u} G) (S : Set X.carrier) : Prop := ∀ (g : G) x, x ∈ S → g • x ∈ S

theorem Stable.iff {S : Set X.carrier} (h : Stable X S) (g : G) (x : X.carrier) : g • x ∈ S ↔ x ∈ S :=
  ⟨fun m => by have := h g⁻¹ _ m; rwa [inv_smul_smul] at this, h g x⟩

theorem range_stable (s : X ⟶ Y) : Stable Y (Set.range (fn s)) := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨g • x, GSet.map s g x⟩

/-- An arrow whose values lie in the image of a monic arrow factors through it. -/
theorem factor {S : GSet.{u} G} {s : S ⟶ X} (hs : Mono s) (a : T ⟶ X)
    (h : ∀ t, fn a t ∈ Set.range (fn s)) : ∃ k : T ⟶ S, k ≫ s = a := by
  choose k hk using h
  refine ⟨arrow k fun g t => (mono_iff s).mp hs ?_, GSet.eq hk⟩
  rw [hk, GSet.map, GSet.map, hk]

open Classical in
theorem classifier : Classifier (yes.{u} (G := G)) := by
  refine ⟨terminal, fun {S X} s hs => ?_⟩
  -- A function with this property is determined by `S`.
  have known (χ : X ⟶ truth) (pb : Pullback χ yes s (bang terminal S)) (x : X.carrier) :
      fn χ x = ⟨true⟩ ↔ x ∈ Set.range (fn s) := by
    constructor
    · intro e
      obtain ⟨m, hm, _⟩ := pb.mediate (pairs χ yes) _ _ (pairs_pullback χ yes).comm
      exact ⟨fn m ⟨(x, .unit), e⟩, GSet.at hm.1 ⟨(x, .unit), e⟩⟩
    · rintro ⟨z, rfl⟩
      exact GSet.at pb.comm z
  -- The characteristic function is constant on orbits.
  let χ : X ⟶ truth := arrow (fun x => ⟨decide (x ∈ Set.range (fn s))⟩) fun g x =>
    ULift.ext (decide_eq_decide.mpr ((range_stable s).iff g x))
  have value (x : X.carrier) : fn χ x = ⟨true⟩ ↔ x ∈ Set.range (fn s) := by
    change (⟨decide _⟩ : ULift Bool) = ⟨true⟩ ↔ _
    rw [ULift.ext_iff]
    exact decide_eq_true_iff
  refine ⟨χ, ⟨GSet.eq fun z => (value _).mpr ⟨z, rfl⟩, fun T a b e => ?_⟩, fun χ' pb => GSet.eq fun x => ?_⟩
  · obtain ⟨k, hk⟩ := factor hs a fun t => (value _).mp (GSet.at e t)
    exact ⟨k, ⟨hk, GSet.eq fun _ => rfl⟩, fun k' hk' => hs.right_cancellation _ _ (hk'.1.trans hk.symm)⟩
  · have := (known χ' pb x).trans (value x).symm
    refine ULift.ext (Bool.eq_iff_iff.mpr ?_)
    exact (ULift.ext_iff.symm.trans this).trans ULift.ext_iff

theorem topos : Topos (GSet.{u} G) where
  limits := complete ⟨_, terminal⟩ pullbacks
  exponentials := (hasExponentials_iff choice).mpr fun Y Z => ⟨_, _, power_exp Y Z⟩
  classifier := ⟨_, _, _, classifier⟩

/-- Step 5. The stable subsets, with the complement, form a Boolean algebra. -/
def stables (X : GSet.{u} G) : BooleanSubalgebra (Set X.carrier) where
  carrier := {S | Stable X S}
  supClosed' := fun _ hS _ hT g x h => h.imp (hS g x) (hT g x)
  infClosed' := fun _ hS _ hT g x h => ⟨hS g x h.1, hT g x h.2⟩
  compl_mem' := fun {S} (hS : Stable X S) g x (h : x ∉ S) (m : g • x ∈ S) => h ((hS.iff g x).mp m)
  bot_mem' := fun _ _ h => h.elim

theorem subobjects (X : GSet.{u} G) : ∃ e : SubobjectMeets.Sub X ≃ stables X,
    (∀ m, (e (cls m) : Set X.carrier) = Set.range (fn m.arrow)) ∧
      ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b := by
  let F (m : Monic X) : stables X := ⟨Set.range (fn m.arrow), range_stable m.arrow⟩
  have order (a b : Monic X) : a.Le b ↔ F a ≤ F b := by
    constructor
    · rintro ⟨k, hk⟩ _ ⟨x, rfl⟩
      exact ⟨fn k x, GSet.at hk x⟩
    · intro h
      exact factor b.mono a.arrow fun t => h ⟨t, rfl⟩
  have onto : Function.Surjective F := by
    rintro ⟨S, hS⟩
    let A : GSet.{u} G := ⟨S,
      { smul := fun g x => ⟨g • x.1, hS g x.1 x.2⟩
        one_smul := fun x => Subtype.ext (one_smul G _)
        mul_smul := fun g h x => Subtype.ext (mul_smul g h _) }⟩
    let i : A ⟶ X := arrow Subtype.val fun _ _ => rfl
    exact ⟨⟨A, i, (mono_iff i).mpr Subtype.val_injective⟩, Subtype.ext Subtype.range_coe⟩
  obtain ⟨e, h, le⟩ := sub_order F order onto
  exact ⟨e, fun m => congrArg Subtype.val (h m), le⟩

end GSets

end Actions

/-! ### Step 3. Presheaves -/

/-- The functors `C^op → Set`. -/
abbrev Psh (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ Type u

namespace Psh

section General

variable {C : Type u} [SmallCategory C]

/-- `F(c)`. -/
abbrev El (F : Psh C) (c : C) : Type u := F.obj (op c)

/-- `F(g)(x)` for `g : d → c` and `x ∈ F(c)`. -/
def res (F : Psh C) {c d : C} (g : d ⟶ c) (x : El F c) : El F d := F.map g.op x

theorem res_id (F : Psh C) {c : C} (x : El F c) : res F (𝟙 c) x = x :=
  types_congr_hom (F.map_id (op c)) x

theorem res_res (F : Psh C) {c d e : C} (g : d ⟶ c) (h : e ⟶ d) (x : El F c) :
    res F h (res F g x) = res F (h ≫ g) x := (types_congr_hom (F.map_comp g.op h.op) x).symm

/-- A functor from its values and restrictions. -/
def make (O : C → Type u) (r : ∀ {c d : C}, (d ⟶ c) → O c → O d) (one : ∀ {c} (x : O c), r (𝟙 c) x = x)
    (comp : ∀ {c d e : C} (g : d ⟶ c) (h : e ⟶ d) (x : O c), r h (r g x) = r (h ≫ g) x) : Psh C where
  obj c := O c.unop
  map f := ↾(r f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => one x
  map_comp f k := ConcreteCategory.hom_ext _ _ fun x => (comp f.unop k.unop x).symm

variable {F G H T : Psh C}

def val (f : F ⟶ G) {c : C} (x : El F c) : El G c := f.app (op c) x

theorem val_res (f : F ⟶ G) {c d : C} (g : d ⟶ c) (x : El F c) : val f (res F g x) = res G g (val f x) :=
  types_congr_hom (f.naturality g.op) x

def arrow (φ : ∀ c, El F c → El G c)
    (nat : ∀ {c d : C} (g : d ⟶ c) (x : El F c), φ d (res F g x) = res G g (φ c x)) : F ⟶ G where
  app c := ↾(φ c.unop)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => nat f.unop x

theorem eq {f k : F ⟶ G} (h : ∀ (c : C) (x : El F c), val f x = val k x) : f = k :=
  NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => h c.unop x)

theorem congr {f k : F ⟶ G} (h : f = k) {c : C} (x : El F c) : val f x = val k x := by rw [h]

/-! Limits are formed at each object. -/

def one : Psh C := make (fun _ => PUnit) (fun _ x => x) (fun _ => rfl) fun _ _ _ => rfl

theorem terminal : Terminal (one (C := C)) := fun _ =>
  ⟨arrow (fun _ _ => .unit) fun _ _ => rfl, fun _ => eq fun _ _ => rfl⟩

def pairs (f : F ⟶ H) (k : G ⟶ H) : Psh C :=
  make (fun c => {a : El F c × El G c // val f a.1 = val k a.2})
    (fun g a => ⟨(res F g a.1.1, res G g a.1.2), by rw [val_res, val_res, a.2]⟩)
    (fun a => Subtype.ext (Prod.ext (res_id F _) (res_id G _)))
    fun g h a => Subtype.ext (Prod.ext (res_res F g h _) (res_res G g h _))

def left (f : F ⟶ H) (k : G ⟶ H) : pairs f k ⟶ F := arrow (F := pairs f k) (fun _ a => a.1.1) fun _ _ => rfl

def right (f : F ⟶ H) (k : G ⟶ H) : pairs f k ⟶ G := arrow (F := pairs f k) (fun _ a => a.1.2) fun _ _ => rfl

theorem pairs_pullback (f : F ⟶ H) (k : G ⟶ H) : Pullback f k (left f k) (right f k) := by
  refine ⟨eq fun _ a => a.2, fun T a b e => ⟨arrow (G := pairs f k) (fun _ t => ⟨(val a t, val b t), congr e t⟩)
    fun g t => Subtype.ext (Prod.ext (val_res a g t) (val_res b g t)), ⟨rfl, rfl⟩, ?_⟩⟩
  rintro m ⟨rfl, rfl⟩
  rfl

def times (F G : Psh C) : Psh C :=
  make (fun c => El F c × El G c) (fun g a => (res F g a.1, res G g a.2))
    (fun _ => Prod.ext (res_id F _) (res_id G _)) fun g h _ => Prod.ext (res_res F g h _) (res_res G g h _)

def choice : Choice (Psh C) where
  prod := times
  fst F G := arrow (F := times F G) (fun _ a => a.1) fun _ _ => rfl
  snd F G := arrow (F := times F G) (fun _ a => a.2) fun _ _ => rfl
  binary F G S a b := by
    refine ⟨arrow (G := times F G) (fun _ s => (val a s, val b s))
      fun g s => Prod.ext (val_res a g s) (val_res b g s), ⟨rfl, rfl⟩, ?_⟩
    rintro m ⟨rfl, rfl⟩
    rfl

/-- A natural transformation `C(·,c) × G ⟶ H`: arrows `t(g, y) ∈ H(d)` for `g : d → c`, `y ∈ G(d)`. -/
def Fam (G H : Psh C) (c : C) : Type u :=
  {t : ∀ d : C, (d ⟶ c) → El G d → El H d //
    ∀ {d e : C} (g : d ⟶ c) (h : e ⟶ d) (y : El G d), res H h (t d g y) = t e (h ≫ g) (res G h y)}

theorem Fam.ext {c : C} {t t' : Fam G H c} (h : ∀ d g y, t.1 d g y = t'.1 d g y) : t = t' :=
  Subtype.ext (funext fun d => funext fun g => funext fun y => h d g y)

/-- The exponential `H^G`. -/
def power (G H : Psh C) : Psh C :=
  make (Fam G H) (fun g t => ⟨fun d k y => t.1 d (k ≫ g) y, fun {_ e} k h y =>
      (t.2 (k ≫ g) h y).trans (congrArg (fun l => t.1 e l (res G h y)) (Category.assoc h k g).symm)⟩)
    (fun t => Fam.ext fun d k y => congrArg (fun k => t.1 d k y) (Category.comp_id k))
    fun g h t => Fam.ext fun d k y => congrArg (fun k => t.1 d k y) (Category.assoc k h g)

def ev (G H : Psh C) : times (power G H) G ⟶ H :=
  arrow (F := times (power G H) G) (fun c a => (show Fam G H c from a.1).1 c (𝟙 c) a.2) fun {c d} g a => by
    have := (show Fam G H c from a.1).2 (𝟙 c) g a.2
    rw [this]
    change (show Fam G H c from a.1).1 d (𝟙 d ≫ g) _ = _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- The transpose: `f̂(x)(g, y) = f(F(g)(x), y)`. -/
def hat (f : times F G ⟶ H) : F ⟶ power G H :=
  arrow (G := power G H) (fun c x => (⟨fun d g y => val f (c := d) (res F g x, y), fun {d e} g h y =>
      (val_res f (c := d) h (res F g x, y)).symm.trans
        (congrArg (fun z => val f (c := e) (z, res G h y)) (res_res F g h x))⟩ : Fam G H c))
    fun {_ _} g x => Fam.ext fun e k y =>
      congrArg (fun z => val f (c := e) (z, y)) (res_res F g k x)

theorem read_cross (h : F ⟶ power G H) {c : C} (x : El F c) (y : El G c) :
    val (cross choice h G ≫ ev G H) (c := c) (x, y) = (show Fam G H c from val h x).1 c (𝟙 c) y := by
  have shape : cross choice h G = (arrow (F := times F G) (G := times (power G H) G)
      (fun _ a => (val h a.1, a.2)) fun g a => Prod.ext (val_res h g a.1) rfl) := cross_eq _ _ _ rfl rfl
  rw [shape]
  rfl

theorem power_exp (G H : Psh C) : IsExp choice (E := power G H) (B := G) (K := H) (ev G H) := by
  intro F f
  refine ⟨hat f, eq fun c a => ?_, fun h e => eq fun c x => Fam.ext fun d g y => ?_⟩
  · refine (read_cross (hat f) a.1 a.2).trans ?_
    exact congrArg (fun z => val f (c := c) (z, a.2)) (res_id F a.1)
  · -- By naturality `h` is known from its values at identities.
    have nat : (show Fam G H d from val h (res F g x)).1 d (𝟙 d) y =
        (show Fam G H c from val h x).1 d (𝟙 d ≫ g) y := by rw [val_res]; rfl
    rw [Category.id_comp] at nat
    exact nat.symm.trans ((read_cross h (res F g x) y).symm.trans (congr e _))

/-- A natural transformation whose values lie in the image of an injective one factors through it. -/
theorem factor {s : F ⟶ G} (inj : ∀ c, Function.Injective (val s (c := c))) (a : T ⟶ G)
    (h : ∀ c (t : El T c), val a t ∈ Set.range (val s (c := c))) : ∃ k : T ⟶ F, k ≫ s = a := by
  choose k hk using h
  refine ⟨arrow k fun g t => inj _ ?_, eq hk⟩
  rw [hk, val_res, val_res, hk]

theorem injective {s : F ⟶ G} (h : left s s = right s s) (c : C) : Function.Injective (val s (c := c)) :=
  fun a b e => congr h (c := c) ⟨(a, b), e⟩

theorem mono_iff (s : F ⟶ G) : Mono s ↔ ∀ c, Function.Injective (val s (c := c)) :=
  ⟨fun h => injective (h.right_cancellation _ _ (pairs_pullback s s).comm),
    fun h => ⟨fun _ _ e => eq fun c x => h c (congr e x)⟩⟩

/-- The sieves on `c`, with `g^*S = {f : gf ∈ S}`. -/
def truth : Psh C :=
  make (fun c => Sieve c) (fun g S => S.pullback g) (fun S => Sieve.ext fun _ f => by simp)
    fun g h S => Sieve.ext fun _ f => by simp [Sieve.pullback_apply]

def yes : one (C := C) ⟶ truth := arrow (G := truth) (fun c _ => (⊤ : Sieve c)) fun _ _ => Sieve.ext fun _ _ => Iff.rfl

theorem truth_res {c d e : C} (g : d ⟶ c) (S : El (truth (C := C)) c) (f : e ⟶ d) :
    (show Sieve d from res truth g S) f ↔ (show Sieve c from S) (f ≫ g) := Iff.rfl

theorem isTop {c : C} (S : Sieve c) : S = ⊤ ↔ S (𝟙 c) := (Sieve.id_mem_iff_eq_top).symm

/-- `χ(x)` is the set of all `f` with `X(f)(x) ∈ S`. -/
def mark (s : F ⟶ G) : G ⟶ truth :=
  arrow (G := truth) (fun c x => (⟨fun d f => res G f x ∈ Set.range (val s (c := d)), by
      rintro d e f ⟨z, hz⟩ g
      exact ⟨res F g z, by rw [val_res, hz, res_res]⟩⟩ : Sieve c))
    fun g x => Sieve.ext fun d f => by
      change res G f (res G g x) ∈ _ ↔ res G (f ≫ g) x ∈ _
      rw [res_res]

theorem mark_top (s : F ⟶ G) {c : C} (x : El G c) :
    (show Sieve c from val (mark s) x) = ⊤ ↔ x ∈ Set.range (val s (c := c)) := by
  rw [isTop]
  change res G (𝟙 c) x ∈ _ ↔ _
  rw [res_id]

/-- A transformation `χ'` with `χ'(x) = ⊤` exactly for `x ∈ S` is `χ`. -/
theorem mark_only (s : F ⟶ G) (χ : G ⟶ truth) (h : ∀ c (x : El G c),
    (show Sieve c from val χ x) = ⊤ ↔ x ∈ Set.range (val s (c := c))) : χ = mark s := by
  refine eq fun c x => Sieve.ext fun d f => ?_
  have e : (show Sieve d from val χ (res G f x)) (𝟙 d) ↔ (show Sieve c from val χ x) f := by
    rw [val_res, truth_res, Category.id_comp]
  exact e.symm.trans ((isTop _).symm.trans (h d _))

theorem classifier : Classifier (yes (C := C)) := by
  refine ⟨terminal, fun {F G} s hs => ⟨mark s, ⟨eq fun c z => (mark_top s _).mpr ⟨z, rfl⟩, fun T a b e => ?_⟩,
    fun χ pb => mark_only s χ fun c x => ⟨fun e => ?_, ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := factor ((mono_iff s).mp hs) a fun c t => (mark_top s _).mp (congr e t)
    exact ⟨k, ⟨hk, eq fun _ _ => rfl⟩, fun k' hk' => hs.right_cancellation _ _ (hk'.1.trans hk.symm)⟩
  · obtain ⟨m, hm, _⟩ := pb.mediate (pairs χ yes) _ _ (pairs_pullback χ yes).comm
    exact ⟨val m (c := c) ⟨(x, .unit), e⟩, congr hm.1 (c := c) ⟨(x, .unit), e⟩⟩
  · rintro ⟨z, rfl⟩
    exact congr pb.comm z

theorem topos : Topos (Psh C) where
  limits := complete ⟨_, terminal⟩ fun f k => ⟨_, _, _, pairs_pullback f k⟩
  exponentials := (hasExponentials_iff choice).mpr fun Y Z => ⟨_, _, power_exp Y Z⟩
  classifier := ⟨_, _, _, classifier⟩

end General

end Psh

/-! ### Step 4. Sheaves -/

namespace Sheaves

open TopologicalSpace Psh

variable {X : Type u} [TopologicalSpace X]

/-- The restriction of a section over `U` to `V ⊆ U`. -/
abbrev cut (F : Psh (Opens X)) {U V : Opens X} (h : V ≤ U) (x : El F U) : El F V := res F (homOfLE h) x

theorem cut_cut (F : Psh (Opens X)) {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (x : El F U) :
    cut F k (cut F h x) = cut F (k.trans h) x := res_res F _ _ x

/-- top.sheaves.sheaf, for presheaves of sets. The `U_i` are open sets with the union `V`. -/
def IsSheaf (F : Psh (Opens X)) : Prop :=
  ∀ {I : Type u} (U : I → Opens X) (V : Opens X) (sub : ∀ i, U i ≤ V) (_cover : ∀ x ∈ V, ∃ i, x ∈ U i)
    (s : ∀ i, El F (U i)),
    (∀ i j, cut F (inf_le_left : U i ⊓ U j ≤ U i) (s i) = cut F (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
      ∃! x : El F V, ∀ i, cut F (sub i) x = s i

/-- The category of the sheaves of sets on `X`, a full subcategory of the presheaves. -/
abbrev Shf (X : Type u) [TopologicalSpace X] := ObjectProperty.FullSubcategory (IsSheaf (X := X))

variable {F G H : Shf X}

abbrev up (f : F.obj ⟶ G.obj) : F ⟶ G := ObjectProperty.homMk f

/-! A full subcategory reflects universal properties. -/

theorem reflect {A B Z P : Shf X} {f : A ⟶ Z} {k : B ⟶ Z} {p : P ⟶ A} {q : P ⟶ B}
    (h : Pullback f.hom k.hom p.hom q.hom) : Pullback f k p q := by
  refine ⟨ObjectProperty.hom_ext _ h.comm, fun T a b e => ?_⟩
  obtain ⟨m, ⟨ha, hb⟩, only⟩ := h.mediate T.obj a.hom b.hom (congrArg (·.hom) e)
  exact ⟨up m, ⟨ObjectProperty.hom_ext _ ha, ObjectProperty.hom_ext _ hb⟩, fun m' hm' =>
    ObjectProperty.hom_ext _ (only m'.hom ⟨congrArg (·.hom) hm'.1, congrArg (·.hom) hm'.2⟩)⟩

/-- The condition of gluing is inherited by limits. -/
theorem one_sheaf : IsSheaf (one (C := Opens X)) := fun _ _ _ _ _ _ =>
  ⟨.unit, fun _ => rfl, fun _ _ => rfl⟩

theorem pairs_sheaf {F G H : Psh (Opens X)} (hF : IsSheaf F) (hG : IsSheaf G) (hH : IsSheaf H) (f : F ⟶ H)
    (k : G ⟶ H) : IsSheaf (pairs f k) := by
  intro I U V sub cover s agree
  obtain ⟨x, hx, onlyx⟩ := hF U V sub cover (fun i => (s i).1.1) fun i j =>
    congrArg (fun a => a.1.1) (agree i j)
  obtain ⟨y, hy, onlyy⟩ := hG U V sub cover (fun i => (s i).1.2) fun i j =>
    congrArg (fun a => a.1.2) (agree i j)
  have same : val f x = val k y := by
    refine (hH U V sub cover (fun i => val f (s i).1.1) fun i j => ?_).unique (fun i => ?_) fun i => ?_
    · exact (val_res f _ _).symm.trans ((congrArg (val f) (congrArg (fun a => a.1.1) (agree i j))).trans
        (val_res f _ _))
    · exact (val_res f _ _).symm.trans (congrArg (val f) (hx i))
    · exact (val_res k _ _).symm.trans ((congrArg (val k) (hy i)).trans (s i).2.symm)
  refine ⟨⟨(x, y), same⟩, fun i => Subtype.ext (Prod.ext (hx i) (hy i)), fun a ha => ?_⟩
  exact Subtype.ext (Prod.ext (onlyx _ fun i => congrArg (fun a => a.1.1) (ha i))
    (onlyy _ fun i => congrArg (fun a => a.1.2) (ha i)))

theorem times_sheaf {F G : Psh (Opens X)} (hF : IsSheaf F) (hG : IsSheaf G) : IsSheaf (times F G) := by
  intro I U V sub cover s agree
  obtain ⟨x, hx, onlyx⟩ := hF U V sub cover (fun i => (s i).1) fun i j => congrArg Prod.fst (agree i j)
  obtain ⟨y, hy, onlyy⟩ := hG U V sub cover (fun i => (s i).2) fun i j => congrArg Prod.snd (agree i j)
  exact ⟨(x, y), fun i => Prod.ext (hx i) (hy i), fun a ha => Prod.ext
    (onlyx _ fun i => congrArg Prod.fst (ha i)) (onlyy _ fun i => congrArg Prod.snd (ha i))⟩

theorem terminal : Terminal (⟨one, one_sheaf⟩ : Shf X) := fun F =>
  ⟨up (Psh.terminal F.obj).choose, fun _ => ObjectProperty.hom_ext _ (Psh.eq fun _ _ => rfl)⟩

theorem pullback_pairs (f : F ⟶ H) (k : G ⟶ H) :
    Pullback (P := ⟨pairs f.hom k.hom, pairs_sheaf F.2 G.2 H.2 f.hom k.hom⟩) f k
      (up (left f.hom k.hom)) (up (right f.hom k.hom)) :=
  reflect (pairs_pullback f.hom k.hom)

def choice : Choice (Shf X) where
  prod F G := ⟨times F.obj G.obj, times_sheaf F.2 G.2⟩
  fst F G := up (Psh.choice.fst F.obj G.obj)
  snd F G := up (Psh.choice.snd F.obj G.obj)
  binary F G S a b := by
    obtain ⟨m, ⟨ha, hb⟩, only⟩ := Psh.choice.binary F.obj G.obj S.obj a.hom b.hom
    exact ⟨up m, ⟨ObjectProperty.hom_ext _ ha, ObjectProperty.hom_ext _ hb⟩, fun m' hm' =>
      ObjectProperty.hom_ext _ (only m'.hom ⟨congrArg (·.hom) hm'.1, congrArg (·.hom) hm'.2⟩)⟩

/-- If `H` is a sheaf and `G` any presheaf, `H^G` is a sheaf. -/
theorem power_sheaf (G : Psh (Opens X)) {H : Psh (Opens X)} (hH : IsSheaf H) : IsSheaf (power G H) := by
  intro I U V sub cover s agree
  let t (i : I) : Fam G H (U i) := s i
  -- The value of `t_i` at `y` restricted to an open subset of `W ∩ U_i`.
  let at' {W : Opens X} (y : El G W) (i : I) {W' : Opens X} (h : W' ≤ W) (k : W' ≤ U i) : El H W' :=
    (t i).1 W' (homOfLE k) (cut G h y)
  have shrink {W : Opens X} (y : El G W) (i : I) {W' W'' : Opens X} (h : W' ≤ W) (k : W' ≤ U i)
      (l : W'' ≤ W') : cut H l (at' y i h k) = at' y i (l.trans h) (l.trans k) := by
    refine ((t i).2 (homOfLE k) (homOfLE l) (cut G h y)).trans ?_
    change (t i).1 W'' _ (cut G l (cut G h y)) = _
    rw [cut_cut]
    rfl
  have same {W : Opens X} (y : El G W) (i j : I) {W' : Opens X} (h : W' ≤ W) (k : W' ≤ U i) (k' : W' ≤ U j) :
      at' y i h k = at' y j h k' := by
    have := congrArg (fun a : Fam G H (U i ⊓ U j) => a.1 W' (homOfLE (le_inf k k')) (cut G h y)) (agree i j)
    exact this
  -- Gluing the values on `y ∈ G(W)`.
  have glue {W : Opens X} (hW : W ≤ V) (y : El G W) : ∃! z : El H W, ∀ i,
      cut H (inf_le_left : W ⊓ U i ≤ W) z = at' y i inf_le_left inf_le_right := by
    refine hH (fun i => W ⊓ U i) W (fun i => inf_le_left) (fun x hx => ?_) _ fun i j => ?_
    · obtain ⟨i, hi⟩ := cover x (hW hx)
      exact ⟨i, hx, hi⟩
    · rw [shrink, shrink]
      exact same y i j _ _ _
  choose z hz only using @glue
  -- The glued value also has the right restriction to every smaller set.
  have small {W : Opens X} (hW : W ≤ V) (y : El G W) (i : I) {W' : Opens X} (h : W' ≤ W) (k : W' ≤ U i) :
      cut H h (z hW y) = at' y i h k := by
    have := congrArg (cut H (le_inf h k)) (hz hW y i)
    rw [cut_cut, shrink] at this
    exact this
  let r : Fam G H V := ⟨fun W g y => z (leOfHom g) y, fun {W W'} g h y => by
    refine only _ _ _ fun i => ?_
    change cut H _ (cut H (leOfHom h) (z _ y)) = _
    rw [cut_cut, small _ y i _ inf_le_right]
    change _ = (t i).1 _ _ (cut G _ (cut G (leOfHom h) y))
    rw [cut_cut]⟩
  refine ⟨r, fun i => Fam.ext fun W g y => ?_, fun r' hr' => Fam.ext fun W g y => ?_⟩
  · have := small ((leOfHom g).trans (sub i)) y i le_rfl (leOfHom g)
    have e := res_id H (z ((leOfHom g).trans (sub i)) y)
    change z _ y = (t i).1 W g y
    refine (e.symm.trans this).trans ?_
    exact congrArg ((t i).1 W g) (res_id G y)
  · refine only _ _ _ fun i => ?_
    have := congrArg (fun a : Fam G H (U i) => a.1 (W ⊓ U i) (homOfLE inf_le_right)
      (cut G inf_le_left y)) (hr' i)
    refine Eq.trans ?_ this
    exact (show Fam G H V from r').2 g (homOfLE inf_le_left) y

theorem power_exp (G H : Shf X) : IsExp choice (E := ⟨power G.obj H.obj, power_sheaf G.obj H.2⟩)
    (B := G) (K := H) (up (Psh.ev G.obj H.obj)) := by
  intro F f
  have shape (h : F ⟶ ⟨power G.obj H.obj, power_sheaf G.obj H.2⟩) :
      cross choice h G = up (cross Psh.choice h.hom G.obj) :=
    cross_eq _ _ _ (ObjectProperty.hom_ext _ (cross_fst Psh.choice h.hom G.obj))
      (ObjectProperty.hom_ext _ (cross_snd Psh.choice h.hom G.obj))
  obtain ⟨h, hh, only⟩ := Psh.power_exp G.obj H.obj F.obj f.hom
  refine ⟨up (G := ⟨power G.obj H.obj, power_sheaf G.obj H.2⟩) h, ?_, fun h' e => ObjectProperty.hom_ext _ (only h'.hom ?_)⟩
  · refine (congrArg (· ≫ _) (shape _)).trans ?_
    exact ObjectProperty.hom_ext _ hh
  · change cross choice h' G ≫ _ = f at e
    rw [shape] at e
    exact congrArg (·.hom) e

/-- `Ω(U)` is the set of the open subsets of `U`, restricted by `W ↦ W ∩ V`. -/
def truth (X : Type u) [TopologicalSpace X] : Psh (Opens X) :=
  make (fun U => {W : Opens X // W ≤ U}) (fun {_ V} _ W => ⟨W.1 ⊓ V, inf_le_right⟩)
    (fun W => Subtype.ext (inf_eq_left.mpr W.2))
    fun {_ _ _} _ h W => Subtype.ext (by
      change W.1 ⊓ _ ⊓ _ = W.1 ⊓ _
      rw [inf_assoc, inf_eq_right.mpr (leOfHom h)])

theorem truth_sheaf : IsSheaf (truth X) := by
  intro I U V sub cover s agree
  have meet (i j : I) : (s i).1 ⊓ U j ≤ (s j).1 := by
    have e : (s i).1 ⊓ (U i ⊓ U j) = (s j).1 ⊓ (U i ⊓ U j) := congrArg Subtype.val (agree i j)
    calc
      (s i).1 ⊓ U j = (s i).1 ⊓ (U i ⊓ U j) := by rw [← inf_assoc, inf_eq_left.mpr (s i).2]
      _ ≤ (s j).1 := e.le.trans inf_le_left
  refine ⟨⟨⨆ i, (s i).1, iSup_le fun i => (s i).2.trans (sub i)⟩, fun i => Subtype.ext ?_, fun W hW =>
    Subtype.ext ?_⟩
  · change (⨆ i, (s i).1) ⊓ U i = (s i).1
    refine le_antisymm ?_ (le_inf (le_iSup (fun i => (s i).1) i) (s i).2)
    rw [iSup_inf_eq]
    exact iSup_le fun j => meet j i
  · have e (i : I) : W.1 ⊓ U i = (s i).1 := congrArg Subtype.val (hW i)
    refine le_antisymm (fun x hx => ?_) (iSup_le fun i => (e i).ge.trans inf_le_left)
    obtain ⟨i, hi⟩ := cover x (W.2 hx)
    exact Opens.mem_iSup.mpr ⟨i, (e i).le ⟨hx, hi⟩⟩

abbrev Ω (X : Type u) [TopologicalSpace X] : Shf X := ⟨truth X, truth_sheaf⟩

abbrev unit (X : Type u) [TopologicalSpace X] : Shf X := ⟨one, one_sheaf⟩

/-- `⊤_U` is `U`. -/
def yes : unit X ⟶ Ω X := up (arrow (G := truth X) (fun U _ => ⟨U, le_rfl⟩) fun g _ =>
  Subtype.ext (inf_eq_right.mpr (leOfHom g)).symm)

/-- A monic arrow of sheaves is injective on each open set: its kernel pair is a sheaf. -/
theorem mono_iff (s : F ⟶ G) : Mono s ↔ ∀ U, Function.Injective (val s.hom (c := U)) := by
  constructor
  · intro h
    exact Psh.injective (congrArg (·.hom) (h.right_cancellation _ _ (pullback_pairs s s).comm))
  · exact fun h => ⟨fun _ _ e => ObjectProperty.hom_ext _ (Psh.eq fun c x => h c (congr (congrArg (·.hom) e) x))⟩

/-- `χ(x)`, the union of all open `V ⊆ U` with `x|_V ∈ S(V)`. -/
def stage (s : F ⟶ G) {U : Opens X} (x : El G.obj U) : Opens X :=
  sSup {V | ∃ h : V ≤ U, cut G.obj h x ∈ Set.range (val s.hom (c := V))}

theorem stage_le (s : F ⟶ G) {U : Opens X} (x : El G.obj U) : stage s x ≤ U := sSup_le fun _ h => h.1

/-- As `S` is a sheaf, `x|_χ(x)` lies in `S`. -/
theorem stage_mem (s : F ⟶ G) (hs : Mono s) {U : Opens X} (x : El G.obj U) :
    cut G.obj (stage_le s x) x ∈ Set.range (val s.hom (c := stage s x)) := by
  have inj := (mono_iff s).mp hs
  let I : Type u := {V : Opens X // ∃ h : V ≤ U, cut G.obj h x ∈ Set.range (val s.hom (c := V))}
  have hI (i : I) : ∃ z, val s.hom z = cut G.obj i.2.1 x := i.2.2
  choose z hz using hI
  have le (i : I) : i.1 ≤ stage s x := le_sSup i.2
  have cover : ∀ y ∈ stage s x, ∃ i : I, y ∈ i.1 := by
    intro y hy
    obtain ⟨V, hV, m⟩ := Opens.mem_sSup.mp hy
    exact ⟨⟨V, hV⟩, m⟩
  obtain ⟨w, hw, _⟩ := F.2 (fun i : I => i.1) (stage s x) le cover z fun i j => by
    refine inj _ ?_
    rw [val_res, val_res, hz, hz]
    exact (cut_cut G.obj _ _ x).trans (cut_cut G.obj _ _ x).symm
  refine ⟨w, (G.2 (fun i : I => i.1) (stage s x) le cover (fun i => cut G.obj i.2.1 x) fun i j =>
    (cut_cut G.obj _ _ x).trans (cut_cut G.obj _ _ x).symm).unique (fun i => ?_) fun i => cut_cut G.obj _ _ x⟩
  exact (val_res s.hom _ w).symm.trans ((congrArg (val s.hom) (hw i)).trans (hz i))

/-- `V ⊆ χ(x)` if and only if `x|_V ∈ S(V)`. -/
theorem le_stage (s : F ⟶ G) (hs : Mono s) {U V : Opens X} (h : V ≤ U) (x : El G.obj U) :
    V ≤ stage s x ↔ cut G.obj h x ∈ Set.range (val s.hom (c := V)) := by
  constructor
  · intro k
    obtain ⟨z, hz⟩ := stage_mem s hs x
    refine ⟨cut F.obj k z, ?_⟩
    rw [val_res, hz]
    exact cut_cut G.obj _ _ x
  · exact fun m => le_sSup ⟨h, m⟩

def mark (s : F ⟶ G) (hs : Mono s) : G ⟶ Ω X :=
  up (arrow (G := truth X) (fun U x => ⟨stage s x, stage_le s x⟩) fun {U V} g x => Subtype.ext (by
    -- `χ` is compatible with restriction.
    change stage s (cut G.obj (leOfHom g) x) = stage s x ⊓ V
    refine eq_of_forall_le_iff fun W => ?_
    constructor
    · intro h
      have hW : W ≤ V := h.trans (stage_le s _)
      refine le_inf ((le_stage s hs (hW.trans (leOfHom g)) x).mpr ?_) hW
      have := (le_stage s hs hW _).mp h
      rwa [cut_cut] at this
    · intro h
      have hW : W ≤ V := h.trans inf_le_right
      refine (le_stage s hs hW _).mpr ?_
      rw [cut_cut]
      exact (le_stage s hs _ x).mp (h.trans inf_le_left)))

/-- `x ∈ S(U)` if and only if `χ(x) = U`. -/
theorem mark_top (s : F ⟶ G) (hs : Mono s) {U : Opens X} (x : El G.obj U) :
    val (mark s hs).hom x = (⟨U, le_rfl⟩ : {W : Opens X // W ≤ U}) ↔ x ∈ Set.range (val s.hom (c := U)) := by
  have e : cut G.obj (le_refl U) x = x := res_id G.obj x
  have := le_stage s hs (le_refl U) x
  rw [e] at this
  rw [← this]
  exact ⟨fun h => (congrArg Subtype.val h).ge, fun h => Subtype.ext (le_antisymm (stage_le s x) h)⟩

/-- An open `V` lies in `χ'(x)` if and only if `χ'(x|_V) = V`. -/
theorem le_value (χ : G ⟶ Ω X) {U V : Opens X} (h : V ≤ U) (x : El G.obj U) :
    V ≤ (show {W : Opens X // W ≤ U} from val χ.hom x).1 ↔
      val χ.hom (cut G.obj h x) = (⟨V, le_rfl⟩ : {W : Opens X // W ≤ V}) := by
  rw [val_res]
  exact ⟨fun e => Subtype.ext (inf_eq_right.mpr e), fun e => inf_eq_right.mp (congrArg Subtype.val e)⟩

theorem classifier : Classifier (yes (X := X)) := by
  refine ⟨terminal, fun {F G} s hs => ⟨mark s hs, ⟨ObjectProperty.hom_ext _ (Psh.eq fun U z =>
    (mark_top s hs _).mpr ⟨z, rfl⟩), fun T a b e => ?_⟩, fun χ pb => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Psh.factor ((mono_iff s).mp hs) a.hom fun U t =>
      (mark_top s hs _).mp (congr (congrArg (·.hom) e) t)
    exact ⟨up k, ⟨ObjectProperty.hom_ext _ hk, ObjectProperty.hom_ext _ (Psh.eq fun _ _ => rfl)⟩,
      fun k' hk' => hs.right_cancellation _ _ (hk'.1.trans (ObjectProperty.hom_ext _ hk).symm)⟩
  · have top (U : Opens X) (x : El G.obj U) :
        val χ.hom x = (⟨U, le_rfl⟩ : {W : Opens X // W ≤ U}) ↔ x ∈ Set.range (val s.hom (c := U)) := by
      constructor
      · intro e
        obtain ⟨m, hm, _⟩ := pb.mediate _ _ _ (pullback_pairs χ yes).comm
        let a : El (Psh.pairs χ.hom yes.hom) U := ⟨(x, .unit), e⟩
        exact ⟨val m.hom a, congr (congrArg (·.hom) hm.1) a⟩
      · rintro ⟨z, rfl⟩
        exact congr (congrArg (·.hom) pb.comm) z
    refine ObjectProperty.hom_ext _ (Psh.eq fun U x => Subtype.ext (eq_of_forall_le_iff fun W => ?_))
    constructor
    · intro h
      have hW : W ≤ U := h.trans (show {W : Opens X // W ≤ U} from val χ.hom x).2
      exact (le_value (mark s hs) hW x).mpr ((mark_top s hs _).mpr ((top W _).mp ((le_value χ hW x).mp h)))
    · intro h
      have hW : W ≤ U := h.trans (stage_le s x)
      exact (le_value χ hW x).mpr ((top W _).mpr ((mark_top s hs _).mp ((le_value (mark s hs) hW x).mp h)))

theorem topos : Topos (Shf X) where
  limits := complete ⟨_, terminal⟩ fun f k => ⟨_, _, _, pullback_pairs f k⟩
  exponentials := (hasExponentials_iff choice).mpr fun Y Z => ⟨_, _, power_exp Y Z⟩
  classifier := ⟨_, _, _, classifier⟩

/-! ### Step 5. The subsheaves of the terminal sheaf -/

/-- The subsheaf of the terminal sheaf given by an open `W`: it has a section over `U` if `U ⊆ W`. -/
def inside (W : Opens X) : Psh (Opens X) :=
  make (fun U => ULift (PLift (U ≤ W))) (fun g h => ⟨⟨(leOfHom g).trans h.down.down⟩⟩) (fun _ => rfl) fun _ _ _ => rfl

theorem inside_sheaf (W : Opens X) : IsSheaf (inside W) := by
  intro I U V _ cover s _
  refine ⟨⟨⟨fun x hx => ?_⟩⟩, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ := cover x hx
  exact (s i).down.down hi

def member (W : Opens X) : (⟨inside W, inside_sheaf W⟩ : Shf X) ⟶ unit X :=
  up (arrow (F := inside W) (G := one) (fun _ _ => .unit) fun _ _ => rfl)

theorem subobjects (X : Type u) [TopologicalSpace X] : ∃ e : SubobjectMeets.Sub (unit X) ≃ Opens X,
    ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b := by
  let F (m : Monic (unit X)) : Opens X := stage m.arrow (U := ⊤) (PUnit.unit : PUnit)
  have mem (m : Monic (unit X)) (V : Opens X) : V ≤ F m ↔ Nonempty (El m.source.obj V) :=
    (le_stage m.arrow m.mono le_top _).trans ⟨fun ⟨z, _⟩ => ⟨z⟩, fun ⟨z⟩ => ⟨z, rfl⟩⟩
  have order (a b : Monic (unit X)) : a.Le b ↔ F a ≤ F b := by
    constructor
    · rintro ⟨k, _⟩
      obtain ⟨z⟩ := (mem a (F a)).mp le_rfl
      exact (mem b _).mpr ⟨val k.hom z⟩
    · intro h
      obtain ⟨k, hk⟩ := Psh.factor ((mono_iff b.arrow).mp b.mono) a.arrow.hom fun U t => by
        obtain ⟨z⟩ := (mem b U).mp (((mem a U).mpr ⟨t⟩).trans h)
        exact ⟨z, rfl⟩
      exact ⟨up k, ObjectProperty.hom_ext _ hk⟩
  have onto : Function.Surjective F := fun W => by
    let m : Monic (unit X) := ⟨_, member W, (mono_iff _).mpr fun _ ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _ => rfl⟩
    refine ⟨m, eq_of_forall_le_iff fun V => (mem m V).trans ⟨fun ⟨z⟩ => z.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩⟩
  obtain ⟨e, _, le⟩ := sub_order F order onto
  exact ⟨e, le⟩

/-- For `W = ℝ ∖ {0}` the largest open set that does not meet `W` is empty, and `W` is not `ℝ`. -/
def punctured : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

theorem punctured_negation (V : Opens ℝ) : V ⊓ punctured = ⊥ ↔ V = ⊥ := by
  refine ⟨fun h => ?_, fun h => by rw [h, bot_inf_eq]⟩
  by_contra ne
  obtain ⟨x, hx⟩ : (V : Set ℝ).Nonempty := (Opens.ne_bot_iff_nonempty V).mp ne
  -- `V` lies in `{0}`, and `{0}` contains no open set but the empty one.
  have sub : (V : Set ℝ) ⊆ {0} := by
    intro y hy
    by_contra hy0
    have : y ∈ V ⊓ punctured := ⟨hy, hy0⟩
    rw [h] at this
    exact this
  have : (V : Set ℝ) = {0} := Set.Subset.antisymm sub (by
    rintro _ rfl
    exact (sub hx : x = 0) ▸ hx)
  exact not_isOpen_singleton (0 : ℝ) (this ▸ V.isOpen)

theorem punctured_ne : punctured ≠ ⊤ := by
  intro h
  have : (0 : ℝ) ∈ punctured := by rw [h]; trivial
  exact this rfl

/-- The subsheaves of the terminal sheaf on `ℝ` are not a Boolean algebra. -/
theorem not_boolean : ¬ ∃ (B : Type) (_ : BooleanAlgebra B) (e : SubobjectMeets.Sub (unit ℝ) ≃ B),
    ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b := by
  rintro ⟨B, _, e, he⟩
  obtain ⟨k, hk⟩ := subobjects ℝ
  let i : Opens ℝ ≃o B :=
    { toEquiv := k.symm.trans e
      map_rel_iff' := fun {U V} => by
        change e (k.symm U) ≤ e (k.symm V) ↔ _
        rw [← he, hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have zero : i.symm (i punctured)ᶜ = ⊥ := (punctured_negation _).mp (by
    apply i.injective
    rw [map_inf, OrderIso.apply_symm_apply, compl_inf_eq_bot, map_bot])
  have all : punctured ⊔ i.symm (i punctured)ᶜ = ⊤ := by
    apply i.injective
    rw [map_sup, OrderIso.apply_symm_apply, sup_compl_eq_top, map_top]
  rw [zero, sup_bot_eq] at all
  exact punctured_ne all

end Sheaves

/-- The subobjects of a set are its subsets. -/
theorem setSubobjects (X : Type u) : ∃ e : SubobjectMeets.Sub X ≃ Set X,
    ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b := by
  have order (a b : Monic X) : a.Le b ↔ Set.range a.arrow ≤ Set.range b.arrow := by
    constructor
    · rintro ⟨k, hk⟩ _ ⟨x, rfl⟩
      exact ⟨k x, types_congr_hom hk x⟩
    · intro h
      choose k hk using fun t => h ⟨t, rfl⟩
      exact ⟨↾k, ConcreteCategory.hom_ext _ _ hk⟩
  have onto : Function.Surjective fun m : Monic X => Set.range m.arrow := fun S =>
    ⟨⟨S, ↾Subtype.val, (Cancellation.monoSet _).mpr Subtype.val_injective⟩, Subtype.range_coe⟩
  obtain ⟨e, _, le⟩ := sub_order (B := Set X) _ order onto
  exact ⟨e, le⟩

/-- cat.topos.examples.proof. Parts (a) to (d), with the exponentials and classifiers that are named, and
the assertion on Boolean algebras. -/
theorem examples :
    -- (a)
    Topos MultigraphCategory.Graph.{v, v} ∧
    -- (b)
    (∀ (G : Type w) [Group G], Topos (GSet.{u} G) ∧
      (∀ Y Z : GSet.{u} G, IsExp GSets.choice (GSets.ev Y Z) ∧
        ∀ (g : G) (u : Y.carrier → Z.carrier) (y : Y.carrier),
          (g • (show (GSets.power Y Z).carrier from u) : (GSets.power Y Z).carrier) y = g • u (g⁻¹ • y)) ∧
      Classifier (GSets.yes.{u} (G := G)) ∧ (∀ (g : G) (a : (GSets.truth.{u} (G := G)).carrier), g • a = a)) ∧
    -- (c)
    (∀ (C : Type u) [SmallCategory C], Topos (Psh C) ∧ Classifier (Psh.yes (C := C)) ∧
      ∀ c, Psh.El (Psh.truth (C := C)) c = Sieve c) ∧
    -- (d)
    (∀ (X : Type u) [TopologicalSpace X], Topos (Sheaves.Shf X) ∧ Classifier (Sheaves.yes (X := X)) ∧
      ∀ {U V : TopologicalSpace.Opens X} (h : V ≤ U) (W : {W : TopologicalSpace.Opens X // W ≤ U}),
        Psh.res (Sheaves.truth X) (homOfLE h) W = (⟨W.1 ⊓ V, inf_le_right⟩ : {W // W ≤ V})) ∧
    -- Boolean algebras
    (∀ X : Type u, ∃ (B : Type u) (_ : BooleanAlgebra B) (e : SubobjectMeets.Sub X ≃ B),
      ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b) ∧
    (∀ (G : Type w) [Group G] (X : GSet.{u} G), ∃ (B : Type u) (_ : BooleanAlgebra B)
      (e : SubobjectMeets.Sub X ≃ B), ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b) ∧
    (∃ e : SubobjectMeets.Sub (Sheaves.unit ℝ) ≃ TopologicalSpace.Opens ℝ,
      ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b) ∧
    ((∀ V, V ⊓ Sheaves.punctured = ⊥ ↔ V = ⊥) ∧ Sheaves.punctured ⊔ ⊥ ≠ ⊤) ∧
    ¬ ∃ (B : Type) (_ : BooleanAlgebra B) (e : SubobjectMeets.Sub (Sheaves.unit ℝ) ≃ B),
      ∀ a b, SubobjectMeets.Sub.Le a b ↔ e a ≤ e b :=
  ⟨graphs, fun _ _ => ⟨GSets.topos, fun Y Z => ⟨GSets.power_exp Y Z, fun _ _ _ => rfl⟩, GSets.classifier,
      fun _ _ => rfl⟩,
    fun _ _ => ⟨Psh.topos, Psh.classifier, fun _ => rfl⟩,
    fun _ _ => ⟨Sheaves.topos, Sheaves.classifier, fun _ _ => rfl⟩,
    fun X => (setSubobjects X).elim fun e h => ⟨_, inferInstance, e, h⟩,
    fun _ _ X => (GSets.subobjects X).elim fun e h => ⟨_, inferInstance, e, h.2⟩,
    Sheaves.subobjects ℝ, ⟨Sheaves.punctured_negation, by rw [sup_bot_eq]; exact Sheaves.punctured_ne⟩,
    Sheaves.not_boolean⟩

end Arche.Lessons.Toposes.Examples
