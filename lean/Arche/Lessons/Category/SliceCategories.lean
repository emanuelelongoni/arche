import Arche.Lessons.Category.IsomorphismRules
import Arche.Lessons.Category.Thin
import Arche.Lessons.Category.Universal
import Mathlib.CategoryTheory.Opposites
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Category.TopCat.Basic

/-!
Slices, coslices and arrow categories (issue 485). In Lean, `f ≫ g` is the prose `g ∘ f`. The triangles
and squares are the structures below, and their laws are checked by hand. Mathlib's `Over`, `Under`,
`Comma` and `Arrow` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SliceCategories

open CategoryTheory Arche.Lessons.Category.Thin Arche.Lessons.Category.IsomorphismRules

universe v u w

variable {C : Type u} [Category.{v} C]

/-- cat.square.slice. An object of `C/X` is an arrow to `X`. -/
structure Sl (X : C) : Type (max u v) where
  dom : C
  arr : dom ⟶ X

/-- cat.square.slice. The triangles `(f, j, g)` over `X`. The indices record the sides `f` and `g`. -/
structure Tri {X : C} (f g : Sl X) : Type v where
  mid : f.dom ⟶ g.dom
  comm : mid ≫ g.arr = f.arr

/-- cat.square.coslice. An object of `X/C` is an arrow from `X`. -/
structure Cosl (X : C) : Type (max u v) where
  cod : C
  arr : X ⟶ cod

/-- cat.square.coslice. The triangles `(f, j, g)` under `X`. -/
structure CoTri {X : C} (f g : Cosl X) : Type v where
  mid : f.cod ⟶ g.cod
  comm : f.arr ≫ mid = g.arr

variable {X : C}

/-- cat.slices.slice-laws, shorthand. The sides and the connecting arrow determine the triangle. -/
theorem Tri.eq {f g : Sl X} {s t : Tri f g} (h : s.mid = t.mid) : s = t := by
  obtain ⟨s, _⟩ := s
  obtain ⟨t, _⟩ := t
  obtain rfl : s = t := h
  rfl

theorem CoTri.eq {f g : Cosl X} {s t : CoTri f g} (h : s.mid = t.mid) : s = t := by
  obtain ⟨s, _⟩ := s
  obtain ⟨t, _⟩ := t
  obtain rfl : s = t := h
  rfl

/-- cat.slices.slice-laws.proof step 1. The identity is a triangle over `X`. -/
def Tri.one (f : Sl X) : Tri f f := ⟨𝟙 f.dom, Category.id_comp f.arr⟩

/-- cat.slices.slice-laws.proof step 1. The common side `g` disappears from the composite. -/
def Tri.comp {f g h : Sl X} (s : Tri f g) (t : Tri g h) : Tri f h where
  mid := s.mid ≫ t.mid
  comm := by
    calc
      (s.mid ≫ t.mid) ≫ h.arr = s.mid ≫ t.mid ≫ h.arr := Category.assoc _ _ _
      _ = s.mid ≫ g.arr := by rw [t.comm]
      _ = f.arr := s.comm

/-- cat.slices.slice-laws.proof step 2. Each law holds for the connecting arrows. -/
def slice (X : C) : CatOn (fun f g : Sl X => Tri f g) where
  id := Tri.one
  comp := Tri.comp
  id_comp s := Tri.eq (Category.id_comp s.mid)
  comp_id s := Tri.eq (Category.comp_id s.mid)
  assoc s t r := Tri.eq (Category.assoc s.mid t.mid r.mid)

/-- cat.slices.slice-laws.proof step 3. The identity is a triangle under `X`. -/
def CoTri.one (f : Cosl X) : CoTri f f := ⟨𝟙 f.cod, Category.comp_id f.arr⟩

/-- cat.slices.slice-laws.proof step 3. Two triangles under `X` with a common side. -/
def CoTri.comp {f g h : Cosl X} (s : CoTri f g) (t : CoTri g h) : CoTri f h where
  mid := s.mid ≫ t.mid
  comm := by
    calc
      f.arr ≫ s.mid ≫ t.mid = (f.arr ≫ s.mid) ≫ t.mid := (Category.assoc _ _ _).symm
      _ = g.arr ≫ t.mid := by rw [s.comm]
      _ = h.arr := t.comm

/-- cat.slices.slice-laws.proof step 3. Step 2 again. -/
def coslice (X : C) : CatOn (fun f g : Cosl X => CoTri f g) where
  id := CoTri.one
  comp := CoTri.comp
  id_comp s := CoTri.eq (Category.id_comp s.mid)
  comp_id s := CoTri.eq (Category.comp_id s.mid)
  assoc s t r := CoTri.eq (Category.assoc s.mid t.mid r.mid)

instance : Category (Sl X) := (slice X).toCategory

instance : Category (Cosl X) := (coslice X).toCategory

section Dual

open Opposite

/-- cat.slices.slice-laws, part 3. The object `f` of `X/C` read as the object `f★` of `Cᵒᵖ/X`. -/
def star (f : Cosl X) : Sl (op X) := ⟨op f.cod, f.arr.op⟩

/-- cat.slices.slice-laws.proof step 4. The two triangle equations agree. -/
theorem star_comm (f g : Cosl X) (j : f.cod ⟶ g.cod) :
    j.op ≫ (star f).arr = (star g).arr ↔ f.arr ≫ j = g.arr := by
  have composite : j.op ≫ (star f).arr = (f.arr ≫ j).op := rfl
  rw [composite]
  exact ⟨fun h => Quiver.Hom.op_inj h, fun h => congrArg Quiver.Hom.op h⟩

/-- cat.slices.slice-laws.proof step 4. The triangle `(f, j, g)` goes to `(g★, j★, f★)`. -/
def starTri {f g : Cosl X} (t : CoTri f g) : Tri (star g) (star f) :=
  ⟨t.mid.op, (star_comm f g t.mid).mpr t.comm⟩

/-- cat.slices.slice-laws.proof step 4. Objects and triangles are matched one to one, identities go to
identities, and the order of composites is reversed. -/
theorem dual (X : C) :
    Function.Bijective (star : Cosl X → Sl (op X)) ∧
    (∀ f g : Cosl X, Function.Bijective (starTri : CoTri f g → Tri (star g) (star f))) ∧
    (∀ f : Cosl X, starTri (𝟙 f) = 𝟙 (star f)) ∧
    ∀ (f g h : Cosl X) (s : f ⟶ g) (t : g ⟶ h), starTri (s ≫ t) = Tri.comp (starTri t) (starTri s) := by
  refine ⟨Function.bijective_iff_has_inverse.mpr
      ⟨fun f => ⟨unop f.dom, f.arr.unop⟩, fun _ => rfl, fun _ => rfl⟩, fun f g => ?_,
    fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun t => ⟨t.mid.unop, (star_comm f g t.mid.unop).mp t.comm⟩, fun _ => rfl, fun _ => rfl⟩

end Dual

/-- cat.slices.slice-laws, smallest case. If `f` is the only arrow with target `X`, it is the identity,
and the slice has one object and one arrow. -/
theorem smallest {A : C} (f : A ⟶ X) (only : ∀ g : Sl X, g = ⟨A, f⟩) :
    (⟨A, f⟩ : Sl X) = ⟨X, 𝟙 X⟩ ∧ (∀ g h : Sl X, g = h) ∧ ∀ (g h : Sl X) (s t : Tri g h), s = t := by
  have all (g h : Sl X) : g = h := (only g).trans (only h).symm
  refine ⟨all _ _, all, fun g h s t => ?_⟩
  obtain rfl := all h ⟨X, 𝟙 X⟩
  have middle (r : Tri g ⟨X, 𝟙 X⟩) : r.mid = g.arr := (Category.comp_id r.mid).symm.trans r.comm
  exact Tri.eq ((middle s).trans (middle t).symm)

/-- cat.slices.slice-laws.proof steps 1–4, the shorthand and the smallest case. -/
theorem slice_laws {C : Type u} [Category.{v} C] (X : C) :
    (∃ K : CatOn (fun f g : Sl X => Tri f g), (∀ f, (K.id f).mid = 𝟙 f.dom) ∧
      ∀ (f g h : Sl X) (s : Tri f g) (t : Tri g h), (K.comp s t).mid = s.mid ≫ t.mid) ∧
    (∃ K : CatOn (fun f g : Cosl X => CoTri f g), (∀ f, (K.id f).mid = 𝟙 f.cod) ∧
      ∀ (f g h : Cosl X) (s : CoTri f g) (t : CoTri g h), (K.comp s t).mid = s.mid ≫ t.mid) ∧
    ((∀ (f g : Cosl X) (j : f.cod ⟶ g.cod),
        f.arr ≫ j = g.arr ↔ j.op ≫ (star f).arr = (star g).arr) ∧
      Function.Bijective (star : Cosl X → Sl (Opposite.op X)) ∧
      (∀ f g : Cosl X, Function.Bijective (starTri : CoTri f g → Tri (star g) (star f))) ∧
      (∀ f : Cosl X, starTri (𝟙 f) = 𝟙 (star f)) ∧
      ∀ (f g h : Cosl X) (s : f ⟶ g) (t : g ⟶ h),
        starTri (s ≫ t) = Tri.comp (starTri t) (starTri s)) ∧
    ((∀ (f g : Sl X) (s t : Tri f g), s.mid = t.mid → s = t) ∧
      ∀ (f g : Cosl X) (s t : CoTri f g), s.mid = t.mid → s = t) ∧
    ∀ (A : C) (f : A ⟶ X), (∀ g : Sl X, g = ⟨A, f⟩) →
      (⟨A, f⟩ : Sl X) = ⟨X, 𝟙 X⟩ ∧ (∀ g h : Sl X, g = h) ∧ ∀ (g h : Sl X) (s t : Tri g h), s = t :=
  ⟨⟨slice X, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, ⟨coslice X, fun _ => rfl, fun _ _ _ _ _ => rfl⟩,
    ⟨fun f g j => (star_comm f g j).symm, dual X⟩,
    ⟨fun _ _ _ _ => Tri.eq, fun _ _ _ _ => CoTri.eq⟩, fun _ => smallest⟩

section Bare

/-- cat.slices.bare-triangles. Forget the sides of a triangle. The arrow of `C` keeps its own ends. -/
def bare {f g : Sl X} (t : Tri f g) : Arr C := ⟨f.dom, g.dom, t.mid⟩

/-- cat.slices.bare-triangles.witness steps 1–3, in any category with two different arrows `A ⟶ X`.
No choice of one source and one target for each bare arrow fits the proposed data. -/
theorem bare_conflict {A : C} (f f' : A ⟶ X) (different : f ≠ f') :
    (⟨A, f⟩ : Sl X) ≠ ⟨A, f'⟩ ∧
    (bare (Tri.one (⟨A, f⟩ : Sl X)) = Arr.one A ∧ bare (Tri.one (⟨A, f'⟩ : Sl X)) = Arr.one A) ∧
    ¬ ∃ source target : Arr C → Sl X, ∀ (g h : Sl X) (t : Tri g h),
      source (bare t) = g ∧ target (bare t) = h := by
  -- Step 1. Two objects.
  have objects : (⟨A, f⟩ : Sl X) ≠ ⟨A, f'⟩ := by
    intro h
    cases h
    exact different rfl
  -- Step 2. One identity.
  have one : bare (Tri.one (⟨A, f⟩ : Sl X)) = Arr.one A ∧
      bare (Tri.one (⟨A, f'⟩ : Sl X)) = Arr.one A := ⟨rfl, rfl⟩
  refine ⟨objects, one, ?_⟩
  -- Step 3. It would have two sources.
  rintro ⟨source, _, ends⟩
  have first : source (Arr.one A) = ⟨A, f⟩ := (ends _ _ (Tri.one ⟨A, f⟩)).1
  have second : source (Arr.one A) = ⟨A, f'⟩ := (ends _ _ (Tri.one ⟨A, f'⟩)).1
  exact objects (first.symm.trans second)

/-- cat.slices.bare-triangles.witness, "with triangles". The whole identity triangles differ. -/
theorem whole_identities {A : C} (f f' : A ⟶ X) (different : f ≠ f') :
    (⟨⟨A, f⟩, ⟨A, f⟩, Tri.one ⟨A, f⟩⟩ : Σ g h : Sl X, Tri g h) ≠
      ⟨⟨A, f'⟩, ⟨A, f'⟩, Tri.one ⟨A, f'⟩⟩ :=
  fun h => (bare_conflict f f' different).1 (congrArg Sigma.fst h)

/-- cat.slices.bare-triangles.witness, "how general this is". With at most one arrow from each object to
`X`, a bare arrow determines both sides. A terminal object is an example. -/
theorem bare_harmless (X : C) :
    ((∀ (A : C) (f g : A ⟶ X), f = g) → ∀ (f g f' g' : Sl X) (s : Tri f g) (t : Tri f' g'),
      bare s = bare t → f = f' ∧ g = g') ∧
    (Universal.Terminal X → ∀ (A : C) (f g : A ⟶ X), f = g) := by
  refine ⟨?_, fun h A f g => ?_⟩
  · rintro one ⟨A, f⟩ ⟨B, g⟩ ⟨A', f'⟩ ⟨B', g'⟩ s t h
    obtain rfl : A = A' := congrArg Arr.src h
    obtain rfl : B = B' := congrArg Arr.tar h
    exact ⟨by rw [one A f f'], by rw [one B g g']⟩
  · obtain ⟨t, only⟩ := h A
    exact (only f).trans (only g).symm

/-- cat.slices.bare-triangles, "what is missing". The arrow `j` goes from `g ∘ j` to `g` for every `g`,
and the target `g` fixes the source. -/
theorem bare_targets {A B : C} (j : A ⟶ B) (g : B ⟶ X) :
    (∃ t : Tri (⟨A, j ≫ g⟩ : Sl X) ⟨B, g⟩, t.mid = j) ∧
    ∀ (f : A ⟶ X) (t : Tri (⟨A, f⟩ : Sl X) ⟨B, g⟩), t.mid = j → f = j ≫ g :=
  ⟨⟨⟨j, rfl⟩, rfl⟩, fun _ t h => by rw [← h]; exact t.comm.symm⟩

/-- cat.slices.bare-triangles.witness steps 1–3. The colours are the two Boolean values, and `A` has one
element. So the claim fails for the category of sets. -/
theorem bare_triangles :
    (∃ f f' : PUnit.{u + 1} ⟶ ULift.{u} Bool, f ≠ f' ∧ (⟨_, f⟩ : Sl (ULift.{u} Bool)) ≠ ⟨_, f'⟩ ∧
      bare (Tri.one (⟨_, f⟩ : Sl (ULift.{u} Bool))) = bare (Tri.one (⟨_, f'⟩ : Sl (ULift.{u} Bool)))) ∧
    ¬ ∀ (C : Type (u + 1)) [Category.{u} C] (X : C), ∃ source target : Arr C → Sl X,
      ∀ (g h : Sl X) (t : Tri g h), source (bare t) = g ∧ target (bare t) = h := by
  let red : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ => ⟨true⟩
  let blue : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ => ⟨false⟩
  have different : red ≠ blue := by
    intro h
    have value : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := types_congr_hom h PUnit.unit
    exact Bool.noConfusion (congrArg ULift.down value)
  obtain ⟨objects, one, conflict⟩ := bare_conflict red blue different
  exact ⟨⟨red, blue, different, objects, one.1.trans one.2.symm⟩,
    fun claim => conflict (claim (Type u) (ULift.{u} Bool))⟩

end Bare

section Coloured

/-- cat.slices.coloured. A triangle over the set of colours is a colour-preserving function. -/
theorem coloured_arrow {K S T : Type u} (c : S ⟶ K) (d : T ⟶ K) (j : S ⟶ T) :
    j ≫ d = c ↔ ∀ s : S, d (j s) = c s :=
  ⟨fun h s => types_congr_hom h s, fun h => ConcreteCategory.hom_ext _ _ h⟩

/-- cat.slices.coloured, the small case. `0` is red and `1` is blue. -/
def colourS : Fin 3 → Fin 2 := ![0, 0, 1]

def colourT : Fin 4 → Fin 2 := ![0, 1, 1, 1]

/-- cat.slices.coloured. The description of the arrows, the numbers 3, 64 and 2, the two colourings of
one set, and the case of no colours. -/
theorem coloured :
    (∀ (K S T : Type u) (c : S ⟶ K) (d : T ⟶ K) (j : S ⟶ T), j ≫ d = c ↔ ∀ s : S, d (j s) = c s) ∧
    Fintype.card {j : Fin 3 → Fin 4 // ∀ s, colourT (j s) = colourS s} = 3 ∧
    Fintype.card (Fin 3 → Fin 4) = 64 ∧
    Fintype.card {j : Fin 4 → Fin 3 // ∀ t, colourS (j t) = colourT t} = 2 ∧
    (∀ (K S : Type u) (c c' : S ⟶ K), c ≠ c' → (⟨S, c⟩ : Sl K) ≠ ⟨S, c'⟩ ∧
      (⟨⟨S, c⟩, ⟨S, c⟩, Tri.one ⟨S, c⟩⟩ : Σ g h : Sl K, Tri g h) ≠ ⟨⟨S, c'⟩, ⟨S, c'⟩, Tri.one ⟨S, c'⟩⟩) ∧
    (∀ (K S : Type u), IsEmpty K → Nonempty (S ⟶ K) → IsEmpty S) := by
  refine ⟨fun _ _ _ => coloured_arrow, by decide, by simp, by decide, ?_, ?_⟩
  · exact fun K S c c' h => ⟨(bare_conflict c c' h).1, whole_identities c c' h⟩
  · rintro K S none ⟨c⟩
    exact ⟨fun s => none.false (c s)⟩

end Coloured

section Pointed

variable {U : C ⥤ Type w}

/-- cat.slices.pointed. An object of `C` with a chosen element of its underlying set. For `C = Set` this
is a pointed set, and for `C = Top` a pointed space. -/
structure Pt (U : C ⥤ Type w) : Type (max u w) where
  space : C
  point : U.obj space

/-- cat.slices.pointed. The arrows that keep the chosen element. -/
structure PtMap (A B : Pt U) : Type v where
  map : A.space ⟶ B.space
  keeps : U.map map A.point = B.point

theorem PtMap.eq {A B : Pt U} {f g : PtMap A B} (h : f.map = g.map) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := h
  rfl

/-- cat.examples.pointed-sets, with the arrows of `C` for functions. -/
def pointed (U : C ⥤ Type w) : CatOn (fun A B : Pt U => PtMap A B) where
  id A := ⟨𝟙 A.space, by rw [U.map_id]; rfl⟩
  comp {A B D} f g := ⟨f.map ≫ g.map, by
    rw [U.map_comp]
    change U.map g.map (U.map f.map A.point) = D.point
    rw [f.keeps, g.keeps]⟩
  id_comp f := PtMap.eq (Category.id_comp f.map)
  comp_id f := PtMap.eq (Category.comp_id f.map)
  assoc f g h := PtMap.eq (Category.assoc f.map g.map h.map)

instance : Category (Pt U) := (pointed U).toCategory

/-- cat.slices.pointed.proof step 1. `pt` is the only element of the object `One`, and `choose a` is the
arrow from `One` with value `a`. -/
structure HasPoints (U : C ⥤ Type w) (One : C) where
  pt : U.obj One
  only : ∀ x : U.obj One, x = pt
  choose : ∀ {S : C}, U.obj S → (One ⟶ S)
  value : ∀ {S : C} (a : U.obj S), U.map (choose a) pt = a

variable {One : C} (H : HasPoints U One)

include H in
/-- Arrows from `One` with the same value are equal, since `pt` is the only element. -/
theorem HasPoints.same [U.Faithful] {S : C} {e d : One ⟶ S} (h : U.map e H.pt = U.map d H.pt) :
    e = d := by
  apply U.map_injective
  apply ConcreteCategory.hom_ext
  intro x
  rw [H.only x]
  exact h

include H in
/-- cat.slices.pointed.proof step 2. The triangle equation is an equation between two values. -/
theorem HasPoints.arrow_iff [U.Faithful] {S T : C} (e : One ⟶ S) (d : One ⟶ T) (j : S ⟶ T) :
    e ≫ j = d ↔ U.map j (U.map e H.pt) = U.map d H.pt := by
  have composite : U.map (e ≫ j) H.pt = U.map j (U.map e H.pt) := by rw [U.map_comp]; rfl
  rw [← composite]
  exact ⟨fun h => by rw [h], H.same⟩

/-- cat.slices.pointed.proof step 3. Take the value. -/
def toPointed [U.Faithful] : Cosl One ⥤ Pt U where
  obj e := ⟨e.cod, U.map e.arr H.pt⟩
  map {e d} t := ⟨t.mid, (H.arrow_iff e.arr d.arr t.mid).mp t.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- cat.slices.pointed.proof step 3. Take the function with the given value. -/
def ofPointed [U.Faithful] : Pt U ⥤ Cosl One where
  obj A := ⟨A.space, H.choose A.point⟩
  map {A B} f := ⟨f.map, (H.arrow_iff _ _ f.map).mpr (by rw [H.value, H.value]; exact f.keeps)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem tri_heq {S T : C} {e e' : One ⟶ S} {d d' : One ⟶ T} (he : e = e') (hd : d = d')
    (s : CoTri (⟨S, e⟩ : Cosl One) ⟨T, d⟩) (t : CoTri (⟨S, e'⟩ : Cosl One) ⟨T, d'⟩)
    (h : s.mid = t.mid) : HEq s t := by
  subst he hd
  exact heq_of_eq (CoTri.eq h)

theorem map_heq {S T : C} {a a' : U.obj S} {b b' : U.obj T} (ha : a = a') (hb : b = b')
    (s : PtMap (⟨S, a⟩ : Pt U) ⟨T, b⟩) (t : PtMap (⟨S, a'⟩ : Pt U) ⟨T, b'⟩)
    (h : s.map = t.map) : HEq s t := by
  subst ha hb
  exact heq_of_eq (PtMap.eq h)

/-- cat.slices.pointed.proof step 3. The two functors undo each other. -/
theorem undo [U.Faithful] : toPointed H ⋙ ofPointed H = 𝟭 _ ∧ ofPointed H ⋙ toPointed H = 𝟭 _ := by
  have back {S : C} (e : One ⟶ S) : H.choose (U.map e H.pt) = e := H.same (H.value _)
  constructor
  · refine Functor.hext (fun e => ?_) fun e d t => ?_
    · exact congrArg (Cosl.mk e.cod) (back e.arr)
    · exact tri_heq (back e.arr) (back d.arr) _ _ rfl
  · refine Functor.hext (fun A => ?_) fun A B f => ?_
    · exact congrArg (Pt.mk A.space) (H.value A.point)
    · exact map_heq (H.value A.point) (H.value B.point) _ _ rfl

/-- cat.slices.pointed.proof step 1. Functions from a one-element set. -/
def setPoints : HasPoints (𝟭 (Type u)) PUnit.{u + 1} where
  pt := PUnit.unit
  only _ := rfl
  choose a := ↾fun _ => a
  value _ := rfl

/-- cat.slices.pointed.proof step 4. A preimage in the one-point space is empty or everything. -/
theorem from_point {S : Type u} [TopologicalSpace S] (e : PUnit.{u + 1} → S) : Continuous e := by
  refine ⟨fun V _ => ?_⟩
  by_cases h : e PUnit.unit ∈ V
  · have all : e ⁻¹' V = Set.univ := Set.eq_univ_of_forall fun _ => h
    rw [all]
    exact isOpen_univ
  · have none : e ⁻¹' V = ∅ := Set.eq_empty_of_forall_notMem fun _ => h
    rw [none]
    exact isOpen_empty

/-- cat.slices.pointed.proof step 4. The same functions, now continuous. -/
def topPoints : HasPoints (forget TopCat.{u}) (TopCat.of PUnit.{u + 1}) where
  pt := PUnit.unit
  only _ := rfl
  choose a := TopCat.ofHom ⟨fun _ => a, from_point _⟩
  value _ := rfl

/-- cat.slices.pointed.proof steps 1–4. Parts 1 and 2 for sets, and then for spaces. -/
theorem pointed_coslice :
    (∃ (F : Cosl (PUnit.{u + 1} : Type u) ⥤ Pt (𝟭 (Type u))) (G : Pt (𝟭 (Type u)) ⥤ Cosl PUnit.{u + 1}),
      (∀ (S : Type u) (e : PUnit.{u + 1} ⟶ S), F.obj ⟨S, e⟩ = ⟨S, e PUnit.unit⟩) ∧
      (∀ (e d : Cosl (PUnit.{u + 1} : Type u)) (t : e ⟶ d), HEq (F.map t).map t.mid) ∧
      (∀ A, G.obj A = ⟨A.space, ↾fun _ => A.point⟩) ∧
      (∀ (A B : Pt (𝟭 (Type u))) (f : A ⟶ B), HEq (G.map f).mid f.map) ∧
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
    ∃ (F : Cosl (TopCat.of PUnit.{u + 1}) ⥤ Pt (forget TopCat.{u}))
      (G : Pt (forget TopCat.{u}) ⥤ Cosl (TopCat.of PUnit.{u + 1})),
      (∀ (S : TopCat.{u}) (e : TopCat.of PUnit.{u + 1} ⟶ S), F.obj ⟨S, e⟩ = ⟨S, e PUnit.unit⟩) ∧
      (∀ (e d : Cosl (TopCat.of PUnit.{u + 1})) (t : e ⟶ d), HEq (F.map t).map t.mid) ∧
      (∀ A, (G.obj A).cod = A.space ∧ ∀ x, (forget TopCat).map (G.obj A).arr x ≍ A.point) ∧
      (∀ (A B : Pt (forget TopCat.{u})) (f : A ⟶ B), HEq (G.map f).mid f.map) ∧
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ :=
  ⟨⟨toPointed setPoints, ofPointed setPoints, fun _ _ => rfl, fun _ _ _ => HEq.rfl, fun _ => rfl,
      fun _ _ _ => HEq.rfl, undo setPoints⟩,
    ⟨toPointed topPoints, ofPointed topPoints, fun _ _ => rfl, fun _ _ _ => HEq.rfl,
      fun _ => ⟨rfl, fun _ => HEq.rfl⟩, fun _ _ _ => HEq.rfl, undo topPoints⟩⟩

end Pointed

section Squares

/-- cat.slices.arrow-category. An object of the arrow category is an arrow of `C`. -/
structure Ar (C : Type u) [Category.{v} C] : Type (max u v) where
  src : C
  tar : C
  arr : src ⟶ tar

/-- cat.slices.arrow-category. The commuting squares `(f, j, k, g)`. The indices record `f` and `g`. -/
structure Sq (f g : Ar C) : Type v where
  j : f.src ⟶ g.src
  k : f.tar ⟶ g.tar
  comm : f.arr ≫ k = j ≫ g.arr

theorem Sq.eq {f g : Ar C} {s t : Sq f g} (hj : s.j = t.j) (hk : s.k = t.k) : s = t := by
  obtain ⟨j, k, _⟩ := s
  obtain ⟨j', k', _⟩ := t
  obtain rfl : j = j' := hj
  obtain rfl : k = k' := hk
  rfl

/-- cat.slices.arrow-laws.proof step 1. -/
def Sq.one (f : Ar C) : Sq f f :=
  ⟨𝟙 f.src, 𝟙 f.tar, (Category.comp_id f.arr).trans (Category.id_comp f.arr).symm⟩

/-- cat.slices.arrow-laws.proof step 2. Paste two squares along `g`. -/
theorem paste {X Y W Z V T : C} {f : X ⟶ Y} {g : W ⟶ Z} {h : V ⟶ T} {j : X ⟶ W} {k : Y ⟶ Z}
    {j' : W ⟶ V} {k' : Z ⟶ T} (first : f ≫ k = j ≫ g) (second : g ≫ k' = j' ≫ h) :
    f ≫ k ≫ k' = (j ≫ j') ≫ h := by
  calc
    f ≫ k ≫ k' = (f ≫ k) ≫ k' := (Category.assoc _ _ _).symm
    _ = (j ≫ g) ≫ k' := by rw [first]
    _ = j ≫ g ≫ k' := Category.assoc _ _ _
    _ = j ≫ j' ≫ h := by rw [second]
    _ = (j ≫ j') ≫ h := (Category.assoc _ _ _).symm

/-- cat.slices.arrow-laws.proof step 2. -/
def Sq.comp {f g h : Ar C} (s : Sq f g) (t : Sq g h) : Sq f h :=
  ⟨s.j ≫ t.j, s.k ≫ t.k, paste s.comm t.comm⟩

/-- cat.slices.arrow-laws.proof step 3. Each law is the same law of `C`, used twice. -/
def arrows (C : Type u) [Category.{v} C] : CatOn (fun f g : Ar C => Sq f g) where
  id := Sq.one
  comp := Sq.comp
  id_comp s := Sq.eq (Category.id_comp s.j) (Category.id_comp s.k)
  comp_id s := Sq.eq (Category.comp_id s.j) (Category.comp_id s.k)
  assoc s t r := Sq.eq (Category.assoc s.j t.j r.j) (Category.assoc s.k t.k r.k)

/-- cat.slices.arrow-laws.proof steps 1–3. -/
theorem arrow_laws (C : Type u) [Category.{v} C] :
    (∀ (X Y : C) (f : X ⟶ Y), f ≫ 𝟙 Y = 𝟙 X ≫ f) ∧
    (∀ (X Y W Z V T : C) (f : X ⟶ Y) (g : W ⟶ Z) (h : V ⟶ T) (j : X ⟶ W) (k : Y ⟶ Z) (j' : W ⟶ V)
      (k' : Z ⟶ T), f ≫ k = j ≫ g → g ≫ k' = j' ≫ h → f ≫ k ≫ k' = (j ≫ j') ≫ h) ∧
    ∃ K : CatOn (fun f g : Ar C => Sq f g),
      (∀ f, (K.id f).j = 𝟙 f.src ∧ (K.id f).k = 𝟙 f.tar) ∧
      ∀ (f g h : Ar C) (s : Sq f g) (t : Sq g h),
        (K.comp s t).j = s.j ≫ t.j ∧ (K.comp s t).k = s.k ≫ t.k :=
  ⟨fun X Y f => (Sq.one ⟨X, Y, f⟩).comm, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => paste,
    ⟨arrows C, fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩

/-- x.cat.slices.composites.solution, parts (a), (b) and (c). -/
theorem composites (C : Type u) [Category.{v} C] (X : C) :
    (∃ K : CatOn (fun f g : Sl X => Tri f g), (∀ f, (K.id f).mid = 𝟙 f.dom) ∧
      ∀ (f g h : Sl X) (s : Tri f g) (t : Tri g h), (K.comp s t).mid = s.mid ≫ t.mid) ∧
    (∃ K : CatOn (fun f g : Cosl X => CoTri f g), (∀ f, (K.id f).mid = 𝟙 f.cod) ∧
      ∀ (f g h : Cosl X) (s : CoTri f g) (t : CoTri g h), (K.comp s t).mid = s.mid ≫ t.mid) ∧
    ∃ K : CatOn (fun f g : Ar C => Sq f g),
      (∀ f, (K.id f).j = 𝟙 f.src ∧ (K.id f).k = 𝟙 f.tar) ∧
      ∀ (f g h : Ar C) (s : Sq f g) (t : Sq g h),
        (K.comp s t).j = s.j ≫ t.j ∧ (K.comp s t).k = s.k ≫ t.k :=
  ⟨(slice_laws X).1, (slice_laws X).2.1, (arrow_laws C).2.2⟩

/-- cat.slices.two-stages, the small case. `a, b` are `0, 1`, and `p, q` are `0, 1`. -/
def merge : Fin 2 → Fin 2 := fun _ => 0

/-- cat.slices.two-stages, the small case. `c` is `0`, and `r, s` are `0, 1`. -/
def start : Fin 1 → Fin 2 := fun _ => 0

/-- cat.slices.two-stages. The equation read at each element, what the function `u` can do to the
elements, the numbers 2 and 4, and the two special kinds. -/
theorem two_stages :
    (∀ (X₀ X₁ Y₀ Y₁ : Type u) (x : X₀ ⟶ X₁) (y : Y₀ ⟶ Y₁) (j : X₀ ⟶ Y₀) (k : X₁ ⟶ Y₁),
      x ≫ k = j ≫ y ↔ ∀ a : X₀, k (x a) = y (j a)) ∧
    (∀ (X₀ X₁ : Type u) (x : X₀ → X₁),
      (¬ Function.Injective x ↔ ∃ a b, x a = x b ∧ a ≠ b) ∧
      (¬ Function.Surjective x ↔ ∃ b, ∀ a, x a ≠ b)) ∧
    Fintype.card {m : (Fin 2 → Fin 1) × (Fin 2 → Fin 2) // ∀ a, m.2 (merge a) = start (m.1 a)} = 2 ∧
    Fintype.card {m : (Fin 1 → Fin 2) × (Fin 2 → Fin 2) // ∀ a, m.2 (start a) = merge (m.1 a)} = 4 ∧
    ∀ (X₀ X₁ Y₀ Y₁ : Type u) (x : X₀ ⟶ X₁) (y : Y₀ ⟶ Y₁) (j : X₀ ⟶ Y₀) (k : X₁ ⟶ Y₁),
      IsEmpty X₀ → x ≫ k = j ≫ y := by
  have read (X₀ X₁ Y₀ Y₁ : Type u) (x : X₀ ⟶ X₁) (y : Y₀ ⟶ Y₁) (j : X₀ ⟶ Y₀) (k : X₁ ⟶ Y₁) :
      x ≫ k = j ≫ y ↔ ∀ a : X₀, k (x a) = y (j a) :=
    ⟨fun h a => types_congr_hom h a, fun h => ConcreteCategory.hom_ext _ _ h⟩
  refine ⟨read, fun _ _ x => ⟨?_, ?_⟩, by decide, by decide,
    fun _ _ _ _ _ _ _ _ h => (read _ _ _ _ _ _ _ _).mpr fun a => h.elim a⟩
  · unfold Function.Injective
    push Not
    rfl
  · unfold Function.Surjective
    push Not
    rfl

end Squares

end Arche.Lessons.Category.SliceCategories
