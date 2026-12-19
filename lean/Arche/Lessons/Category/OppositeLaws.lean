import Arche.Lessons.Category.Thin

/-!
Opposites with exchanged ends or marked arrows. Composition is in diagram order.
`K.comp f g` is the prose g ∘ f.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.OppositeLaws

open Arche.Lessons.Category.Thin

universe u w v e

variable {P : Type u} {Hom : P → P → Type w}

/-- cat.square.opposite-laws.proof step 1. Identity at the same ends. -/
def oppId (K : CatOn Hom) (X : P) : Hom X X := K.id X

/-- cat.square.opposite-laws.proof step 1. Compose in reverse order. -/
def oppComp (K : CatOn Hom) {X Y Z : P} (u : Hom Y X) (v : Hom Z Y) : Hom Z X :=
  K.comp v u

/-- cat.square.opposite-laws.proof step 2. The unit laws exchange places. -/
theorem oppIdentities (K : CatOn Hom) {X Y : P} (u : Hom Y X) :
    oppComp K (oppId K X) u = u ∧ oppComp K u (oppId K Y) = u :=
  ⟨K.comp_id u, K.id_comp u⟩

/-- cat.square.opposite-laws.proof step 3. Read associativity backwards. -/
theorem oppAssoc (K : CatOn Hom) {X Y Z W : P} (u : Hom Y X) (v : Hom Z Y) (w : Hom W Z) :
    oppComp K (oppComp K u v) w = oppComp K u (oppComp K v w) :=
  (K.assoc w v u).symm

/-- cat.square.opposite-laws.proof steps 1–3. Exchange ends. -/
def opp (K : CatOn Hom) : CatOn (fun a b => Hom b a) where
  id := oppId K
  comp := oppComp K
  id_comp f := (oppIdentities K f).1
  comp_id f := (oppIdentities K f).2
  assoc := oppAssoc K

/-- cat.square.opposite-laws.proof step 1. A copy records its original. -/
structure Marked (α : Type w) : Type w where
  mark ::
  val : α

/-- cat.square.opposite-laws.proof steps 1–3. Carry the equations under a mark. -/
def markedOpp (K : CatOn Hom) : CatOn (fun a b => Marked (Hom b a)) where
  id a := ⟨K.id a⟩
  comp u v := ⟨K.comp v.val u.val⟩
  id_comp u := congrArg Marked.mark (oppIdentities K u.val).1
  comp_id u := congrArg Marked.mark (oppIdentities K u.val).2
  assoc u v w := congrArg Marked.mark (oppAssoc K u.val v.val w.val)

/-- cat.square.opposite-laws.proof steps 1–3. Both readings of the star. -/
theorem oppositeLaws (K : CatOn Hom) :
    (∃ L : CatOn (fun a b => Hom b a),
      (∀ A, L.id A = K.id A) ∧
      (∀ A B D (f : Hom A B) (g : Hom B D), L.comp g f = K.comp f g) ∧
      (∀ X Y (u : Hom Y X), L.comp (L.id X) u = u ∧ L.comp u (L.id Y) = u) ∧
      (∀ X Y Z W (u : Hom Y X) (v : Hom Z Y) (w : Hom W Z),
        L.comp (L.comp u v) w = L.comp u (L.comp v w))) ∧
    (∃ L : CatOn (fun a b => Marked (Hom b a)),
      (∀ A, L.id A = ⟨K.id A⟩) ∧
      (∀ A B D (f : Hom A B) (g : Hom B D), L.comp ⟨g⟩ ⟨f⟩ = ⟨K.comp f g⟩) ∧
      (∀ X Y (u : Marked (Hom Y X)), L.comp (L.id X) u = u ∧ L.comp u (L.id Y) = u) ∧
      (∀ X Y Z W (u : Marked (Hom Y X)) (v : Marked (Hom Z Y)) (w : Marked (Hom W Z)),
        L.comp (L.comp u v) w = L.comp u (L.comp v w))) :=
  ⟨⟨opp K, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => oppIdentities K,
      fun _ _ _ _ => oppAssoc K⟩,
   ⟨markedOpp K, fun _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ u => ⟨(markedOpp K).id_comp u, (markedOpp K).comp_id u⟩,
      fun _ _ _ _ => (markedOpp K).assoc⟩⟩

/-- cat.square.twice.proof step 1. Bundle the data for equality. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type w
  cat : CatOn Hom

/-- cat.square.twice.proof step 1. Reverse the ends without copying. -/
def Cat.op (C : Cat) : Cat := ⟨C.Obj, fun a b => C.Hom b a, opp C.cat⟩

/-- cat.square.twice.proof step 1. Recover objects, arrows and identities. -/
theorem dataReturns (C : Cat) :
    C.op.op.Obj = C.Obj ∧ (∀ A B : C.Obj, C.op.op.Hom A B = C.Hom A B) ∧
    (∀ A : C.Obj, C.op.op.cat.id A = C.cat.id A) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- cat.square.twice.proof step 2. Each reversal swaps the factors. -/
theorem compositesReturn (C : Cat) {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) :
    C.op.op.cat.comp f g = C.op.cat.comp g f ∧ C.op.cat.comp g f = C.cat.comp f g :=
  ⟨rfl, rfl⟩

/-- cat.square.twice.proof step 2. The laws add no data. -/
theorem catOnExt (K L : CatOn Hom) (hi : ∀ a, K.id a = L.id a)
    (hc : ∀ a b c (f : Hom a b) (g : Hom b c), K.comp f g = L.comp f g) : K = L := by
  have h₁ := funext hi
  have h₂ : @K.comp = @L.comp := by funext a b c f g; exact hc a b c f g
  cases K
  cases L
  cases h₁
  cases h₂
  rfl

/-- cat.square.twice.proof step 2. The object and arrow types already coincide. -/
theorem twice_eq (C : Cat) : C.op.op = C := by
  apply congrArg (Cat.mk C.Obj C.Hom)
  exact catOnExt C.op.op.cat C.cat (dataReturns C).2.2 fun _ _ _ f g =>
    (compositesReturn C f g).1.trans (compositesReturn C f g).2

/-- cat.square.twice.proof step 3. Apply reversal to each equality. -/
theorem op_eq_iff (C D : Cat) : D.op = C ↔ D = C.op :=
  ⟨fun h => (twice_eq D).symm.trans (congrArg Cat.op h),
   fun h => (congrArg Cat.op h).trans (twice_eq C)⟩

/-- cat.square.twice.proof step 3. On singleton homs the operations are forced. -/
private theorem forced (H : P → P → Type w) (K : CatOn H) (L : CatOn Hom)
    (h : H = Hom) (unique : ∀ a b (f g : Hom a b), f = g) :
    Cat.mk P H K = Cat.mk P Hom L := by
  subst H
  exact congrArg (Cat.mk P Hom) (catOnExt K L (fun _ => unique _ _ _ _)
    (fun _ _ _ _ _ => unique _ _ _ _))

/-- cat.square.twice.proof step 3. The only ends and composite are unchanged. -/
theorem oneArrow (C : Cat) (o : C.Obj) (ho : ∀ a, a = o)
    (hf : ∀ f : C.Hom o o, f = C.cat.id o) : C.op = C := by
  apply forced _ C.op.cat C.cat
  · funext a b
    change C.Hom b a = C.Hom a b
    rw [ho a, ho b]
  · intro a b
    rw [ho a, ho b]
    exact fun f g => (hf f).trans (hf g).symm

/-- cat.square.twice.proof step 4. Label vertices and directed edges. -/
structure Diagram (C : Cat) (V : Type v) (G : V → V → Type e) where
  obj : V → C.Obj
  arr : ∀ {i j}, G i j → C.Hom (obj i) (obj j)

variable {C : Cat.{u,w}} {V : Type v} {G : V → V → Type e} {i j : V}

/-- cat.square.twice.proof step 4. Reverse edges and retain labels. -/
def Diagram.rev (D : Diagram C V G) : Diagram C.op V (fun i j => G j i) where
  obj := D.obj
  arr e := D.arr e

/-- cat.square.twice.proof step 4. Extend a path by its last edge. -/
inductive Path (G : V → V → Type e) : V → V → Type (max v e) where
  | nil (i : V) : Path G i i
  | cons {i j k : V} : Path G i j → G j k → Path G i k

/-- cat.square.twice.proof step 4. Start with the identity. -/
def Diagram.along (D : Diagram C V G) : {i j : V} → Path G i j → C.Hom (D.obj i) (D.obj j)
  | _, _, .nil i => C.cat.id (D.obj i)
  | _, _, .cons p e => C.cat.comp (D.along p) (D.arr e)

/-- cat.square.twice.proof step 4. Recover the diagram and all path composites. -/
theorem diagramReturns (D : Diagram C V G) :
    (∀ i, D.rev.rev.obj i = D.obj i) ∧
    (∀ i j (e : G i j), D.rev.rev.arr e = D.arr e) ∧ D.rev.rev = D ∧
    (∀ i j (p : Path G i j), D.rev.rev.along p = D.along p) := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, rfl, ?_⟩
  intro i j p
  induction p with
  | nil => rw [Diagram.along, Diagram.along]; exact (dataReturns C).2.2 (D.obj i)
  | cons p e ih =>
    rw [Diagram.along, Diagram.along]
    have h := compositesReturn C (D.along p) (D.arr e)
    exact (congrArg (fun f => C.op.op.cat.comp f (D.arr e)) ih).trans (h.1.trans h.2)

/-- cat.square.twice.proof step 5. Reverse with copies. -/
def Cat.markedOp (C : Cat) : Cat := ⟨C.Obj, fun a b => Marked (C.Hom b a), markedOpp C.cat⟩

/-- cat.square.twice.proof step 5. Object and arrow maps preserving both operations. -/
structure Functor (C D : Cat.{u,w}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.cat.id a) = D.cat.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.cat.comp f g) = D.cat.comp (map f) (map g)

/-- cat.square.twice.proof step 5. Leave every label alone. -/
def idFunctor (C : Cat) : Functor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- cat.square.twice.proof step 5. Apply F first, then H. -/
def comp {A B D : Cat.{u,w}} (F : Functor A B) (H : Functor B D) : Functor A D where
  obj a := H.obj (F.obj a)
  map f := H.map (F.map f)
  map_id a := (congrArg H.map (F.map_id a)).trans (H.map_id _)
  map_comp f g := (congrArg H.map (F.map_comp f g)).trans (H.map_comp _ _)

/-- cat.square.twice.proof step 5. Two reversals put the factors back in order. -/
def T (C : Cat) : Functor C C.markedOp.markedOp where
  obj a := a
  map f := ⟨⟨f⟩⟩
  map_id _ := rfl
  map_comp f g := by
    change Marked.mark (Marked.mark (C.cat.comp f g)) =
      Marked.mark (C.markedOp.cat.comp ⟨g⟩ ⟨f⟩)
    rfl

/-- cat.square.twice.proof step 5. Forget both marks in the same equations. -/
def U (C : Cat) : Functor C.markedOp.markedOp C where
  obj a := a
  map x := x.val.val
  map_id _ := rfl
  map_comp x y := by
    change (C.markedOp.cat.comp y.val x.val).val = C.cat.comp x.val.val y.val.val
    rfl

/-- cat.square.twice.proof step 5. Strict inverses and unique originals. -/
theorem markedInverse (C : Cat) :
    comp (T C) (U C) = idFunctor C ∧ comp (U C) (T C) = idFunctor C.markedOp.markedOp ∧
    (∀ A B (x : C.markedOp.markedOp.Hom A B), ∃! f : C.Hom A B, (T C).map f = x) :=
  ⟨rfl, rfl, fun _ _ x => ⟨x.val.val, rfl, fun _ h => congrArg (U C).map h⟩⟩

/-- cat.square.twice.proof step 6. Reverse edges and mark their labels. -/
def Diagram.markedRev (D : Diagram C V G) :
    Diagram C.markedOp V (fun i j => G j i) where
  obj := D.obj
  arr e := ⟨D.arr e⟩

/-- cat.square.twice.proof step 6. Preservation along paths by last-edge induction. -/
theorem markedAlong (D : Diagram C V G) (p : Path G i j) :
    D.markedRev.markedRev.along p = (T C).map (D.along p) := by
  induction p with
  | nil => rw [Diagram.along, Diagram.along]; exact ((T C).map_id (D.obj i)).symm
  | cons p e ih =>
    rw [Diagram.along, Diagram.along]
    exact (congrArg (fun f => C.markedOp.markedOp.cat.comp f ((T C).map (D.arr e))) ih).trans
      ((T C).map_comp (D.along p) (D.arr e)).symm

/-- cat.square.twice.proof step 6. Forget marks to reflect equality. -/
theorem markedCommutes (D : Diagram C V G) (p q : Path G i j) :
    D.markedRev.markedRev.along p = D.markedRev.markedRev.along q ↔
      D.along p = D.along q := by
  rw [markedAlong, markedAlong]
  exact ⟨fun h => congrArg (U C).map h, fun h => congrArg (T C).map h⟩

/-- cat.square.twice.proof steps 1–6. The five conclusions for arbitrary graphs. -/
theorem twice (C : Cat.{u,w}) :
    (C.op.op = C ∧ C.op.op.Obj = C.Obj ∧
      (∀ A B : C.Obj, C.op.op.Hom A B = C.Hom A B) ∧
      (∀ A : C.Obj, C.op.op.cat.id A = C.cat.id A) ∧
      (∀ A B D (f : C.Hom A B) (g : C.Hom B D),
        C.op.op.cat.comp f g = C.op.cat.comp g f ∧ C.op.cat.comp g f = C.cat.comp f g)) ∧
    ((∀ D : Cat.{u,w}, D.op = C ↔ D = C.op) ∧
      (∀ E : Cat.{u,w}, ∀ o : E.Obj, (∀ a, a = o) →
        (∀ f : E.Hom o o, f = E.cat.id o) → E.op = E)) ∧
    (∀ (V : Type v) (G : V → V → Type e) (D : Diagram C V G),
      (∀ i, D.rev.rev.obj i = D.obj i) ∧
      (∀ i j (e : G i j), D.rev.rev.arr e = D.arr e) ∧ D.rev.rev = D ∧
      (∀ i j (p : Path G i j), D.rev.rev.along p = D.along p)) ∧
    ((∀ A, (T C).obj A = A) ∧ (∀ A B (f : C.Hom A B), (T C).map f = ⟨⟨f⟩⟩) ∧
      (∀ A : C.Obj, (U C).obj A = A) ∧ (∀ A B (f : C.Hom A B), (U C).map ⟨⟨f⟩⟩ = f) ∧
      comp (T C) (U C) = idFunctor C ∧ comp (U C) (T C) = idFunctor C.markedOp.markedOp ∧
      (∀ A B (x : C.markedOp.markedOp.Hom A B), ∃! f : C.Hom A B, (T C).map f = x)) ∧
    (∀ (V : Type v) (G : V → V → Type e) (D : Diagram C V G),
      (∀ i, D.markedRev.markedRev.obj i = D.obj i) ∧
      (∀ i j (e : G i j), D.markedRev.markedRev.arr e = ⟨⟨D.arr e⟩⟩) ∧
      (∀ i j (p : Path G i j), D.markedRev.markedRev.along p = (T C).map (D.along p)) ∧
      (∀ i j (p q : Path G i j), D.markedRev.markedRev.along p =
        D.markedRev.markedRev.along q ↔ D.along p = D.along q)) := by
  obtain ⟨objs, homs, ids⟩ := dataReturns C
  exact ⟨⟨twice_eq C, objs, homs, ids, fun _ _ _ => compositesReturn C⟩,
    ⟨op_eq_iff C, oneArrow⟩, fun _ _ => diagramReturns,
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, markedInverse C⟩,
    fun _ _ D => ⟨fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => markedAlong D, fun _ _ => markedCommutes D⟩⟩

end Arche.Lessons.Category.OppositeLaws
