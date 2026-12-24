import Mathlib

/-! A diagram is a finite list of local patches glued by wire labels.
The labels may subdivide arcs. A straight wire enforces equality.
A patch exposes its boundary only. Internal underpasses are evaluated
successively, so they have no independent variables. Signs record the
orientation of the crossing when traversed in the indicated order.
No assertion of planar embeddability is included. -/
namespace Arche.Lessons.Knots.Diagram

structure Wire (A : Type) where
  label : A
  component : ℕ := 0

inductive Patch (A : Type) where
  | straight (a b : Wire A)
  | cross (s : Bool) (x y z : Wire A)
  | curl (s : Bool) (x z : Wire A)
  | pair (s : Bool) (x y z : Wire A)
  | slide (side s t : Bool) (x y z v w : Wire A)

abbrev Code (A : Type) := List (Patch A)
variable {A R : Type}

/-- The two signs in a slide describe the actions of the top and middle
strands. Traversal of the middle is chosen consistently with the bottom. -/
def holds (op : Bool → R → R → R) (f : A → R) : Patch A → Prop
  | .straight a b => f a.label = f b.label
  | .cross s x y z => op s (f x.label) (f y.label) = f z.label
  | .curl s x z => op s (f x.label) (f x.label) = f z.label
  | .pair s x y z =>
    op (!s) (f x.label) (op s (f x.label) (f y.label)) = f z.label
  | .slide side s t x y z v w =>
    let a := f x.label
    let b := f y.label
    let c := f z.label
    let d := op s a b
    d = f v.label ∧
      (if side then op t d (op s a c) else op s a (op t b c)) = f w.label

def Valid (op : Bool → R → R → R) (D : Code A) (f : A → R) :=
  ∀ p ∈ D, holds op f p

inductive Local : Patch A → Patch A → Prop
  | one (s x z) : Local (.curl s x z) (.straight x z)
  | two (s x y z) : Local (.pair s x y z) (.straight y z)
  | three (s t x y z v w) :
    Local (.slide true s t x y z v w) (.slide false s t x y z v w)

/-- Gluing outside a disc, reordering. -/
inductive Move : Code A → Code A → Prop
  | disc {p q} (h : Local p q) (rest) : Move (p :: rest) (q :: rest)
  | reorder {D E} (h : D.Perm E) : Move D E

abbrev Related (D E : Code A) := Relation.EqvGen Move D E

structure Laws (op : Bool → R → R → R) : Prop where
  one : ∀ s x, op s x x = x
  two : ∀ s x y, op (!s) x (op s x y) = y
  three : ∀ s t x y z, op t (op s x y) (op s x z) = op s x (op t y z)

theorem transport {op : Bool → R → R → R} (l : Laws op)
    {D E : Code A} (h : Related D E) (f : A → R) :
    Valid op D f ↔ Valid op E f := by
  induction h with
  | rel _ _ m =>
    cases m with
    | reorder h => simp only [Valid, h.mem_iff]
    | disc h rest =>
      cases h <;> simp [Valid, holds, l.one, l.two, l.three]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

def fox {R : Type} [Ring R] (_ : Bool) (x y : R) := 2*x-y

def wire (a : A) : Wire A := ⟨a, 0⟩
def crossing (a b c : A) : Patch A := .cross true (wire a) (wire b) (wire c)

def circle : Code Unit := []
def twist (s : Bool) : Code (Fin 3) :=
  [.cross s (wire 0) (wire 1) (wire 2),
   .cross s (wire 1) (wire 2) (wire 0),
   .cross s (wire 2) (wire 0) (wire 1)]

/-- Allow arbitrary wire names and explicit internal wires. -/
def Wire.rename {B : Type} (g : A → B) (w : Wire A) : Wire B :=
  ⟨g w.label, w.component⟩

def Patch.rename {B : Type} (g : A → B) : Patch A → Patch B
  | .straight x y => .straight (x.rename g) (y.rename g)
  | .cross s x y z => .cross s (x.rename g) (y.rename g) (z.rename g)
  | .curl s x y => .curl s (x.rename g) (y.rename g)
  | .pair s x y z => .pair s (x.rename g) (y.rename g) (z.rename g)
  | .slide b s t x y z v w =>
    .slide b s t (x.rename g) (y.rename g) (z.rename g) (v.rename g) (w.rename g)

theorem rename_valid {B : Type} (g : A → B) (op : Bool → R → R → R)
    (D : Code A) (f : B → R) :
    Valid op (D.map (Patch.rename g)) f ↔ Valid op D (f ∘ g) := by
  simp only [Valid, List.forall_mem_map]
  apply forall_congr'
  intro p
  cases p <;> rfl

/-- Expose the intermediate underpass of a two- or three-crossing disc.
The middle wire v is the output of the upper crossing in a slide. -/
inductive Disc (A : Type) where
  | two (s : Bool) (x y z : Wire A)
  | three (side s t : Bool) (x y z v w : Wire A)

def Disc.patch : Disc A → Patch A
  | .two s x y z => .pair s x y z
  | .three b s t x y z v w => .slide b s t x y z v w

def Disc.inner (op : Bool → R → R → R) (f : A → R) : Disc A → R
  | .two s x y _ => op s (f x.label) (f y.label)
  | .three b s t x y z _ _ =>
    if b then op s (f x.label) (f z.label) else op t (f y.label) (f z.label)

def Disc.expand : Disc A → Code (Option A)
  | .two s x y z =>
    let u : Wire (Option A) := ⟨none,y.component⟩
    [.cross s (x.rename some) (y.rename some) u,
     .cross (!s) (x.rename some) u (z.rename some)]
  | .three b s t x y z v w =>
    let u : Wire (Option A) := ⟨none,z.component⟩
    let m : Patch (Option A) := .cross s (x.rename some) (y.rename some) (v.rename some)
    if b then [m, .cross s (x.rename some) (z.rename some) u,
      .cross t ⟨some v.label,y.component⟩ u (w.rename some)]
    else [m, .cross t (y.rename some) (z.rename some) u,
      .cross s (x.rename some) u (w.rename some)]

theorem expanded (op : Bool → R → R → R) (d : Disc A) (D : Code A)
    (f : Option A → R) :
    Valid op (d.expand ++ D.map (Patch.rename some)) f ↔
      Valid op (d.patch :: D) (f ∘ some) ∧ f none = d.inner op (f ∘ some) := by
  have cons (p : Patch (Option A)) (L : Code (Option A)) :
      Valid op (p :: L) f ↔ holds op f p ∧ Valid op L f := by simp [Valid]
  have rhs : Valid op (d.patch :: D) (f ∘ some) ↔
      holds op (f ∘ some) d.patch ∧ Valid op D (f ∘ some) := by simp [Valid]
  rw [rhs]
  cases d with
  | two => simp [Disc.expand, cons, rename_valid, Disc.patch, holds, Wire.rename, Disc.inner]; grind
  | three b => cases b <;>
      simp [Disc.expand, cons, rename_valid, Disc.patch, holds, Wire.rename, Disc.inner] <;> grind

/-- For the opposite traversal of the middle strand the equation at its
underpass is read backwards. Its sign reverses as well. -/
def backward (side s t : Bool) (x y z v w : Wire A) (D : Code A) :=
  let d := Disc.three side s t x y z v w
  Patch.cross (!s) (x.rename some) (v.rename some) (y.rename some) ::
    (d.expand.tail ++ D.map (Patch.rename some))

theorem backwards_iff {op : Bool → R → R → R} (l : Laws op)
    (side s t : Bool) (x y z v w : Wire A) (D : Code A) (f : Option A → R) :
    Valid op (backward side s t x y z v w D) f ↔
      Valid op ((Disc.three side s t x y z v w).expand ++ D.map (Patch.rename some)) f := by
  have inv (a b c : R) : op (!s) a c = b ↔ op s a b = c := by
    constructor
    · rintro rfl
      simpa using l.two (!s) a c
    · rintro rfl
      exact l.two s a b
  cases side <;> simp [Valid,backward,Disc.expand,holds,inv]

inductive Chain : {A B : Type} → Code A → Code B → Prop
  | otherCurl {A : Type} (s : Bool) (x z : Wire A) (h : x.component = z.component) (D : Code A) :
    Chain (.cross s x z x :: D) (.straight z x :: D)
  | otherSlide {A : Type} (s t : Bool) (x y z v w : Wire A) (D : Code A) :
    Chain (backward true s t x y z v w D) (backward false s t x y z v w D)
  | join {A : Type} (x : Wire A) (D : Code A) : Chain (.straight x x :: D) D
  | curl {A : Type} (s : Bool) (x z : Wire A) (D : Code A) :
    Chain (.cross s x x z :: D) (.curl s x z :: D)
  | expose {A : Type} (d : Disc A) (D : Code A) :
    Chain (d.patch :: D) (d.expand ++ D.map (Patch.rename some))
  | localMoves {A : Type} {D E : Code A} (h : Related D E) : Chain D E
  | rename {A B : Type} (D : Code A) (e : A ≃ B) :
    Chain D (D.map (Patch.rename e))
  | split {A : Type} (D : Code (Option A)) (x : Wire A) :
    Chain (.straight ⟨none,x.component⟩ (x.rename some) :: D)
      (D.map (Patch.rename (fun a => a.getD x.label)))
  | symm {A B : Type} {D : Code A} {E : Code B} : Chain D E → Chain E D
  | trans {A B C : Type} {D : Code A} {E : Code B} {F : Code C} :
    Chain D E → Chain E F → Chain D F

end Arche.Lessons.Knots.Diagram
