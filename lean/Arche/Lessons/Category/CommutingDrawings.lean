import Arche.Lessons.Category.Universal
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup

/-!
Drawings in a category, commuting and pasting (issue 484). The nodes of a drawing form a quiver and
the labels are a `Universal.Diagram`. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CommutingDrawings

open CategoryTheory Quiver Arche.Lessons.Category.Universal

universe v u w t

variable {C : Type u} [Category.{v} C] {J : Type w} [Quiver.{t} J]

/-- cat.diagrams.drawing. The composite of the labels along a directed path. -/
def composite (D : Diagram J C) {X : J} : ∀ {Y : J}, Path X Y → (D.obj X ⟶ D.obj Y)
  | _, .nil => 𝟙 _
  | _, .cons p e => composite D p ≫ D.map e

theorem composite_comp (D : Diagram J C) {X Y Z : J} (p : Path X Y) (q : Path Y Z) :
    composite D (p.comp q) = composite D p ≫ composite D q := by
  induction q with
  | nil => exact (Category.comp_id _).symm
  | cons q e ih => exact (congrArg (· ≫ D.map e) ih).trans (Category.assoc _ _ _)

/-- cat.diagrams.commute. A path is simple if it visits no node twice. -/
def Simple {X Y : J} (p : Path X Y) : Prop := p.vertices.Nodup

/-- cat.diagrams.commute. Simple paths between two different nodes have equal composites, except that
two single edges are not compared. -/
def Commutes (D : Diagram J C) : Prop :=
  ∀ (X Y : J), X ≠ Y → ∀ p q : Path X Y, Simple p → Simple q → ¬ (p.length = 1 ∧ q.length = 1) →
    composite D p = composite D q

/-- cat.diagrams.loops, the first reading. All paths with at least one edge are compared. -/
def CommutesFirst (D : Diagram J C) : Prop :=
  ∀ (X Y : J) (p q : Path X Y), p.length ≠ 0 → q.length ≠ 0 → composite D p = composite D q

/-- cat.diagrams.loops, the revised reading. Two single edges are not compared. -/
def CommutesRevised (D : Diagram J C) : Prop :=
  ∀ (X Y : J) (p q : Path X Y), p.length ≠ 0 → q.length ≠ 0 → ¬ (p.length = 1 ∧ q.length = 1) →
    composite D p = composite D q

/-- cat.diagrams.polygons, property (a). A path from a node to itself has no edges. -/
def NoCycle (J : Type w) [Quiver.{t} J] : Prop := ∀ (X : J) (p : Path X X), p = .nil

/-- cat.diagrams.polygons, property (b). -/
def AllEqual (D : Diagram J C) : Prop := ∀ (X Y : J) (p q : Path X Y), composite D p = composite D q

/-- Property (b) compares more than the convention does. -/
theorem AllEqual.commutes {D : Diagram J C} (h : AllEqual D) : Commutes D :=
  fun X Y _ p q _ _ _ => h X Y p q

/-- cat.diagrams.commute. Without directed cycles every path is simple. -/
theorem simpleOfNoCycle (h : NoCycle J) {X Y : J} (p : Path X Y) : Simple p := by
  induction p with
  | nil => exact List.nodup_singleton X
  | @cons Y Z p e ih =>
    rw [Simple, Path.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton Z, ?_⟩
    rintro a ha b hb rfl
    cases List.mem_singleton.1 hb
    obtain ⟨p₁, p₂, _⟩ := Path.exists_eq_comp_of_mem_vertices p ha
    exact Path.cons_ne_nil p₂ e (h _ (p₂.cons e))

/-- cat.diagrams.commute. Without directed cycles the convention is the revised reading. -/
theorem commutesIffRevised (h : NoCycle J) (D : Diagram J C) : Commutes D ↔ CommutesRevised D := by
  constructor
  · intro c X Y p q hp hq hpq
    refine c X Y ?_ p q (simpleOfNoCycle h p) (simpleOfNoCycle h q) hpq
    rintro rfl
    exact hp (congrArg Path.length (h X p))
  · intro c X Y hXY p q _ _ hpq
    have pos {X Y : J} (hXY : X ≠ Y) (p : Path X Y) : p.length ≠ 0 := by
      cases p with
      | nil => exact absurd rfl hXY
      | cons p e => exact Nat.succ_ne_zero _
    exact c X Y p q (pos hXY p) (pos hXY q) hpq

/-! ### cat.diagrams.loops -/

/-- cat.diagrams.loops.proof step 1. -/
theorem firstGivesRevised (D : Diagram J C) (h : CommutesFirst D) : CommutesRevised D :=
  fun X Y p q hp hq _ => h X Y p q hp hq

/-- cat.diagrams.loops.proof step 2. Walk the loop once and twice. -/
theorem loopForces (D : Diagram J C) (h : CommutesRevised D) {X : J} (e : X ⟶ X) :
    D.map e ≫ D.map e = D.map e := by
  have k := h X X (.cons (.cons .nil e) e) (.cons .nil e) (by simp) (by simp) (by simp)
  simpa only [composite, Category.id_comp] using k

/-- cat.diagrams.loops.proof step 3. There, back and there again. -/
theorem roundTripForces (D : Diagram J C) (h : CommutesRevised D) {X Y : J} (e : X ⟶ Y)
    (e' : Y ⟶ X) : D.map e ≫ D.map e' ≫ D.map e = D.map e := by
  have k := h X Y (.cons (.cons (.cons .nil e) e') e) (.cons .nil e) (by simp) (by simp)
    (by simp)
  simpa only [composite, Category.id_comp, Category.assoc] using k

/-- cat.diagrams.loops.proof step 4. An idle loop beside two edges. -/
theorem idleLoopForces (D : Diagram J C) (h : CommutesRevised D) {A B : J} (e e' : A ⟶ B)
    (l : B ⟶ B) (hl : D.map l = 𝟙 _) : D.map e = D.map e' := by
  have k := h A B (.cons .nil e') (.cons (.cons .nil e) l) (by simp) (by simp) (by simp)
  simp only [composite, Category.id_comp, hl, Category.comp_id] at k
  exact k.symm

/-- A simple path that ends where it starts has no edges. -/
theorem simpleClosed {X : J} (p : Path X X) (h : Simple p) : p = .nil := by
  cases p with
  | nil => rfl
  | cons p e =>
    rw [Simple, Path.vertices_cons, List.concat_eq_append, List.nodup_append] at h
    exact absurd rfl (h.2.2 X (Path.start_mem_vertices p) X (List.mem_singleton_self X))

theorem Simple.before {X Y Z : J} {p : Path X Y} {e : Y ⟶ Z} (h : Simple (p.cons e)) : Simple p := by
  rw [Simple, Path.vertices_cons, List.concat_eq_append, List.nodup_append] at h
  exact h.1

/-- No simple path runs through a loop. -/
theorem notSimpleLoop {X Y : J} (p : Path X Y) (l : Y ⟶ Y) : ¬ Simple (p.cons l) := by
  intro h
  rw [Simple, Path.vertices_cons, List.concat_eq_append, List.nodup_append] at h
  exact h.2.2 Y (Path.end_mem_vertices p) Y (List.mem_singleton_self Y) rfl

/-- The drawing with one node and one loop. -/
inductive LoopNode | x
inductive LoopEdge : LoopNode → LoopNode → Type | f : LoopEdge .x .x
instance : Quiver LoopNode := ⟨LoopEdge⟩

/-- The drawing with two nodes and an edge each way. -/
inductive RoundNode | x | y
inductive RoundEdge : RoundNode → RoundNode → Type | f : RoundEdge .x .y | g : RoundEdge .y .x
instance : Quiver RoundNode := ⟨RoundEdge⟩

/-- The drawing with two edges from `a` to `b` and a loop at `b`. -/
inductive IdleNode | a | b
inductive IdleEdge : IdleNode → IdleNode → Type
  | f : IdleEdge .a .b | g : IdleEdge .a .b | one : IdleEdge .b .b
instance : Quiver IdleNode := ⟨IdleEdge⟩

def loopDrawing {A : C} (f : A ⟶ A) : Diagram LoopNode C where
  obj _ := A
  map _ := f

def roundDrawing {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : Diagram RoundNode C where
  obj | .x => X | .y => Y
  map | .f => f | .g => g

def idleDrawing {A B : C} (f g : A ⟶ B) : Diagram IdleNode C where
  obj | .a => A | .b => B
  map | .f => f | .g => g | .one => 𝟙 B

/-- cat.diagrams.loops.proof step 5. In the third drawing a simple path from `a` to `b` is one edge. -/
theorem idleSingle (p : Path IdleNode.a IdleNode.b) (h : Simple p) : p.length = 1 := by
  cases p with
  | cons p e =>
    cases e with
    | f => rw [simpleClosed p h.before]; rfl
    | g => rw [simpleClosed p h.before]; rfl
    | one => exact absurd h (notSimpleLoop p _)

/-- cat.diagrams.loops.proof step 5. Our convention asks for nothing in the three drawings. -/
theorem conventionAsksNothing {A B : C} (e : A ⟶ A) (f g : A ⟶ B) (k : B ⟶ A) :
    Commutes (loopDrawing e) ∧ Commutes (roundDrawing f k) ∧ Commutes (idleDrawing f g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨⟩ h
    exact absurd rfl h
  · have one (X Y : RoundNode) (h : X ≠ Y) (p : Path X Y) (hp : Simple p) : p.length = 1 := by
      cases p with
      | nil => exact absurd rfl h
      | cons p e =>
        cases X <;> cases e
        · rw [simpleClosed p hp.before]; rfl
        · exact absurd rfl h
        · exact absurd rfl h
        · rw [simpleClosed p hp.before]; rfl
    exact fun X Y h p q hp hq n => absurd ⟨one X Y h p hp, one X Y h q hq⟩ n
  · rintro (_ | _) (_ | _) h p q hp hq n
    · exact absurd rfl h
    · exact absurd ⟨idleSingle p hp, idleSingle q hq⟩ n
    · have none : ∀ {Y : IdleNode}, Path IdleNode.b Y → Y = .b := by
        intro Y p
        induction p with
        | nil => rfl
        | cons _ e ih =>
          cases ih
          cases e
          rfl
      exact absurd (none p).symm h
    · exact absurd rfl h

/-- cat.diagrams.loops. What both readings force, what the convention leaves open, and the example. -/
theorem loopsAndRoundTrips :
    (∀ (J : Type w) [Quiver.{t} J] (D : Diagram J C), (CommutesFirst D → CommutesRevised D) ∧
      (CommutesRevised D →
        (∀ (X : J) (e : X ⟶ X), D.map e ≫ D.map e = D.map e) ∧
        (∀ (X Y : J) (e : X ⟶ Y) (e' : Y ⟶ X), D.map e ≫ D.map e' ≫ D.map e = D.map e ∧
          D.map e' ≫ D.map e ≫ D.map e' = D.map e') ∧
        (∀ (A B : J) (e e' : A ⟶ B) (l : B ⟶ B), D.map l = 𝟙 _ → D.map e = D.map e'))) ∧
    (∀ {A B : C} (e : A ⟶ A) (f g : A ⟶ B) (k : B ⟶ A),
      Commutes (loopDrawing e) ∧ Commutes (roundDrawing f k) ∧ Commutes (idleDrawing f g)) :=
  ⟨fun _ _ D => ⟨firstGivesRevised D, fun h => ⟨fun _ e => loopForces D h e,
    fun _ _ e e' => ⟨roundTripForces D h e e', roundTripForces D h e' e⟩,
    fun _ _ e e' l hl => idleLoopForces D h e e' l hl⟩⟩, conventionAsksNothing⟩

/-- cat.diagrams.loops, the example. No drawing in sets with `n ↦ n + 1` as a loop commutes in either
of the two other readings. -/
theorem successorLoop (D : Diagram J Type) {X : J} (e : X ⟶ X) (i : D.obj X ≃ ℤ)
    (he : ∀ x, i (D.map e x) = i x + 1) : ¬ CommutesRevised D ∧ ¬ CommutesFirst D := by
  have no : ¬ CommutesRevised D := by
    intro h
    have k : D.map e (D.map e (i.symm 0)) = D.map e (i.symm 0) :=
      congrArg (fun f : D.obj X ⟶ D.obj X => f (i.symm 0)) (loopForces D h e)
    have k' := congrArg i k
    rw [he, he, i.apply_symm_apply] at k'
    exact absurd k' (by decide)
  exact ⟨no, fun h => no (firstGivesRevised D h)⟩

/-! ### cat.diagrams.pasting -/

/-- cat.diagrams.pasting.proof step 1. Cross one triangle, then the other. -/
theorem pasteTriangles {A B E F : C} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ F} {u : A ⟶ E} {v : B ⟶ F}
    (h₁ : f ≫ g = u) (h₂ : g ≫ h = v) : u ≫ h = f ≫ v :=
  calc
    u ≫ h = (f ≫ g) ≫ h := by rw [h₁]
    _ = f ≫ (g ≫ h) := Category.assoc _ _ _
    _ = f ≫ v := by rw [h₂]

/-- cat.diagrams.pasting.proof step 3. Cross the right square, then the left one. -/
theorem pasteSquares {A B E X Y Z : C} {f : A ⟶ B} {g : B ⟶ E} {k : X ⟶ Y} {l : Y ⟶ Z}
    {j : A ⟶ X} {c : B ⟶ Y} {h : E ⟶ Z} (left : f ≫ c = j ≫ k) (right : g ≫ h = c ≫ l) :
    (f ≫ g) ≫ h = f ≫ (c ≫ l) ∧ (f ≫ g) ≫ h = j ≫ (k ≫ l) := by
  have first : (f ≫ g) ≫ h = f ≫ (c ≫ l) :=
    (Category.assoc _ _ _).trans (congrArg (f ≫ ·) right)
  refine ⟨first, ?_⟩
  calc
    (f ≫ g) ≫ h = f ≫ (c ≫ l) := first
    _ = (f ≫ c) ≫ l := (Category.assoc _ _ _).symm
    _ = (j ≫ k) ≫ l := congrArg (· ≫ l) left
    _ = j ≫ (k ≫ l) := Category.assoc _ _ _

/-- List the directed paths with two given ends in a finite drawing without directed cycles: take the
last edge, then the path before it. -/
syntax "list_paths" ident : tactic
macro_rules
  | `(tactic| list_paths $p) => `(tactic|
      (rcases $p:ident with _ | ⟨q, e⟩ <;> try (cases e <;> list_paths q)))

/-- Four nodes and five edges: the path `f`, `g`, `h` and the chords `u`, `v`. -/
inductive ChordNode | a | b | c | d
inductive ChordEdge : ChordNode → ChordNode → Type
  | f : ChordEdge .a .b | g : ChordEdge .b .c | h : ChordEdge .c .d
  | u : ChordEdge .a .c | v : ChordEdge .b .d
instance : Quiver ChordNode := ⟨ChordEdge⟩

def fourDrawing {A B E F : C} (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ F) (u : A ⟶ E) (v : B ⟶ F) :
    Diagram ChordNode C where
  obj | .a => A | .b => B | .c => E | .d => F
  map | .f => f | .g => g | .h => h | .u => u | .v => v

/-- Six nodes and seven edges: two squares with the common side `c`. -/
inductive SixNode | a | b | c | d | e | f
inductive SixEdge : SixNode → SixNode → Type
  | f : SixEdge .a .b | g : SixEdge .b .c | k : SixEdge .d .e | l : SixEdge .e .f
  | j : SixEdge .a .d | c : SixEdge .b .e | h : SixEdge .c .f
instance : Quiver SixNode := ⟨SixEdge⟩

def sixDrawing {A B E X Y Z : C} (f : A ⟶ B) (g : B ⟶ E) (k : X ⟶ Y) (l : Y ⟶ Z)
    (j : A ⟶ X) (c : B ⟶ Y) (h : E ⟶ Z) : Diagram SixNode C where
  obj | .a => A | .b => B | .c => E | .d => X | .e => Y | .f => Z
  map | .f => f | .g => g | .k => k | .l => l | .j => j | .c => c | .h => h

/-- cat.diagrams.pasting.proof step 2. List all paths between any two of the four nodes. -/
theorem fourCommutes {A B E F : C} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ F} {u : A ⟶ E} {v : B ⟶ F}
    (h₁ : f ≫ g = u) (h₂ : g ≫ h = v) : AllEqual (fourDrawing f g h u v) := by
  have h₃ := pasteTriangles h₁ h₂
  have h₄ : (f ≫ g) ≫ h = f ≫ v := (congrArg (· ≫ h) h₁).trans h₃
  have h₅ : (f ≫ g) ≫ h = u ≫ h := congrArg (· ≫ h) h₁
  intro X Y p q
  cases X <;> cases Y <;> list_paths p <;> list_paths q <;>
    simp only [composite, fourDrawing, Category.id_comp] <;>
    first
      | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm | exact h₃ | exact h₃.symm
      | exact h₄ | exact h₄.symm | exact h₅ | exact h₅.symm

/-- cat.diagrams.pasting.proof step 4. List all paths between any two of the six nodes. -/
theorem sixCommutes {A B E X Y Z : C} {f : A ⟶ B} {g : B ⟶ E} {k : X ⟶ Y} {l : Y ⟶ Z}
    {j : A ⟶ X} {c : B ⟶ Y} {h : E ⟶ Z} (left : f ≫ c = j ≫ k) (right : g ≫ h = c ≫ l) :
    AllEqual (sixDrawing f g k l j c h) := by
  obtain ⟨h₁, h₂⟩ := pasteSquares left right
  rw [← Category.assoc] at h₁ h₂
  have h₃ := h₁.symm.trans h₂
  intro X Y p q
  cases X <;> cases Y <;> list_paths p <;> list_paths q <;>
    simp only [composite, sixDrawing, Category.id_comp] <;>
    first
      | exact left | exact left.symm | exact right | exact right.symm | exact h₁ | exact h₁.symm
      | exact h₂ | exact h₂.symm | exact h₃ | exact h₃.symm

/-- cat.diagrams.pasting, all three parts. `AllEqual` compares all paths, not only simple ones. -/
theorem pasting :
    (∀ {A B E F : C} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ F} {u : A ⟶ E} {v : B ⟶ F},
      f ≫ g = u → g ≫ h = v → u ≫ h = f ≫ v ∧ Commutes (fourDrawing f g h u v)) ∧
    (∀ {A B E X Y Z : C} {f : A ⟶ B} {g : B ⟶ E} {k : X ⟶ Y} {l : Y ⟶ Z} {j : A ⟶ X} {c : B ⟶ Y}
      {h : E ⟶ Z}, f ≫ c = j ≫ k → g ≫ h = c ≫ l →
      (f ≫ g) ≫ h = j ≫ (k ≫ l) ∧ Commutes (sixDrawing f g k l j c h)) ∧
    (∀ {A B : C} (f : A ⟶ B), 𝟙 A ≫ f = f ∧ f ≫ 𝟙 B = f ∧
      Commutes (fourDrawing (𝟙 A) f (𝟙 B) f f) ∧
      ∀ p : Path ChordNode.a ChordNode.d, composite (fourDrawing (𝟙 A) f (𝟙 B) f f) p = f) := by
  refine ⟨fun h₁ h₂ => ⟨pasteTriangles h₁ h₂, (fourCommutes h₁ h₂).commutes⟩,
    fun l r => ⟨(pasteSquares l r).2, (sixCommutes l r).commutes⟩, fun {A B} f => ?_⟩
  have all := fourCommutes (Category.id_comp f) (Category.comp_id f)
  refine ⟨Category.id_comp f, Category.comp_id f, all.commutes, fun p => ?_⟩
  refine (all _ _ p (.cons (.cons .nil ChordEdge.u) ChordEdge.h)).trans ?_
  exact (congrArg (· ≫ 𝟙 B) (Category.id_comp f)).trans (Category.comp_id f)

/-! ### cat.diagrams.polygons -/

section Polygons

variable {V : Type w} [Quiver.{t} V]

/-- The nodes of the larger drawing: those of `D` and the `n` new nodes on the route. -/
inductive Node (V : Type w) (n : ℕ) : Type w
  | old (v : V) : Node V n
  | new (i : Fin n) : Node V n

/-- The node where the edge with number `i` of the route starts: `X`, then the new nodes in order. -/
def stop (X : V) {n : ℕ} : Fin (n + 1) → Node V n := Fin.cases (.old X) .new

/-- The edges of the larger drawing: those of `D`, one into each new node, and a last one into `Y`.
For `n = 0` the route is the last edge alone, from `X` to `Y`. -/
inductive RouteEdge (X Y : V) (n : ℕ) : Node V n → Node V n → Type (max w t)
  | old {a b : V} (e : a ⟶ b) : RouteEdge X Y n (.old a) (.old b)
  | step (i : Fin n) : RouteEdge X Y n (stop X i.castSucc) (.new i)
  | last : RouteEdge X Y n (stop X (Fin.last n)) (.old Y)

/-- The node type, with the two ends of the route. -/
def Larger (_ _ : V) (n : ℕ) : Type w := Node V n

instance (X Y : V) (n : ℕ) : Quiver.{max w t} (Larger X Y n) := ⟨RouteEdge X Y n⟩

/-- The object at each node of the larger drawing. -/
def objects (D : Diagram V C) {n : ℕ} (N : Fin n → C) : Node V n → C
  | .old v => D.obj v
  | .new i => N i

/-- cat.diagrams.polygons. A new route from `X` to `Y` with `n` new nodes and `n + 1` edges. -/
structure Route (D : Diagram V C) (X Y : V) where
  n : ℕ
  obj : Fin n → C
  step : ∀ i : Fin n, objects D obj (stop X i.castSucc) ⟶ obj i
  last : objects D obj (stop X (Fin.last n)) ⟶ D.obj Y

variable {D : Diagram V C} {X Y : V}

/-- cat.diagrams.polygons. The larger drawing `D'`. -/
def Route.larger (r : Route D X Y) : Diagram (Larger X Y r.n) C where
  obj := objects D r.obj
  map
    | .old e => D.map e
    | .step i => r.step i
    | .last => r.last

/-- The route from `X` up to the start of its edge with number `i`. -/
def along (X Y : V) (n : ℕ) (i : Fin (n + 1)) :
    @Path (Larger X Y n) _ (.old X) (stop X i) :=
  Fin.induction (motive := fun i => @Path (Larger X Y n) _ (.old X) (stop X i))
    .nil (fun i p => p.cons (RouteEdge.step i)) i

/-- The whole route `r`, as a path of the larger drawing. -/
def Route.path (r : Route D X Y) : @Path (Larger X Y r.n) _ (.old X) (.old Y) :=
  (along X Y r.n (Fin.last r.n)).cons RouteEdge.last

/-- cat.diagrams.polygons.proof step 1. The composite of the rest of the route, from each node on it
to `Y`. -/
def Route.rest (r : Route D X Y) (i : Fin (r.n + 1)) : objects D r.obj (stop X i) ⟶ D.obj Y :=
  Fin.reverseInduction (motive := fun i => objects D r.obj (stop X i) ⟶ D.obj Y)
    r.last (fun i f => r.step i ≫ f) i

theorem Route.rest_last (r : Route D X Y) : r.rest (Fin.last r.n) = r.last :=
  Fin.reverseInduction_last ..

theorem Route.rest_step (r : Route D X Y) (i : Fin r.n) :
    r.rest i.castSucc = r.step i ≫ r.rest i.succ :=
  Fin.reverseInduction_castSucc ..

/-- Cut the route anywhere: the two parts compose to the whole. -/
theorem Route.cut (r : Route D X Y) (i : Fin (r.n + 1)) :
    composite r.larger (along X Y r.n i) ≫ r.rest i = r.rest 0 := by
  induction i using Fin.induction with
  | zero => exact Category.id_comp _
  | succ i ih =>
    refine Eq.trans ?_ ih
    rw [r.rest_step i]
    exact Category.assoc _ _ _

theorem Route.whole (r : Route D X Y) : r.rest 0 = composite r.larger r.path :=
  ((r.cut (Fin.last r.n)).symm.trans (congrArg (_ ≫ ·) r.rest_last))

/-- cat.diagrams.polygons.proof step 1. Move every new node forward to `Y`. -/
def ahead (X Y : V) {n : ℕ} : Larger X Y n → V
  | .old v => v
  | .new _ => Y

/-- The rest of the route from a new node, and no edges from an old one. -/
def Route.toAhead (r : Route D X Y) : ∀ Z : Larger X Y r.n, r.larger.obj Z ⟶ D.obj (ahead X Y Z)
  | .old _ => 𝟙 _
  | .new i => r.rest i.succ

/-- From the node with number `i` on the route: `p` from `X`, and nothing from a new node. -/
def onward (p : Path X Y) {n : ℕ} (i : Fin (n + 1)) : Path (ahead X Y (n := n) (stop X i)) Y :=
  Fin.cases (motive := fun i => Path (ahead X Y (n := n) (stop X i)) Y) p (fun _ => .nil) i

/-- cat.diagrams.polygons.proof step 1. The first edge of the route becomes `p`, its other edges
become nothing, and an edge of `D` stays as it is. -/
def pushEdge (p : Path X Y) {n : ℕ} :
    ∀ {a b : Larger X Y n}, (a ⟶ b) → Path (ahead X Y a) (ahead X Y b)
  | _, _, .old e => e.toPath
  | _, _, .step i => onward p i.castSucc
  | _, _, .last => onward p (Fin.last n)

/-- cat.diagrams.polygons.proof step 1. Push a path of `D'` back into `D`. -/
def push (p : Path X Y) {n : ℕ} {a : Larger X Y n} :
    ∀ {b : Larger X Y n}, Path a b → Path (ahead X Y a) (ahead X Y b)
  | _, .nil => .nil
  | _, .cons s e => (push p s).comp (pushEdge p e)

/-- Going on from the route through `p`, or along the rest of the route, is the same. -/
theorem onward_composite (r : Route D X Y) (p : Path X Y) (h : composite r.larger r.path = composite D p)
    (i : Fin (r.n + 1)) : r.toAhead (stop X i) ≫ composite D (onward p i) = r.rest i := by
  cases i using Fin.cases with
  | zero => exact (Category.id_comp _).trans (h.symm.trans r.whole.symm)
  | succ i => exact Category.comp_id _

/-- cat.diagrams.polygons.proof step 1, for one edge. -/
theorem pushEdge_composite (r : Route D X Y) (p : Path X Y)
    (h : composite r.larger r.path = composite D p) {a b : Larger X Y r.n} (e : a ⟶ b) :
    r.larger.map e ≫ r.toAhead b = r.toAhead a ≫ composite D (pushEdge p e) := by
  cases e with
  | old e =>
    refine (Category.comp_id _).trans ?_
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  | step i => exact (r.rest_step i).symm.trans (onward_composite r p h i.castSucc).symm
  | last =>
    exact (Category.comp_id _).trans
      (r.rest_last.symm.trans (onward_composite r p h (Fin.last r.n)).symm)

/-- cat.diagrams.polygons.proof step 1. The path that was pushed back has the same composite. -/
theorem push_composite (r : Route D X Y) (p : Path X Y)
    (h : composite r.larger r.path = composite D p) {a b : Larger X Y r.n} (s : Path a b) :
    composite r.larger s ≫ r.toAhead b = r.toAhead a ≫ composite D (push p s) := by
  induction s with
  | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | @cons b c s e ih =>
    calc
      (composite r.larger s ≫ r.larger.map e) ≫ r.toAhead c
          = composite r.larger s ≫ (r.toAhead b ≫ composite D (pushEdge p e)) := by
        rw [Category.assoc, pushEdge_composite r p h e]
      _ = (r.toAhead a ≫ composite D (push p s)) ≫ composite D (pushEdge p e) := by
        rw [← Category.assoc, ih]
      _ = r.toAhead a ≫ composite D ((push p s).comp (pushEdge p e)) := by
        rw [composite_comp, Category.assoc]

/-- The place of a node on the route. Old nodes are put behind all new ones. -/
def place {n : ℕ} : Larger X Y n → ℕ
  | .old _ => n
  | .new i => i

theorem place_stop (p : Path X Y) (hXY : X ≠ Y) {n : ℕ} (i : Fin (n + 1))
    (h : (onward p i).length = 0) : place (X := X) (Y := Y) (stop X i) + 1 = i := by
  cases i using Fin.cases with
  | zero => exact absurd (Path.eq_of_length_zero p h) hXY
  | succ i => rfl

/-- cat.diagrams.polygons.proof step 2. An edge that is pushed back to nothing leads further along the
route. -/
theorem place_lt (p : Path X Y) (hXY : X ≠ Y) {n : ℕ} {a b : Larger X Y n} (e : a ⟶ b)
    (h : (pushEdge p e).length = 0) : place a < place b := by
  cases e with
  | old e => exact absurd h (Nat.succ_ne_zero _)
  | step i => exact Nat.lt_of_succ_le (place_stop p hXY _ h).le
  | last => exact Nat.lt_of_succ_le (place_stop p hXY _ h).le

/-- cat.diagrams.polygons.proof step 2. The larger drawing has no directed cycle. -/
theorem noCycle (p : Path X Y) (hXY : X ≠ Y) (n : ℕ) (ha : NoCycle V) : NoCycle (Larger X Y n) := by
  have climb {a b : Larger X Y n} (s : Path a b) (h : (push p s).length = 0) :
      place a + s.length ≤ place b := by
    induction s with
    | nil => exact le_rfl
    | cons s e ih =>
      have h' : (push p s).length + (pushEdge p e).length = 0 :=
        (Path.length_comp _ _).symm.trans h
      have h₁ := ih (Nat.eq_zero_of_add_eq_zero h').1
      have h₂ := place_lt p hXY e (Nat.eq_zero_of_add_eq_zero h').2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h₁ h₂)
  intro a s
  have h := climb s (congrArg Path.length (ha _ (push p s)))
  have h₀ : s.length = 0 := by omega
  cases s with
  | nil => rfl
  | cons s e => exact absurd h₀ (Nat.succ_ne_zero _)

/-- cat.diagrams.polygons.proof step 3. Paths with the same start that end at an old node. -/
theorem oldEnd (r : Route D X Y) (p : Path X Y) (h : composite r.larger r.path = composite D p)
    (hb : AllEqual D) {a : Larger X Y r.n} {W : V}
    (s t : @Path (Larger X Y r.n) _ a (.old W)) : composite r.larger s = composite r.larger t := by
  have hs := push_composite r p h s
  have ht := push_composite r p h t
  have e : composite r.larger s ≫ 𝟙 (D.obj W) = composite r.larger t ≫ 𝟙 (D.obj W) :=
    hs.trans ((congrArg (r.toAhead a ≫ ·) (hb _ _ _ _)).trans ht.symm)
  exact (Category.comp_id _).symm.trans (e.trans (Category.comp_id _))

/-- cat.diagrams.polygons.proof step 4. A new node has one edge into it. Take it off both paths and go
back along the route, until the end is `X`. -/
theorem routeEnd (r : Route D X Y) (p : Path X Y) (h : composite r.larger r.path = composite D p)
    (hXY : X ≠ Y) (ha : NoCycle V) (hb : AllEqual D) {a : Larger X Y r.n} (i : Fin (r.n + 1)) :
    ∀ s t : @Path (Larger X Y r.n) _ a (stop X i), composite r.larger s = composite r.larger t := by
  have cycle := noCycle p hXY r.n ha
  induction i using Fin.induction with
  | zero => exact oldEnd r p h hb
  | succ i ih =>
    intro s t
    change @Path (Larger X Y r.n) _ a (.new i) at s t
    change @composite C _ _ _ r.larger a (.new i) s = @composite C _ _ _ r.larger a (.new i) t
    cases s with
    | nil => exact congrArg (composite r.larger) (cycle _ t).symm
    | cons s e =>
      cases t with
      | nil => exact (Path.cons_ne_nil (V := Larger X Y r.n) s e (cycle _ _)).elim
      | cons t e' =>
        cases e
        cases e'
        exact congrArg (· ≫ r.step i) (ih s t)

/-- cat.diagrams.polygons, the theorem. Adding a route beside `p` with the same composite keeps both
properties. -/
theorem addPolygon (D : Diagram V C) (ha : NoCycle V) (hb : AllEqual D) {X Y : V} (hXY : X ≠ Y)
    (p : Path X Y) (r : Route D X Y) (h : composite r.larger r.path = composite D p) :
    NoCycle (Larger X Y r.n) ∧ AllEqual r.larger := by
  refine ⟨noCycle p hXY r.n ha, ?_⟩
  rintro a (W | i) s t
  · exact oldEnd r p h hb s t
  · exact routeEnd r p h hXY ha hb i.succ s t

end Polygons

/-- cat.diagrams.polygons.proof step 5. The nodes of a single directed path with `m` edges. -/
inductive LineNode (m : ℕ) : Type w
  | at (i : Fin (m + 1)) : LineNode m

/-- Its edges: one from each node to the next. -/
inductive LineEdge (m : ℕ) : LineNode.{w} m → LineNode.{w} m → Type (max w t)
  | step (i : Fin m) : LineEdge m (.at i.castSucc) (.at i.succ)

instance lineQuiver (m : ℕ) : Quiver.{max w t} (LineNode.{w} m) := ⟨LineEdge.{w, t} m⟩

def LineNode.number {m : ℕ} : LineNode.{w} m → ℕ | .at i => i

/-- cat.diagrams.polygons.proof step 5. On a single path there is no directed cycle. -/
theorem lineNoCycle (m : ℕ) : NoCycle (LineNode.{w} m) := by
  have climb {a b : LineNode.{w} m} (s : Path a b) : a.number + s.length = b.number := by
    induction s with
    | nil => rfl
    | cons s e ih =>
      cases e with
      | step i => exact congrArg Nat.succ ih
  intro a s
  have h := climb s
  cases s with
  | nil => rfl
  | cons s e =>
    rw [Path.length_cons] at h
    omega

/-- cat.diagrams.polygons.proof step 5. Between two nodes of a single path there is at most one path. -/
theorem lineUnique {m : ℕ} {a b : LineNode.{w} m} (s t : @Path _ (lineQuiver.{w, t} m) a b) :
    s = t := by
  have into {b b' c c' : LineNode.{w} m} (e : LineEdge.{w, t} m b c)
      (e' : LineEdge.{w, t} m b' c') (h : c = c') :
      b = b' ∧ HEq e e' := by
    cases e with
    | step i =>
      cases e' with
      | step j =>
        have hij : i = j := Fin.succ_injective m (LineNode.at.inj h)
        cases hij
        exact ⟨rfl, HEq.rfl⟩
  induction s with
  | nil => exact (lineNoCycle m a t).symm
  | cons s e ih =>
    cases t with
    | nil => exact absurd (lineNoCycle m _ (s.cons e)) (Path.cons_ne_nil _ _)
    | cons t e' =>
      obtain ⟨rfl, he⟩ := into e e' rfl
      cases he
      rw [ih t]

/-- cat.diagrams.polygons, the consequence. Start with a single directed path and add finitely many
routes, each of which closes a commuting polygon. -/
inductive Built : ∀ {V : Type w} [Quiver.{max w t} V], Diagram V C → Prop
  | line (m : ℕ) (D : Diagram (LineNode.{w} m) C) : Built D
  | add {V : Type w} [Quiver.{max w t} V] {D : Diagram V C} (before : Built D) {X Y : V} (hXY : X ≠ Y)
      (p : Path X Y) (r : Route D X Y) (polygon : composite r.larger r.path = composite D p) :
      Built r.larger

/-- cat.diagrams.polygons, the theorem and its consequence. -/
theorem polygons :
    (∀ {V : Type w} [Quiver.{t} V] (D : Diagram V C), NoCycle V → AllEqual D →
      ∀ {X Y : V}, X ≠ Y → ∀ (p : Path X Y) (r : Route D X Y),
        composite r.larger r.path = composite D p →
        NoCycle (Larger X Y r.n) ∧ AllEqual r.larger) ∧
    (∀ {V : Type w} [Quiver.{max w t} V] (D : Diagram V C), Built D →
      NoCycle V ∧ AllEqual D ∧ Commutes D ∧ ∀ {a b : V} (e e' : a ⟶ b), D.map e = D.map e') := by
  refine ⟨fun D ha hb _ _ hXY p r h => addPolygon D ha hb hXY p r h, ?_⟩
  intro V _ D built
  have both : NoCycle V ∧ AllEqual D := by
    induction built with
    | line m D => exact ⟨lineNoCycle m, fun _ _ p q => congrArg _ (lineUnique p q)⟩
    | add _ hXY p r polygon ih => exact addPolygon _ ih.1 ih.2 hXY p r polygon
  refine ⟨both.1, both.2, both.2.commutes, fun {a b} e e' => ?_⟩
  have k := both.2 a b (.cons .nil e) (.cons .nil e')
  simpa only [composite, Category.id_comp] using k

/-! ### cat.diagrams.planar -/

/-- Two routes `a → c → b` and `a → d → b`, and a node `e` between them with arrows to `c` and `d`. -/
inductive PlaneNode | a | b | c | d | e
inductive PlaneEdge : PlaneNode → PlaneNode → Type
  | ac : PlaneEdge .a .c | ad : PlaneEdge .a .d | cb : PlaneEdge .c .b | db : PlaneEdge .d .b
  | ec : PlaneEdge .e .c | ed : PlaneEdge .e .d
instance : Quiver PlaneNode := ⟨PlaneEdge⟩

/-- The edges on the boundary of the region with the corners `a`, `c`, `e`, `d`. -/
def PlaneEdge.upper : ∀ {X Y : PlaneNode}, (X ⟶ Y) → Prop
  | _, _, .ac | _, _, .ad | _, _, .ec | _, _, .ed => True
  | _, _, .cb | _, _, .db => False

/-- The edges on the boundary of the region with the corners `e`, `c`, `b`, `d`. -/
def PlaneEdge.lower : ∀ {X Y : PlaneNode}, (X ⟶ Y) → Prop
  | _, _, .ec | _, _, .ed | _, _, .cb | _, _, .db => True
  | _, _, .ac | _, _, .ad => False

/-- Every edge of the path satisfies `S`. -/
def Along (S : ∀ {X Y : J}, (X ⟶ Y) → Prop) {X : J} : ∀ {Y : J}, Path X Y → Prop
  | _, .nil => True
  | _, .cons p e => Along S p ∧ S e

/-- cat.diagrams.planar. A polygon commutes if directed paths along its boundary with the same ends
have equal composites. -/
def PolygonCommutes (D : Diagram J C) (S : ∀ {X Y : J}, (X ⟶ Y) → Prop) : Prop :=
  ∀ (X Y : J) (p q : Path X Y), Along S p → Along S q → composite D p = composite D q

/-- cat.diagrams.planar.witness. The labels: `A = C = D` has one element, `B` has two and `E` none. -/
def planeDrawing : Diagram PlaneNode Type where
  obj | .a | .c | .d => Unit | .b => Bool | .e => Empty
  map
    | .ac => TypeCat.ofHom fun _ => () | .ad => TypeCat.ofHom fun _ => ()
    | .cb => TypeCat.ofHom fun _ => false | .db => TypeCat.ofHom fun _ => true
    | .ec => TypeCat.ofHom fun x => x.elim | .ed => TypeCat.ofHom fun x => x.elim

/-- cat.diagrams.planar.witness step 2. Along the upper polygon two paths with the same ends are the
same path. -/
theorem upperNothing (X Y : PlaneNode) (p q : Path X Y) (hp : Along PlaneEdge.upper p)
    (hq : Along PlaneEdge.upper q) : p = q ∧ p.length ≤ 1 := by
  cases X <;> cases Y <;> list_paths p <;> list_paths q <;>
    first
      | exact ⟨rfl, by decide⟩
      | exact hp.2.elim

/-- cat.diagrams.planar.witness step 3. Along the lower polygon the two routes start at the empty
set. -/
theorem lowerCommutes : PolygonCommutes planeDrawing PlaneEdge.lower := by
  intro X Y p q hp hq
  cases X <;> cases Y <;> list_paths p <;> list_paths q <;>
    first
      | rfl
      | exact hp.1.2.elim
      | exact (by ext x; exact (show Empty from x).elim)

/-- cat.diagrams.planar.witness. No directed cycle, both polygons commute, and the drawing does not. -/
theorem planarRuleFails :
    NoCycle PlaneNode ∧ PolygonCommutes planeDrawing PlaneEdge.upper ∧
    PolygonCommutes planeDrawing PlaneEdge.lower ∧ ¬ Commutes planeDrawing := by
  have acyclic : NoCycle PlaneNode := by
    intro X p
    cases X <;> list_paths p <;> rfl
  refine ⟨acyclic, fun X Y p q hp hq => congrArg _ (upperNothing X Y p q hp hq).1,
    lowerCommutes, fun h => ?_⟩
  have k := h .a .b (fun e => nomatch e) (.cons (.cons .nil PlaneEdge.ac) PlaneEdge.cb)
    (.cons (.cons .nil PlaneEdge.ad) PlaneEdge.db) (simpleOfNoCycle acyclic _)
    (simpleOfNoCycle acyclic _) (by simp)
  have k' : false = true := congrArg (fun f : (Unit : Type) ⟶ Bool => f ()) k
  exact Bool.noConfusion k'

end Arche.Lessons.Category.CommutingDrawings
