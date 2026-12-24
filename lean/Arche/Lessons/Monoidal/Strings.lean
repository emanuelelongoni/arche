import Arche.Lessons.Monoidal.Strict

/-! String diagrams with strings that run downwards and do not cross: layers, diagrams, moves,
values. -/

open CategoryTheory MonoidalCategory Arche.Lessons.Monoidal.Strict
set_option autoImplicit false
namespace Arche.Lessons.Monoidal.Strings
universe v u
variable {O G : Type*} (a b : G → List O)

/-- A layer `(u, g, v)`. -/
structure Layer (O G : Type*) where
  left : List O
  box : G
  right : List O

/-- The word at the top of a layer, `u a(g) v`. -/
def Layer.top (l : Layer O G) : List O := l.left ++ a l.box ++ l.right
/-- The word at the bottom of a layer, `u b(g) v`. -/
def Layer.bot (l : Layer O G) : List O := l.left ++ b l.box ++ l.right

/-- `IsDiagram a b w D w'`: the sequence `D` of layers is a diagram from `w` to `w'`. -/
def IsDiagram (w : List O) : List (Layer O G) → List O → Prop
  | [], w' => w = w'
  | l :: D, w' => w = l.top a ∧ IsDiagram (l.bot b) D w'

/-- A move: two consecutive layers with boxes side by side change their order. The inverse
moves come with the equivalence relation that is generated. -/
inductive Move : List (Layer O G) → List (Layer O G) → Prop
  | slide (P Q : List (Layer O G)) (u v w : List O) (g h : G) :
      Move (P ++ ⟨u, g, v ++ a h ++ w⟩ :: ⟨u ++ b g ++ v, h, w⟩ :: Q)
        (P ++ ⟨u ++ a g ++ v, h, w⟩ :: ⟨u, g, v ++ b h ++ w⟩ :: Q)

/-- Two diagrams can be transformed into each other by moves in both directions. -/
def Equivalent : List (Layer O G) → List (Layer O G) → Prop := Relation.EqvGen (Move a b)

/-- `n` moves, all in the direction in which the box on the right goes up. -/
inductive Moves : ℕ → List (Layer O G) → List (Layer O G) → Prop
  | zero (D : List (Layer O G)) : Moves 0 D D
  | succ {n : ℕ} {D E F : List (Layer O G)} : Moves n D E → Move a b E F → Moves (n + 1) D F

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (ob : O → C)

/-- The object `[w]`, the product of the objects of the letters. -/
def word : List O → C
  | [] => 𝟙_ C
  | o :: w => ob o ⊗ word w

variable [IsStrict C]

lemma word_append (w x : List O) : word ob (w ++ x) = word ob w ⊗ word ob x := by
  induction w with
  | nil => exact (IsStrict.one_tensor _).symm
  | cons o w ih => simp only [List.cons_append, word, ih, IsStrict.assoc]

lemma word_three (u v w : List O) :
    word ob (u ++ v ++ w) = (word ob u ⊗ word ob v) ⊗ word ob w := by
  rw [word_append, word_append]

lemma layer_top (l : Layer O G) :
    word ob (l.top a) = (word ob l.left ⊗ word ob (a l.box)) ⊗ word ob l.right :=
  word_three ob _ _ _

lemma layer_bot (l : Layer O G) :
    word ob (l.bot b) = (word ob l.left ⊗ word ob (b l.box)) ⊗ word ob l.right :=
  word_three ob _ _ _

variable {a b} (ar : ∀ g, word ob (a g) ⟶ word ob (b g))

/-- The value `1 ⊗ [g] ⊗ 1` of a layer. -/
def layerValue (l : Layer O G) : word ob (l.top a) ⟶ word ob (l.bot b) :=
  eqToHom (layer_top a ob l) ≫ ((𝟙 (word ob l.left) ⊗ₘ ar l.box) ⊗ₘ 𝟙 (word ob l.right)) ≫
    eqToHom (layer_bot b ob l).symm

/-- The value of a diagram, the composition of the values of its layers. -/
def value : (w : List O) → (D : List (Layer O G)) → (w' : List O) → IsDiagram a b w D w' →
    (word ob w ⟶ word ob w')
  | _, [], _, h => eqToHom (congrArg (word ob) h)
  | _, l :: D, w', h =>
    eqToHom (congrArg (word ob) h.1) ≫ layerValue ob ar l ≫ value (l.bot b) D w' h.2

/-! ### Values as elements of the monoid of all arrows -/

/-- The identity of `[w]`. -/
def one (w : List O) : Arrow C := Arrow.mk (𝟙 (word ob w))

lemma one_append (w x : List O) : one ob (w ++ x) = one ob w * one ob x := by
  rw [one, one, one, id_mul_id]
  exact mk_id_congr (word_append ob w x)

/-- The value of a layer in the monoid of arrows. -/
def layerArrow (l : Layer O G) : Arrow C :=
  one ob l.left * Arrow.mk (ar l.box) * one ob l.right

lemma mk_layerValue (l : Layer O G) : Arrow.mk (layerValue ob ar l) = layerArrow ob ar l := by
  rw [layerValue, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

/-- `r` is the value of the sequence `D`, which begins with the word `w`. -/
def Value (w : List O) : List (Layer O G) → Arrow C → Prop
  | [], r => r = one ob w
  | l :: D, r => w = l.top a ∧ ∃ s, Value (l.bot b) D s ∧ Comp (layerArrow ob ar l) s r

lemma mk_value (w : List O) (D : List (Layer O G)) (w' : List O) (h : IsDiagram a b w D w') :
    Value ob ar w D (Arrow.mk (value ob ar w D w' h)) := by
  induction D generalizing w with
  | nil => exact eqToHom_mk _
  | cons l D ih =>
    refine ⟨h.1, _, ih _ h.2, ?_⟩
    rw [value, Arrow.arrow_mk_eqToHom_comp, ← mk_layerValue]
    exact Comp.mk _ _

lemma Value.unique {w : List O} {D : List (Layer O G)} {r r' : Arrow C}
    (h : Value ob ar w D r) (h' : Value ob ar w D r') : r = r' := by
  induction D generalizing w r r' with
  | nil => exact Eq.trans h (Eq.symm h')
  | cons l D ih =>
    obtain ⟨-, s, hs, hc⟩ := h
    obtain ⟨-, s', hs', hc'⟩ := h'
    obtain rfl := ih hs hs'
    exact hc.unique hc'

/-- Diagrams below each other are composed. -/
lemma value_append {w w' : List O} {D E : List (Layer O G)} (hD : IsDiagram a b w D w')
    {r s t : Arrow C} (h : Value ob ar w D r) (k : Value ob ar w' E s) (c : Comp r s t) :
    Value ob ar w (D ++ E) t := by
  induction D generalizing w r t with
  | nil =>
    obtain rfl : w = w' := hD
    obtain rfl : r = one ob w := h
    have : t = s := by
      have hs : one ob w = Arrow.mk (𝟙 s.left) := by
        obtain ⟨X, Y, Z, f, g, e, rfl, -⟩ := c
        have hX : word ob w = X := congrArg (·.left) e
        have hY : word ob w = Y := congrArg (·.right) e
        exact mk_id_congr hY
      rw [hs] at c
      exact c.unique (Comp.id_left s)
    rw [this]; exact k
  | cons l D ih =>
    obtain ⟨hw, x, hx, hc⟩ := h
    obtain ⟨y, hy, hc'⟩ := comp_assoc hc c
    exact ⟨hw, y, ih hD.2 hx hy, hc'⟩

lemma isDiagram_append {w x : List O} (D E : List (Layer O G)) :
    IsDiagram a b w (D ++ E) x ↔ ∃ w', IsDiagram a b w D w' ∧ IsDiagram a b w' E x := by
  induction D generalizing w with
  | nil => simp [IsDiagram]
  | cons l D ih => simp only [List.cons_append, IsDiagram, ih]; tauto

/-! ### Step 1. One move -/

omit [IsStrict C] in
/-- The value of a box between two words. -/
lemma comp_box (g : G) :
    Comp (one ob (a g)) (Arrow.mk (ar g)) (Arrow.mk (ar g)) ∧
      Comp (Arrow.mk (ar g)) (one ob (b g)) (Arrow.mk (ar g)) :=
  ⟨Comp.id_left (Arrow.mk (ar g)), Comp.id_right (Arrow.mk (ar g))⟩

omit [IsStrict C] in
lemma comp_one (w : List O) : Comp (one (C := C) ob w) (one ob w) (one ob w) :=
  Comp.id_left (one ob w)

/-- Step 1. Both orders have the value `1 ⊗ [g] ⊗ 1 ⊗ [h] ⊗ 1`. -/
lemma one_move (u v w : List O) (g h : G) :
    Comp (layerArrow ob ar ⟨u, g, v ++ a h ++ w⟩) (layerArrow ob ar ⟨u ++ b g ++ v, h, w⟩)
        (one ob u * Arrow.mk (ar g) * one ob v * Arrow.mk (ar h) * one ob w) ∧
      Comp (layerArrow ob ar ⟨u ++ a g ++ v, h, w⟩) (layerArrow ob ar ⟨u, g, v ++ b h ++ w⟩)
        (one ob u * Arrow.mk (ar g) * one ob v * Arrow.mk (ar h) * one ob w) := by
  have first := ((((comp_one (C := C) ob u).mul (comp_box ob ar g).2).mul (comp_one ob v)).mul
    (comp_box ob ar h).1).mul (comp_one ob w)
  have second := ((((comp_one (C := C) ob u).mul (comp_box ob ar g).1).mul (comp_one ob v)).mul
    (comp_box ob ar h).2).mul (comp_one ob w)
  constructor
  · simpa only [layerArrow, one_append, mul_assoc] using first
  · simpa only [layerArrow, one_append, mul_assoc] using second

lemma move_diagram {D E : List (Layer O G)} (m : Move a b D E) (w w' : List O) :
    IsDiagram a b w D w' ↔ IsDiagram a b w E w' := by
  obtain ⟨P, Q, u, v, x, g, h⟩ := m
  rw [isDiagram_append, isDiagram_append]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  simp [IsDiagram, Layer.top, Layer.bot]

lemma move_value {D E : List (Layer O G)} (m : Move a b D E) (w : List O) (r : Arrow C) :
    Value ob ar w D r ↔ Value ob ar w E r := by
  obtain ⟨P, Q, u, v, x, g, h⟩ := m
  induction P generalizing w r with
  | cons l P ih => simp only [List.cons_append, Value, ih]
  | nil =>
    obtain ⟨c, d⟩ := one_move ob ar u v x g h
    simp only [List.nil_append, Value]
    constructor
    · rintro ⟨e, s, ⟨-, t, ht, hs⟩, hr⟩
      obtain ⟨y, hy, hr⟩ := comp_assoc' hs hr
      obtain rfl := hy.unique c
      obtain ⟨z, hz, hr⟩ := comp_assoc d hr
      refine ⟨by simpa [Layer.top] using e, z, ⟨by simp [Layer.top, Layer.bot], t, ?_, hz⟩, hr⟩
      simpa [Layer.bot] using ht
    · rintro ⟨e, s, ⟨-, t, ht, hs⟩, hr⟩
      obtain ⟨y, hy, hr⟩ := comp_assoc' hs hr
      obtain rfl := hy.unique d
      obtain ⟨z, hz, hr⟩ := comp_assoc c hr
      refine ⟨by simpa [Layer.top] using e, z, ⟨by simp [Layer.top, Layer.bot], t, ?_, hz⟩, hr⟩
      simpa [Layer.bot] using ht

/-- cat.monoidal.strings (a). Moves lead from diagrams to diagrams and keep the value. -/
theorem moves_keep_value {D E : List (Layer O G)} (m : Equivalent a b D E) (w w' : List O) :
    (IsDiagram a b w D w' ↔ IsDiagram a b w E w') ∧
      ∀ (h : IsDiagram a b w D w') (k : IsDiagram a b w E w'),
        value ob ar w D w' h = value ob ar w E w' k := by
  have main : (IsDiagram a b w D w' ↔ IsDiagram a b w E w') ∧
      ∀ r : Arrow C, Value ob ar w D r ↔ Value ob ar w E r := by
    induction m with
    | rel D E m => exact ⟨move_diagram m w w', move_value ob ar m w⟩
    | refl D => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | symm D E _ ih => exact ⟨ih.1.symm, fun r => (ih.2 r).symm⟩
    | trans D E F _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun r => (ih.2 r).trans (ih'.2 r)⟩
  refine ⟨main.1, fun h k => (Arrow.mk_inj _ _).1 ?_⟩
  exact ((main.2 _).1 (mk_value ob ar w D w' h)).unique ob ar (mk_value ob ar w E w' k)

/-! ### Step 2. Side by side -/

/-- Add the word `x` on the right in a layer. -/
def Layer.addRight (x : List O) (l : Layer O G) : Layer O G := ⟨l.left, l.box, l.right ++ x⟩
/-- Add the word `x` on the left in a layer. -/
def Layer.addLeft (x : List O) (l : Layer O G) : Layer O G := ⟨x ++ l.left, l.box, l.right⟩

/-- `D` and `E` side by side, the layers of `D` first. -/
def leftFirst (D E : List (Layer O G)) (x w' : List O) : List (Layer O G) :=
  D.map (Layer.addRight x) ++ E.map (Layer.addLeft w')

/-- `D` and `E` side by side, the layers of `E` first. -/
def rightFirst (D E : List (Layer O G)) (w x' : List O) : List (Layer O G) :=
  E.map (Layer.addLeft w) ++ D.map (Layer.addRight x')

lemma isDiagram_right (x : List O) {w w' : List O} {D : List (Layer O G)}
    (h : IsDiagram a b w D w') : IsDiagram a b (w ++ x) (D.map (Layer.addRight x)) (w' ++ x) := by
  induction D generalizing w with
  | nil => exact congrArg (· ++ x) h
  | cons l D ih =>
    refine ⟨by simp [h.1, Layer.top, Layer.addRight], ?_⟩
    simpa [Layer.bot, Layer.addRight] using ih h.2

lemma isDiagram_left (x : List O) {w w' : List O} {D : List (Layer O G)}
    (h : IsDiagram a b w D w') : IsDiagram a b (x ++ w) (D.map (Layer.addLeft x)) (x ++ w') := by
  induction D generalizing w with
  | nil => exact congrArg (x ++ ·) h
  | cons l D ih =>
    refine ⟨by simp [h.1, Layer.top, Layer.addLeft], ?_⟩
    simpa [Layer.bot, Layer.addLeft] using ih h.2

lemma value_right (x : List O) {w : List O} {D : List (Layer O G)} {r : Arrow C}
    (h : Value ob ar w D r) :
    Value ob ar (w ++ x) (D.map (Layer.addRight x)) (r * one ob x) := by
  induction D generalizing w r with
  | nil => obtain rfl : r = _ := h; exact (one_append ob w x).symm
  | cons l D ih =>
    obtain ⟨hw, s, hs, hc⟩ := h
    refine ⟨by simp [hw, Layer.top, Layer.addRight], s * one ob x, ?_, ?_⟩
    · simpa [Layer.bot, Layer.addRight] using ih hs
    · simpa only [layerArrow, Layer.addRight, one_append, mul_assoc] using
        hc.mul (comp_one ob x)

lemma value_left (x : List O) {w : List O} {D : List (Layer O G)} {r : Arrow C}
    (h : Value ob ar w D r) :
    Value ob ar (x ++ w) (D.map (Layer.addLeft x)) (one ob x * r) := by
  induction D generalizing w r with
  | nil => obtain rfl : r = _ := h; exact (one_append ob x w).symm
  | cons l D ih =>
    obtain ⟨hw, s, hs, hc⟩ := h
    refine ⟨by simp [hw, Layer.top, Layer.addLeft], one ob x * s, ?_, ?_⟩
    · simpa [Layer.bot, Layer.addLeft] using ih hs
    · simpa only [layerArrow, Layer.addLeft, one_append, mul_assoc] using
        (comp_one ob x).mul hc

/-- Step 2. The diagram side by side and its value. -/
theorem side_by_side {w w' x x' : List O} {D E : List (Layer O G)}
    (hD : IsDiagram a b w D w') (hE : IsDiagram a b x E x') :
    ∃ h : IsDiagram a b (w ++ x) (leftFirst D E x w') (w' ++ x'),
      value ob ar _ _ _ h = eqToHom (word_append ob w x) ≫
        (value ob ar w D w' hD ⊗ₘ value ob ar x E x' hE) ≫ eqToHom (word_append ob w' x').symm := by
  refine ⟨(isDiagram_append _ _).2 ⟨_, isDiagram_right x hD, isDiagram_left w' hE⟩, ?_⟩
  refine (Arrow.mk_inj _ _).1 ?_
  rw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom, ← mk_mul]
  refine (mk_value ob ar _ _ _ _).unique ob ar ?_
  refine value_append ob ar (isDiagram_right x hD) (value_right ob ar x (mk_value ob ar _ _ _ hD))
    (value_left ob ar w' (mk_value ob ar _ _ _ hE)) ?_
  exact (Comp.id_right (Arrow.mk (value ob ar w D w' hD))).mul
    (Comp.id_left (Arrow.mk (value ob ar x E x' hE)))

/-! ### Step 3. Moving a whole diagram -/

lemma Move.context {D E : List (Layer O G)} (m : Move a b D E) (P Q : List (Layer O G)) :
    Move a b (P ++ D ++ Q) (P ++ E ++ Q) := by
  obtain ⟨P', Q', u, v, w, g, h⟩ := m
  simpa using Move.slide (a := a) (b := b) (P ++ P') (Q' ++ Q) u v w g h

lemma Moves.context {n : ℕ} {D E : List (Layer O G)} (m : Moves a b n D E)
    (P Q : List (Layer O G)) : Moves a b n (P ++ D ++ Q) (P ++ E ++ Q) := by
  induction m with
  | zero => exact .zero _
  | succ _ s ih => exact ih.succ (s.context P Q)

lemma Moves.trans {m n : ℕ} {D E F : List (Layer O G)} (h : Moves a b m D E)
    (k : Moves a b n E F) : Moves a b (m + n) D F := by
  induction k with
  | zero => exact h
  | succ _ s ih => exact (ih h).succ s

lemma Moves.equivalent {n : ℕ} {D E : List (Layer O G)} (m : Moves a b n D E) :
    Equivalent a b D E := by
  induction m with
  | zero => exact .refl _
  | succ _ s ih => exact ih.trans _ _ _ (.rel _ _ s)

/-- One layer of `D` moves below all layers of `E`. -/
lemma pass (l : Layer O G) {x x' : List O} {E : List (Layer O G)} (hE : IsDiagram a b x E x') :
    Moves a b E.length (l.addRight x :: E.map (Layer.addLeft (l.bot b)))
      (E.map (Layer.addLeft (l.top a)) ++ [l.addRight x']) := by
  induction E generalizing x with
  | nil => obtain rfl : x = x' := hE; exact .zero _
  | cons k E ih =>
    have first : Move a b (l.addRight x :: (k :: E).map (Layer.addLeft (l.bot b)))
        (k.addLeft (l.top a) :: l.addRight (k.bot b) :: E.map (Layer.addLeft (l.bot b))) := by
      have := Move.slide (a := a) (b := b) [] (E.map (Layer.addLeft (l.bot b)))
        l.left (l.right ++ k.left) k.right l.box k.box
      simpa [Layer.addRight, Layer.addLeft, Layer.top, Layer.bot, hE.1] using this
    have rest := (ih hE.2).context [k.addLeft (l.top a)] []
    have := (Moves.zero _).succ first |>.trans (by simpa using rest)
    simpa [Nat.add_comm] using this

/-- Step 3. After `m n` moves the layers of `E` come first. -/
theorem exchange {w w' x x' : List O} {D E : List (Layer O G)}
    (hD : IsDiagram a b w D w') (hE : IsDiagram a b x E x') :
    Moves a b (D.length * E.length) (leftFirst D E x w') (rightFirst D E w x') := by
  induction D generalizing w with
  | nil =>
    obtain rfl : w = w' := hD
    simpa [leftFirst, rightFirst] using Moves.zero (a := a) (b := b) (E.map (Layer.addLeft w))
  | cons l D ih =>
    have one := (ih hD.2).context [l.addRight x] []
    have two := (pass l hE).context [] (D.map (Layer.addRight x'))
    have := Moves.trans (E := l.addRight x :: E.map (Layer.addLeft (l.bot b)) ++
      D.map (Layer.addRight x')) (by simpa [leftFirst, rightFirst] using one) (by simpa using two)
    simpa [leftFirst, rightFirst, hD.1, Nat.succ_mul] using this

/-- cat.monoidal.strings.proof. Parts (a) and (b) for a strict monoidal category. -/
theorem strings :
    (∀ (D E : List (Layer O G)) (w w' : List O), Equivalent a b D E →
      ∀ h : IsDiagram a b w D w', ∃ k : IsDiagram a b w E w',
        value ob ar w D w' h = value ob ar w E w' k) ∧
    (∀ (D E : List (Layer O G)) (w w' x x' : List O)
      (hD : IsDiagram a b w D w') (hE : IsDiagram a b x E x'),
      (∃ h : IsDiagram a b (w ++ x) (leftFirst D E x w') (w' ++ x'),
        value ob ar _ _ _ h = eqToHom (word_append ob w x) ≫
          (value ob ar w D w' hD ⊗ₘ value ob ar x E x' hE) ≫
            eqToHom (word_append ob w' x').symm) ∧
      IsDiagram a b (w ++ x) (rightFirst D E w x') (w' ++ x') ∧
      Equivalent a b (leftFirst D E x w') (rightFirst D E w x')) := by
  refine ⟨fun D E w w' m h => ?_, fun D E w w' x x' hD hE => ?_⟩
  · have := moves_keep_value ob ar m w w'
    exact ⟨this.1.1 h, this.2 _ _⟩
  · exact ⟨side_by_side ob ar hD hE,
      (isDiagram_append _ _).2 ⟨_, isDiagram_left w hE, isDiagram_right x' hD⟩,
      (exchange hD hE).equivalent⟩

end Arche.Lessons.Monoidal.Strings
