import Arche.Lessons.Category.EqualiserExamples
import Arche.Lessons.Category.FamiliarLimits

/-!
Finite and small limits from products and equalisers (issue 514). In Lean, `f ≫ g` is the prose `g ∘ f`.
Diagrams, cones and limits are those of `Universal`. The edges of a shape are collected in one type
`Edge J`, so a product over the edges has one factor for each edge. Mathlib's limits, and its theorems
that build limits from products and equalisers, are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FiniteLimits

open CategoryTheory Arche.Lessons.Category.Universal FamiliarLimits
open Equalisers (HasEqualisers)
open FiniteProducts (HasBinaryProducts HasFiniteProducts)
open FamilyProducts (HasSmallProducts)

universe v u w t s

/-- All edges of a shape together, each with its two ends. -/
abbrev Edge (J : Type w) [Quiver.{t} J] : Type (max w t) := Σ i j : J, (i ⟶ j)

section
variable {C : Type u} [Category.{v} C]

/-- The diagram has a limit. -/
def HasLimit {J : Type w} [Quiver.{t} J] (D : Diagram J C) : Prop :=
  ∃ (L : C) (l : ∀ j, L ⟶ D.obj j), Limit D l

/-! ### cat.complete.equaliser-of-products -/

section Construction
variable {J : Type w} [Quiver.{t} J] (D : Diagram J C) {P Q : C} {p : ∀ j, P ⟶ D.obj j}
  {q : ∀ e : Edge J, Q ⟶ D.obj e.2.1}

/-- The arrow `x` reads off the coordinate at the end of each edge. -/
def Reads (p : ∀ j, P ⟶ D.obj j) (q : ∀ e : Edge J, Q ⟶ D.obj e.2.1) (x : P ⟶ Q) : Prop :=
  ∀ e, x ≫ q e = p e.2.1

/-- The arrow `y` sends the coordinate at the beginning along each edge. -/
def Sends (p : ∀ j, P ⟶ D.obj j) (q : ∀ e : Edge J, Q ⟶ D.obj e.2.1) (y : P ⟶ Q) : Prop :=
  ∀ e, y ≫ q e = p e.1 ≫ D.map e.2.2

/-- cat.complete.equaliser-of-products.proof step 1 (arrows). -/
theorem twoArrows (p : ∀ j, P ⟶ D.obj j) (hQ : FamilyProduct q) :
    (∃! x : P ⟶ Q, Reads D p q x) ∧ ∃! y : P ⟶ Q, Sends D p q y :=
  ⟨hQ P fun e => p e.2.1, hQ P fun e => p e.1 ≫ D.map e.2.2⟩

/-- cat.complete.equaliser-of-products.proof step 2. All equations of a cone in one. -/
theorem oneEquation (hQ : FamilyProduct q) {x y : P ⟶ Q} (hx : Reads D p q x) (hy : Sends D p q y)
    {S : C} (s : S ⟶ P) : Cone D (fun j => s ≫ p j) ↔ s ≫ x = s ≫ y := by
  have ends (e : Edge J) : (s ≫ x) ≫ q e = s ≫ p e.2.1 := by rw [Category.assoc, hx]
  have starts (e : Edge J) : (s ≫ y) ≫ q e = (s ≫ p e.1) ≫ D.map e.2.2 := by
    rw [Category.assoc, hy, Category.assoc]
  -- Two arrows into the product `Q` are equal when they agree after every projection.
  have test : s ≫ x = s ≫ y ↔ ∀ e, (s ≫ x) ≫ q e = (s ≫ y) ≫ q e :=
    ⟨fun h e => by rw [h], fun h => (hQ S _).unique h fun _ => rfl⟩
  rw [test]
  constructor
  · intro cone e
    rw [ends, starts]
    exact (cone e.2.2).symm
  · intro h i j e
    have := h ⟨i, j, e⟩
    rw [ends, starts] at this
    exact this.symm

/-- cat.complete.equaliser-of-products.proof steps 3 to 5. -/
theorem limitOfEqualiser (hP : FamilyProduct p) (hQ : FamilyProduct q) {x y : P ⟶ Q}
    (hx : Reads D p q x) (hy : Sends D p q y) {L : C} {e : L ⟶ P} (he : Equaliser e x y) :
    Limit D fun j => e ≫ p j := by
  -- Step 3. The legs of `L` form a cone.
  refine ⟨(oneEquation D hQ hx hy e).mpr he.fork, fun S c hc => ?_⟩
  -- Step 4. Every cone factors.
  obtain ⟨s, hs, onlyP⟩ := hP S c
  have cone : Cone D fun j => s ≫ p j := fun {i j} k => by
    change (s ≫ p i) ≫ D.map k = s ≫ p j
    rw [hs, hs]
    exact hc k
  obtain ⟨h, hh, onlyE⟩ := he.mediate S s ((oneEquation D hQ hx hy s).mp cone)
  refine ⟨h, fun j => ?_, fun h' hh' => ?_⟩
  · calc
      h ≫ e ≫ p j = (h ≫ e) ≫ p j := (Category.assoc _ _ _).symm
      _ = s ≫ p j := by rw [hh]
      _ = c j := hs j
  · -- Step 5. In only one way.
    have same : h' ≫ e = s := onlyP _ fun j => (Category.assoc _ _ _).trans (hh' j)
    exact onlyE h' same

omit D in
/-- A product without factors is terminal. -/
theorem noFactor {I : Type s} [IsEmpty I] {X : I → C} {R : C} {r : ∀ i, R ⟶ X i}
    (h : FamilyProduct r) : Terminal R := fun S => by
  obtain ⟨f, _, only⟩ := h S fun i => isEmptyElim i
  exact ⟨f, fun g => only g fun i => isEmptyElim i⟩

/-- cat.complete.equaliser-of-products, clauses 1 to 3 and the small cases. -/
theorem equaliserOfProducts (hP : FamilyProduct p) (hQ : FamilyProduct q) :
    ((∃! x : P ⟶ Q, Reads D p q x) ∧ ∃! y : P ⟶ Q, Sends D p q y) ∧
    (∀ {x y : P ⟶ Q}, Reads D p q x → Sends D p q y →
      (∀ {S : C} (s : S ⟶ P), Cone D (fun j => s ≫ p j) ↔ s ≫ x = s ≫ y) ∧
      (∀ {L : C} (e : L ⟶ P), Equaliser e x y → Limit D fun j => e ≫ p j) ∧
      ((∀ i j : J, IsEmpty (i ⟶ j)) → Terminal Q ∧ x = y ∧ Equaliser (𝟙 P) x y)) ∧
    (IsEmpty J → Terminal P ∧ Terminal Q) := by
  refine ⟨twoArrows D p hQ, fun {x y} hx hy => ⟨oneEquation D hQ hx hy,
    fun e he => limitOfEqualiser D hP hQ hx hy he, fun none => ?_⟩, fun none => ?_⟩
  · have : IsEmpty (Edge J) := ⟨fun e => (none e.1 e.2.1).false e.2.2⟩
    have same : x = y := TerminalObjects.sameInto (noFactor hQ) x y
    exact ⟨noFactor hQ, same, Equalisers.identityOfEqual same⟩
  · have : IsEmpty (Edge J) := ⟨fun e => none.false e.1⟩
    exact ⟨noFactor hP, noFactor hQ⟩

/-- A diagram has a limit as soon as the two products and the equaliser exist. -/
theorem hasLimit (hP : ∃ (P : C) (p : ∀ j, P ⟶ D.obj j), FamilyProduct p)
    (hQ : ∃ (Q : C) (q : ∀ e : Edge J, Q ⟶ D.obj e.2.1), FamilyProduct q) (all : HasEqualisers C) :
    HasLimit D := by
  obtain ⟨P, p, hP⟩ := hP
  obtain ⟨Q, q, hQ⟩ := hQ
  obtain ⟨⟨x, hx, _⟩, ⟨y, hy, _⟩⟩ := twoArrows D p hQ
  obtain ⟨L, e, he⟩ := all P Q x y
  exact ⟨L, _, limitOfEqualiser D hP hQ hx hy he⟩

end Construction

/-! ### A corner as a diagram -/

/-- The three indices of a corner. -/
inductive Cor
  | left
  | right
  | corner

/-- Its two edges. -/
inductive CorEdge : Cor → Cor → Type
  | f : CorEdge .left .corner
  | g : CorEdge .right .corner

instance : Quiver.{0} Cor := ⟨CorEdge⟩

/-- A corner as a diagram. -/
def cor {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Diagram Cor C where
  obj | .left => X | .right => Y | .corner => Z
  map | .f => f | .g => g

/-- Three arrows as the legs of a cone over a corner. -/
def corLegs {X Y Z S : C} (f : X ⟶ Z) (g : Y ⟶ Z) (a : S ⟶ X) (b : S ⟶ Y) (c : S ⟶ Z) :
    ∀ j, S ⟶ (cor f g).obj j
  | .left => a
  | .right => b
  | .corner => c

theorem corCone {X Y Z S : C} (f : X ⟶ Z) (g : Y ⟶ Z) (a : ∀ j, S ⟶ (cor f g).obj j) :
    Cone (cor f g) a ↔
      (a .left : S ⟶ X) ≫ f = a .corner ∧ (a .right : S ⟶ Y) ≫ g = a .corner := by
  constructor
  · exact fun h => ⟨h CorEdge.f, h CorEdge.g⟩
  · rintro ⟨hf, hg⟩ i j (_ | _)
    · exact hf
    · exact hg

/-- cat.pullback.two-forms, clause 3, for the corner as a diagram. The leg to the corner is forced. -/
theorem corLimit {X Y Z L : C} (f : X ⟶ Z) (g : Y ⟶ Z) {l : ∀ j, L ⟶ (cor f g).obj j}
    (h : Limit (cor f g) l) : Pullback f g (l .left : L ⟶ X) (l .right : L ⟶ Y) := by
  have legs := (corCone f g l).mp h.cone
  refine ⟨legs.1.trans legs.2.symm, fun T a b same => ?_⟩
  obtain ⟨z, hz, only⟩ := h.mediate T (corLegs f g a b (a ≫ f))
    ((corCone f g _).mpr ⟨rfl, same.symm⟩)
  refine ⟨z, ⟨hz .left, hz .right⟩, fun z' hz' => only z' fun
    | .left => hz'.1 | .right => hz'.2 | .corner => ?_⟩
  change z' ≫ (l .corner : L ⟶ Z) = a ≫ f
  rw [← legs.1, ← hz'.1]
  exact (Category.assoc z' (l .left : L ⟶ X) f).symm

/-! ### cat.complete.corner-of-three -/

/-- The targets of the two edges of a corner, as a family over its edges. -/
theorem corTargets {X Y Z Q : C} (f : X ⟶ Z) (g : Y ⟶ Z) {q₁ q₂ : Q ⟶ Z} (hQ : Product q₁ q₂) :
    ∃ q : ∀ e : Edge Cor, Q ⟶ (cor f g).obj e.2.1,
      q ⟨_, _, CorEdge.f⟩ = q₁ ∧ q ⟨_, _, CorEdge.g⟩ = q₂ ∧ FamilyProduct q := by
  refine ⟨fun | ⟨_, _, .f⟩ => q₁ | ⟨_, _, .g⟩ => q₂, rfl, rfl, fun S a => ?_⟩
  obtain ⟨z, hz, only⟩ := hQ S (a ⟨_, _, CorEdge.f⟩) (a ⟨_, _, CorEdge.g⟩)
  refine ⟨z, ?_, fun z' hz' => only z' ⟨hz' ⟨_, _, CorEdge.f⟩, hz' ⟨_, _, CorEdge.g⟩⟩⟩
  rintro ⟨_, _, _ | _⟩
  · exact hz.1
  · exact hz.2

/-- cat.complete.corner-of-three.proof. -/
theorem cornerOfThree {X Y Z P Q E : C} (f : X ⟶ Z) (g : Y ⟶ Z) {x : P ⟶ X} {y : P ⟶ Y} {z : P ⟶ Z}
    (hP : FiniteProducts.Triple x y z) {q₁ q₂ : Q ⟶ Z} (hQ : Product q₁ q₂) {r s : P ⟶ Q}
    (r₁ : r ≫ q₁ = z) (r₂ : r ≫ q₂ = z) (s₁ : s ≫ q₁ = x ≫ f) (s₂ : s ≫ q₂ = y ≫ g) {e : E ⟶ P}
    (he : Equaliser e r s) : Pullback f g (e ≫ x) (e ≫ y) := by
  -- Step 1. The corner as a diagram, with the two products.
  have hP' : FamilyProduct (X := (cor f g).obj) (corLegs f g x y z) := by
    intro S a
    obtain ⟨u, hu, only⟩ := (FiniteProducts.triple_iff x y z).mp hP S (a .left) (a .right) (a .corner)
    exact ⟨u, fun | .left => hu.1 | .right => hu.2.1 | .corner => hu.2.2,
      fun u' hu' => only u' ⟨hu' .left, hu' .right, hu' .corner⟩⟩
  obtain ⟨q, qf, qg, hQ'⟩ := corTargets f g hQ
  -- Step 2. The two arrows.
  have reads : Reads (cor f g) (corLegs f g x y z) q r := by
    rintro ⟨_, _, _ | _⟩
    · exact (congrArg (r ≫ ·) qf).trans r₁
    · exact (congrArg (r ≫ ·) qg).trans r₂
  have sends : Sends (cor f g) (corLegs f g x y z) q s := by
    rintro ⟨_, _, _ | _⟩
    · exact (congrArg (s ≫ ·) qf).trans s₁
    · exact (congrArg (s ≫ ·) qg).trans s₂
  -- Step 3. The limit, without its leg to the corner.
  exact corLimit f g (limitOfEqualiser (cor f g) hP' hQ' reads sends he)

/-! ### cat.complete.finitely-complete -/

/-- cat.complete.finitely-complete. Every diagram with finitely many indices and, in all, finitely many
edges has a limit. The indices and the edges are taken from any two universes. -/
def FinitelyComplete (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type w) [Quiver.{t} J] [Finite J] [Finite (Edge J)] (D : Diagram J C), HasLimit D

/-- Every corner has a pullback. -/
def HasPullbacks (C : Type u) [Category.{v} C] : Prop :=
  ∀ (X Y Z : C) (f : X ⟶ Z) (g : Y ⟶ Z), ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), Pullback f g p q

/-- cat.complete.finitely-complete. All exponentials. -/
def HasExponentials (C : Type u) [Category.{v} C] : Prop :=
  ∀ B K : C, ∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev

/-- The usual notion. -/
def CartesianClosed (C : Type u) [Category.{v} C] : Prop := HasFiniteProducts C ∧ HasExponentials C

/-- cat.complete.finitely-complete, the second definition. -/
def ProperlyCartesianClosed (C : Type u) [Category.{v} C] : Prop :=
  FinitelyComplete.{v, u, w, t} C ∧ HasExponentials C

/-! ### Small shapes in any universe -/

/-- The edges of a shape of the lowest universe, copied to the universe `t`. The indices are copied to
the universe `w`. -/
@[reducible] def raised (J : Type) [Quiver.{0} J] : Quiver.{t} (ULift.{w} J) :=
  ⟨fun i j => ULift.{t} (i.down ⟶ j.down)⟩

/-- A finitely complete category has limits of the finite shapes of the lowest universe. The shapes in
the definition may lie in any universes, so the shape is copied first. -/
theorem lowest {J : Type} [Quiver.{0} J] [Finite J] [Finite (Edge J)]
    (h : ∀ (K : Type w) [Quiver.{t} K] [Finite K] [Finite (Edge K)] (D : Diagram K C), HasLimit D)
    (D : Diagram J C) : HasLimit D := by
  let _ : Quiver.{t} (ULift.{w} J) := raised J
  have : Finite (Edge (ULift.{w} J)) := by
    refine Finite.of_injective
      (fun e : Edge (ULift.{w} J) => (⟨e.1.down, e.2.1.down, e.2.2.down⟩ : Edge J)) ?_
    rintro ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ h
    cases h
    rfl
  let D' : Diagram (ULift.{w} J) C :=
    ⟨fun j => D.obj j.down, fun {i j} (e : ULift.{t} (i.down ⟶ j.down)) => D.map e.down⟩
  obtain ⟨L, l, hl⟩ := h (ULift.{w} J) D'
  refine ⟨L, fun j => l ⟨j⟩, fun {i j} e => ?_, fun S a ha => ?_⟩
  · exact hl.cone (i := ⟨i⟩) (j := ⟨j⟩) ⟨e⟩
  · obtain ⟨z, hz, only⟩ := hl.mediate S (fun j => a j.down) fun e => ha e.down
    exact ⟨z, fun j => hz ⟨j⟩, fun z' hz' => only z' fun j => hz' j.down⟩

instance : Finite Two := Finite.of_surjective (fun b : Bool => if b then .fst else .snd)
  fun | .fst => ⟨true, rfl⟩ | .snd => ⟨false, rfl⟩
instance : Finite Par := Finite.of_surjective (fun b : Bool => if b then .source else .target)
  fun | .source => ⟨true, rfl⟩ | .target => ⟨false, rfl⟩
instance : Finite Cor :=
  Finite.of_surjective (fun | 0 => .left | 1 => .right | 2 => .corner : Fin 3 → Cor)
    fun | .left => ⟨0, rfl⟩ | .right => ⟨1, rfl⟩ | .corner => ⟨2, rfl⟩
instance : IsEmpty (Edge Two) := ⟨fun e => isEmptyElim e.2.2⟩
instance : Finite (Edge Par) :=
  Finite.of_surjective (fun b : Bool => if b then ⟨_, _, ParEdge.f⟩ else ⟨_, _, ParEdge.g⟩)
    fun | ⟨_, _, .f⟩ => ⟨true, rfl⟩ | ⟨_, _, .g⟩ => ⟨false, rfl⟩
instance : Finite (Edge Cor) :=
  Finite.of_surjective (fun b : Bool => if b then ⟨_, _, CorEdge.f⟩ else ⟨_, _, CorEdge.g⟩)
    fun | ⟨_, _, .f⟩ => ⟨true, rfl⟩ | ⟨_, _, .g⟩ => ⟨false, rfl⟩

/-- The empty diagram. -/
def emptyDiagram (C : Type u) [Category.{v} C] : Diagram (Points Empty) C := family fun j => nomatch j

instance : IsEmpty (Points Empty) := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty (Edge (Points Empty)) := ⟨fun e => isEmptyElim e.1⟩

/-- The four small instances of a finite limit. -/
theorem smallShapes (h : FinitelyComplete.{v, u, w, t} C) :
    (∃ T : C, Terminal T) ∧ HasBinaryProducts C ∧ HasEqualisers C ∧ HasPullbacks C := by
  refine ⟨?_, fun X Y => ?_, fun X Y f g => ?_, fun X Y Z f g => ?_⟩
  · obtain ⟨L, l, hl⟩ := lowest h (emptyDiagram C)
    exact ⟨L, ((noIndex _).2.2 l).mp hl⟩
  · obtain ⟨L, l, hl⟩ := lowest h (two X Y)
    refine ⟨L, l .fst, l .snd, (twoObjects _ _).1.mp ?_⟩
    convert hl using 1
    funext j
    cases j <;> rfl
  · obtain ⟨L, l, hl⟩ := lowest h (par f g)
    have legs := (parCone f g l).mp hl.cone
    refine ⟨L, l .source, (parallelPair f g _).2.mp ((parallelPair f g _).1.mp ?_)⟩
    convert hl using 1
    funext j
    cases j
    · rfl
    · exact legs.1
  · obtain ⟨L, l, hl⟩ := lowest h (cor f g)
    exact ⟨L, _, _, corLimit f g hl⟩

/-! ### cat.complete.finite-limits -/

/-- A finite family is, up to the names of its indices, a list `X₁, …, Xₙ`. -/
theorem finiteFamily (products : HasFiniteProducts C) {I : Type s} [Finite I] (X : I → C) :
    ∃ (P : C) (p : ∀ i, P ⟶ X i), FamilyProduct p := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨P, p, hp⟩ := products n fun i => X (e.symm i)
  exact ⟨P, FamilyProducts.reindex e hp⟩

/-- cat.complete.finite-limits.proof step 1 (build). -/
theorem finiteFromTwo (terminal : ∃ T : C, Terminal T) (binary : HasBinaryProducts C)
    (all : HasEqualisers C) : FinitelyComplete.{v, u, w, t} C := by
  -- All finite products.
  have products : HasFiniteProducts C := FiniteProducts.finiteProducts.{v, u, 0}.2.2.2.mpr
    ⟨terminal, binary⟩
  intro J _ _ _ D
  exact hasLimit D (finiteFamily products _) (finiteFamily products _) all

/-- cat.pullback-laws.over-terminal, clause 1. A pullback over a terminal object is a product. -/
theorem productOverTerminal {T X Y P : C} (h : Terminal T) {f : X ⟶ T} {g : Y ⟶ T} {p : P ⟶ X}
    {q : P ⟶ Y} (hP : Pullback f g p q) : Product p q :=
  fun S a b => hP.mediate S a b (TerminalObjects.sameInto h _ _)

/-- cat.pullback-laws.equalisers, clause 1. A pullback of `⟨f, g⟩` and the diagonal arrow gives an
equaliser. -/
theorem equaliserFromPullback {X Y Q E : C} {f g : X ⟶ Y} {q₁ q₂ : Q ⟶ Y} (hQ : Product q₁ q₂)
    {pair : X ⟶ Q} (p₁ : pair ≫ q₁ = f) (p₂ : pair ≫ q₂ = g) {diagonal : Y ⟶ Q}
    (d₁ : diagonal ≫ q₁ = 𝟙 Y) (d₂ : diagonal ≫ q₂ = 𝟙 Y) {e : E ⟶ X} {q : E ⟶ Y}
    (h : Pullback pair diagonal e q) : Equaliser e f g := by
  have first : e ≫ f = q := by
    rw [← p₁, ← Category.assoc, h.comm, Category.assoc, d₁, Category.comp_id]
  have second : e ≫ g = q := by
    rw [← p₂, ← Category.assoc, h.comm, Category.assoc, d₂, Category.comp_id]
  refine ⟨first.trans second.symm, fun S k hk => ?_⟩
  have square : k ≫ pair = (k ≫ f) ≫ diagonal := by
    refine (hQ S (k ≫ f) (k ≫ f)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, p₁]
    · rw [Category.assoc, p₂, hk]
    · rw [Category.assoc, d₁, Category.comp_id]
    · rw [Category.assoc, d₂, Category.comp_id]
  obtain ⟨z, hz, only⟩ := h.mediate S k (k ≫ f) square
  refine ⟨z, hz.1, fun z' hz' => only z' ⟨hz', ?_⟩⟩
  rw [← first, ← Category.assoc, hz']

/-- cat.complete.finite-limits.proof step 3 (short). -/
theorem twoFromThree (terminal : ∃ T : C, Terminal T) (all : HasPullbacks C) :
    HasBinaryProducts C ∧ HasEqualisers C := by
  obtain ⟨T, hT⟩ := terminal
  have products : HasBinaryProducts C := fun X Y => by
    obtain ⟨f, _⟩ := hT X
    obtain ⟨g, _⟩ := hT Y
    obtain ⟨P, p, q, h⟩ := all X Y T f g
    exact ⟨P, p, q, productOverTerminal hT h⟩
  refine ⟨products, fun X Y f g => ?_⟩
  obtain ⟨Q, q₁, q₂, hQ⟩ := products Y Y
  obtain ⟨pair, hp, _⟩ := hQ X f g
  obtain ⟨diagonal, hd, _⟩ := hQ Y (𝟙 Y) (𝟙 Y)
  obtain ⟨E, e, q, h⟩ := all X Y Q pair diagonal
  exact ⟨E, e, equaliserFromPullback hQ hp.1 hp.2 hd.1 hd.2 h⟩

/-- cat.complete.finite-limits.proof, the three clauses. The finite shapes lie in any universes. -/
theorem finiteLimits (C : Type u) [Category.{v} C] :
    (FinitelyComplete.{v, u, w, t} C ↔
      (∃ T : C, Terminal T) ∧ HasBinaryProducts C ∧ HasEqualisers C) ∧
    (FinitelyComplete.{v, u, w, t} C ↔ (∃ T : C, Terminal T) ∧ HasPullbacks C) := by
  -- Steps 1 to 3, as a circle.
  have one : (∃ T : C, Terminal T) ∧ HasBinaryProducts C ∧ HasEqualisers C →
      FinitelyComplete.{v, u, w, t} C := fun h => finiteFromTwo h.1 h.2.1 h.2.2
  have two (h : FinitelyComplete.{v, u, w, t} C) : (∃ T : C, Terminal T) ∧ HasPullbacks C :=
    ⟨(smallShapes h).1, (smallShapes h).2.2.2⟩
  have three : (∃ T : C, Terminal T) ∧ HasPullbacks C →
      (∃ T : C, Terminal T) ∧ HasBinaryProducts C ∧ HasEqualisers C :=
    fun h => ⟨h.1, twoFromThree h.1 h.2⟩
  exact ⟨⟨fun h => three (two h), one⟩, two, fun h => one (three h)⟩

/-! ### cat.complete.small-limits -/

/-- cat.complete.complete. Every diagram whose indices and whose edges together are in bijection with
types of the universe `s` has a limit. -/
def Complete (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type w) [Quiver.{t} J] [Small.{s} J] [Small.{s} (Edge J)] (D : Diagram J C), HasLimit D

/-- cat.complete.small-limits.proof step 1 (enough). -/
theorem smallFromProducts (products : ∀ (I : Type s) (X : I → C),
    ∃ (P : C) (p : ∀ i, P ⟶ X i), FamilyProduct p) (all : HasEqualisers C) :
    Complete.{v, u, w, t, s} C := by
  intro J _ _ _ D
  exact hasLimit D (FamilyProducts.hasSmallProducts_of products J _)
    (FamilyProducts.hasSmallProducts_of products (Edge J) _) all

/-- cat.complete.small-limits.proof step 2 (needed). -/
theorem productsFromSmall (h : Complete.{v, u, s, t, s} C) :
    (∀ (I : Type s) (X : I → C), ∃ (P : C) (p : ∀ i, P ⟶ X i), FamilyProduct p) ∧
      HasEqualisers C := by
  constructor
  · intro I X
    let _ : Quiver.{t} I := ⟨fun _ _ => PEmpty⟩
    let D : Diagram I C := ⟨X, fun e => e.elim⟩
    have none (i j : I) : IsEmpty (i ⟶ j) := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (Edge I) := ⟨fun e => isEmptyElim e.2.2⟩
    obtain ⟨L, l, hl⟩ := h I D
    exact ⟨L, l, ((noEdge D).2 l).mp hl⟩
  · exact (smallShapes fun J _ _ _ D => h J D).2.2.1

/-- cat.complete.small-limits.proof. The first conjunct is for diagrams with indices and edges in the
universe itself. By the second it does not matter from which universes small shapes are taken. -/
theorem smallLimits (C : Type u) [Category.{v} C] :
    (Complete.{v, u, s, s, s} C ↔
      (∀ (I : Type s) (X : I → C), ∃ (P : C) (p : ∀ i, P ⟶ X i), FamilyProduct p) ∧
        HasEqualisers C) ∧
    (Complete.{v, u, s, s, s} C → Complete.{v, u, w, t, s} C ∧ HasSmallProducts.{v, u, s, w} C ∧
      FinitelyComplete.{v, u, w, t} C) := by
  refine ⟨⟨productsFromSmall, fun h => smallFromProducts h.1 h.2⟩, fun h => ?_⟩
  obtain ⟨products, all⟩ := productsFromSmall h
  have every : Complete.{v, u, w, t, s} C := smallFromProducts products all
  exact ⟨every, FamilyProducts.hasSmallProducts_of products, fun J _ _ _ D => every J D⟩

end

/-! ### Examples -/

/-- cat.complete.finitely-complete, the remarks. Finite products are finite limits, so a properly
Cartesian closed category is Cartesian closed. The natural numbers, a group with two different elements
and the category without objects are not finitely complete. Two indices do not make a shape finite. -/
theorem finitelyComplete :
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete.{v, u, w, t} C →
      (∃ T : C, Terminal T) ∧ HasBinaryProducts C ∧ HasEqualisers C ∧ HasPullbacks C) ∧
    (∀ {C : Type u} [Category.{v} C], ProperlyCartesianClosed.{v, u, w, t} C → CartesianClosed C) ∧
    ¬ FinitelyComplete.{0, 0, w, t} ℕ ∧
    (∀ (P : Type u) [Unique P] (G : Type v) [Group G], (∃ g : G, g ≠ 1) →
      ¬ @FinitelyComplete.{v, u, w, t} P (OneObject.oneObject P G).toCategory) ∧
    (∀ (C : Type u) [Category.{v} C], IsEmpty C → ¬ FinitelyComplete.{v, u, w, t} C) ∧
    ∃ q : Quiver.{0} Bool, Finite Bool ∧ ¬ Finite (@Edge Bool q) := by
  refine ⟨fun h => smallShapes h, fun {C} _ h => ⟨?_, h.2⟩, fun h => ?_, ?_, ?_, ?_⟩
  · have small := smallShapes h.1
    exact FiniteProducts.finiteProducts.{v, u, 0}.2.2.2.mpr ⟨small.1, small.2.1⟩
  · exact FiniteProducts.naturalNumbers.2.2.1 (smallShapes h).1
  · rintro P _ G _ ⟨g, hg⟩ h
    let _ := (OneObject.oneObject P G).toCategory
    exact hg ((Equalisers.group P G).2.2.mp (smallShapes h).2.2.1 g)
  · rintro C _ none h
    obtain ⟨T, _⟩ := (smallShapes h).1
    exact none.false T
  · let q : Quiver.{0} Bool := ⟨fun _ _ => ℕ⟩
    refine ⟨q, inferInstance, fun h => ?_⟩
    exact not_injective_infinite_finite (fun n : ℕ => (⟨true, false, n⟩ : Edge Bool))
      fun m n e => by cases e; rfl

/-! #### No condition can be dropped -/

/-- The partial order with `a, b ≤ m` and no relation between `a` and `b`. -/
inductive Vee
  | a
  | b
  | m

instance : PartialOrder Vee where
  le x y := x = y ∨ y = .m
  le_refl _ := .inl rfl
  le_trans x y z := by
    rintro (rfl | rfl) (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inr rfl
  le_antisymm x y := by
    rintro (rfl | rfl) (h | h)
    · rfl
    · rfl
    · exact h.symm
    · exact h

/-- A nonempty set. -/
structure Filled : Type (u + 1) where
  carrier : Type u
  nonempty : Nonempty carrier

/-- Nonempty sets with all functions between them. -/
instance : Category.{u} Filled.{u} where
  Hom A B := A.carrier → B.carrier
  id _ := fun x => x
  comp f g := fun x => g (f x)

/-- cat.complete.finite-limits, the three examples. In each, one condition of clause 2 fails and the
other two hold. -/
theorem noneCanBeDropped :
    ((¬ ∃ T : ℕ, Terminal T) ∧ HasBinaryProducts ℕ ∧ HasEqualisers ℕ) ∧
    ((∃ T : Vee, Terminal T) ∧ HasEqualisers Vee ∧
      ¬ ∃ (P : Vee) (p : P ⟶ .a) (q : P ⟶ .b), Product p q) ∧
    ((∃ T : Filled.{u}, Terminal T) ∧ HasBinaryProducts Filled.{u} ∧
      ¬ HasEqualisers Filled.{u}) := by
  have thin (P : Type) [Preorder P] : HasEqualisers P :=
    (Equalisers.thin fun _ _ _ _ => Subsingleton.elim _ _).1
  refine ⟨⟨FiniteProducts.naturalNumbers.2.2.1, FiniteProducts.naturalNumbers.2.1, thin ℕ⟩,
    ⟨⟨.m, (TerminalObjects.terminal_iff _).mpr fun _ => .inr rfl⟩, thin Vee, ?_⟩, ?_, ?_, ?_⟩
  · -- `a` and `b` have no common lower bound.
    rintro ⟨P, p, q, _⟩
    rcases leOfHom p with rfl | h
    · rcases leOfHom q with h | h <;> cases h
    · cases h
  · exact ⟨⟨PUnit, ⟨.unit⟩⟩, fun _ => ⟨fun _ => .unit, fun _ => rfl⟩⟩
  · intro X Y
    exact ⟨⟨X.carrier × Y.carrier, ⟨X.nonempty.some, Y.nonempty.some⟩⟩, Prod.fst, Prod.snd,
      fun S a b => ⟨fun s => (a s, b s), ⟨rfl, rfl⟩, fun u hu => by rw [← hu.1, ← hu.2]; rfl⟩⟩
  · -- No function from a nonempty set makes the two functions agree.
    intro all
    obtain ⟨E, e, he⟩ := all ⟨PUnit, ⟨.unit⟩⟩ ⟨ULift Bool, ⟨⟨true⟩⟩⟩ (fun _ => ⟨false⟩) fun _ => ⟨true⟩
    have agree := congrArg ULift.down (congrFun he.fork E.nonempty.some)
    exact Bool.noConfusion agree

/-! ### cat.complete.free-coordinate -/

/-- The product of the three sets `{⋆}`, `{⋆}` and `{0, 1}`. -/
abbrev Box : Type u := PUnit.{u+1} × PUnit.{u+1} × ULift.{u} Bool

/-- The constant function with the value 0, used for both arrows of the corner. -/
def zero : PUnit.{u+1} ⟶ ULift.{u} Bool := ↾(fun _ => ⟨false⟩)

def boxX : Box.{u} ⟶ PUnit.{u+1} := ↾(fun t => t.1)
def boxY : Box.{u} ⟶ PUnit.{u+1} := ↾(fun t => t.2.1)
def boxZ : Box.{u} ⟶ ULift.{u} Bool := ↾(fun t => t.2.2)

/-- The inclusion of the one triple whose third coordinate is the common value. -/
def point : PUnit.{u+1} ⟶ Box.{u} := ↾(fun _ => (.unit, .unit, ⟨false⟩))

theorem boxProduct : FiniteProducts.Triple boxX.{u} boxY boxZ :=
  (FiniteProducts.triple_iff _ _ _).mpr fun S a b c =>
    ⟨↾(fun s => (a s, b s, c s)), ⟨rfl, rfl, rfl⟩, fun u hu => by
      ext s
      exact congrArg ULift.down (types_congr_hom hu.2.2 s)⟩

/-- cat.complete.free-coordinate.witness, steps 1 and 2 and the comparison. -/
theorem freeCoordinate :
    FiniteProducts.Triple boxX.{u} boxY boxZ ∧
    Equaliser (𝟙 Box.{u}) (boxX ≫ zero) (boxY ≫ zero) ∧
    ¬ Pullback zero.{u} zero (𝟙 Box ≫ boxX) (𝟙 Box ≫ boxY) ∧
    (∀ {Q : Type u} {q₁ q₂ : Q ⟶ ULift.{u} Bool}, Product q₁ q₂ → ∀ r s : Box ⟶ Q,
      r ≫ q₁ = boxZ → r ≫ q₂ = boxZ → s ≫ q₁ = boxX ≫ zero → s ≫ q₂ = boxY ≫ zero →
      Equaliser point r s) ∧
    Pullback zero.{u} zero (point ≫ boxX) (point ≫ boxY) := by
  have compare {Q : Type u} {q₁ q₂ : Q ⟶ ULift.{u} Bool} (hQ : Product q₁ q₂) (r s : Box.{u} ⟶ Q)
      (r₁ : r ≫ q₁ = boxZ) (r₂ : r ≫ q₂ = boxZ) (s₁ : s ≫ q₁ = boxX ≫ zero)
      (s₂ : s ≫ q₂ = boxY ≫ zero) : Equaliser point r s := by
    refine ⟨(hQ PUnit (point ≫ boxZ) (point ≫ boxZ)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩, fun S k hk => ?_⟩
    · rw [Category.assoc, r₁]
    · rw [Category.assoc, r₂]
    · rw [Category.assoc, s₁]; rfl
    · rw [Category.assoc, s₂]; rfl
    · -- The third coordinate has to be 0.
      have third : k ≫ boxZ = k ≫ boxX ≫ zero := by
        rw [← r₁, ← s₁, ← Category.assoc, hk, Category.assoc]
      refine ⟨↾(fun _ => .unit), ?_, fun _ _ => rfl⟩
      ext s
      exact congrArg ULift.down (types_congr_hom third s).symm
  refine ⟨boxProduct, Equalisers.identityOfEqual rfl, fun h => ?_, compare, ?_⟩
  · -- Step 2. Both elements of `E` give the same two composites.
    let pick (c : Bool) : PUnit.{u+1} ⟶ Box := ↾(fun _ => (.unit, .unit, ⟨c⟩))
    have same : pick true = pick false :=
      (h.mediate PUnit (𝟙 _) (𝟙 _) rfl).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have values := congrArg (fun t : Box => t.2.2.down) (types_congr_hom same .unit)
    exact Bool.noConfusion values
  · have pairs := ProductArrows.setBinary (ULift.{u} Bool) (ULift.{u} Bool)
    obtain ⟨r, hr, _⟩ := pairs Box boxZ boxZ
    obtain ⟨s, hs, _⟩ := pairs Box (boxX ≫ zero) (boxY ≫ zero)
    exact cornerOfThree zero zero boxProduct pairs hr.1 hr.2 hs.1 hs.2
      (compare pairs r s hr.1 hr.2 hs.1 hs.2)

end Arche.Lessons.Category.FiniteLimits
