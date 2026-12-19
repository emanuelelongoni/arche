import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.DiagramClosure
import Arche.Lessons.Category.Factorisations
import Arche.Lessons.Category.MonoidColimits
import Arche.Lessons.Category.PastingAndSlices

/-!
Pushouts in general, for sets and for groups (issue 517). In Lean, `f ≫ g` is the prose `g ∘ f`, and
`f.op` is the arrow `f★` of the opposite category. `Pushout f g i j` is the textbook condition of
`Universal`. The laws are read off from those for pullbacks in the opposite category. Mathlib's pushouts,
its colimits of sets and groups, its free products and its amalgamated products are not used. The free
product of two groups is the coproduct of groups from issue 516.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Pushouts

open CategoryTheory Opposite Arche.Lessons.Category.Universal IsomorphismRules
open LimitCones DiagramClosure PullbackLaws
open Arche.SetQuotients (project Classes classOnto classTest)
open QuotientSchemes (pairClosure pairRelated respectsPairs)

universe v u w w' t

section General

variable {C : Type u} [Category.{v} C] {X Y Z Q Q' R W : C}

/-! ### cat.pushouts.dual -/

/-- cat.pushouts.dual.proof-by-duality step 1. The test data and the factors are the same. -/
theorem starred (f : Z ⟶ X) (g : Z ⟶ Y) (i : X ⟶ Q) (j : Y ⟶ Q) :
    Pushout f g i j ↔ Pullback f.op g.op i.op j.op := by
  have pair {T : C} (a : X ⟶ T) (b : Y ⟶ T) : f ≫ a = g ≫ b ↔ a.op ≫ f.op = b.op ≫ g.op :=
    ⟨fun h => congrArg Quiver.Hom.op h, fun h => Quiver.Hom.op_inj h⟩
  have factor {T : C} (a : X ⟶ T) (b : Y ⟶ T) (x : Q ⟶ T) :
      (i ≫ x = a ∧ j ≫ x = b) ↔ x.op ≫ i.op = a.op ∧ x.op ≫ j.op = b.op :=
    ⟨fun h => ⟨congrArg Quiver.Hom.op h.1, congrArg Quiver.Hom.op h.2⟩,
      fun h => ⟨Quiver.Hom.op_inj h.1, Quiver.Hom.op_inj h.2⟩⟩
  constructor
  · intro h
    refine ⟨(pair i j).mp h.comm, fun T a b e => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate T.unop a.unop b.unop ((pair _ _).mpr e)
    exact ⟨x.op, (factor _ _ x).mp hx,
      fun y hy => Quiver.Hom.unop_inj (only y.unop ((factor _ _ y.unop).mpr hy))⟩
  · intro h
    refine ⟨(pair i j).mpr h.comm, fun T a b e => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate (op T) a.op b.op ((pair a b).mp e)
    exact ⟨x.unop, (factor a b x.unop).mpr hx,
      fun y hy => Quiver.Hom.op_inj (only y.op ((factor a b y).mp hy))⟩

/-- The three legs of a cocone under a wedge. -/
def wedgeColegs (f : Z ⟶ X) (g : Z ⟶ Y) (i : X ⟶ Q) (k : Z ⟶ Q) (j : Y ⟶ Q) :
    ∀ n, (wedge f g).obj n ⟶ Q
  | .left => i
  | .middle => k
  | .right => j

/-- The reversed wedge is the corner of the reversed arrows: the same cones. -/
theorem reversedWedgeCone (f : Z ⟶ X) (g : Z ⟶ Y) {T : Cᵒᵖ}
    (a : ∀ n, T ⟶ (reverse (wedge f g)).obj n) :
    Cone (reverse (wedge f g)) a ↔
      Cone (corner f.op g.op) (cornerLegs f.op g.op (a (op .left)) (a (op .right)) (a (op .middle))) := by
  rw [corner_cone]
  constructor
  · intro h
    exact ⟨h (Quiver.Hom.op (WedEdge.f : Wed.middle ⟶ Wed.left)),
      h (Quiver.Hom.op (WedEdge.g : Wed.middle ⟶ Wed.right))⟩
  · rintro ⟨hf, hg⟩ ⟨m⟩ ⟨n⟩ ⟨_ | _⟩
    · exact hf
    · exact hg

/-- The reversed wedge is the corner of the reversed arrows: the same limits. -/
theorem reversedWedge (f : Z ⟶ X) (g : Z ⟶ Y) {L : Cᵒᵖ}
    (l : ∀ n, L ⟶ (reverse (wedge f g)).obj n) :
    Limit (reverse (wedge f g)) l ↔
      Limit (corner f.op g.op)
        (cornerLegs f.op g.op (l (op .left)) (l (op .right)) (l (op .middle))) := by
  constructor
  · intro h
    refine ⟨fun {m n} e => (reversedWedgeCone f g l).mp h.cone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S
      (fun | ⟨.left⟩ => a .left | ⟨.middle⟩ => a .corner | ⟨.right⟩ => a .right) (by
        rw [reversedWedgeCone, corner_cone]
        exact (corner_cone _ _ a).mp ha)
    exact ⟨x, fun | .left => hx (op .left) | .right => hx (op .right) | .corner => hx (op .middle),
      fun y hy => only y fun | ⟨.left⟩ => hy .left | ⟨.middle⟩ => hy .corner | ⟨.right⟩ => hy .right⟩
  · intro h
    refine ⟨fun {m n} e => (reversedWedgeCone f g l).mpr h.cone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S _ ((reversedWedgeCone f g a).mp ha)
    exact ⟨x, fun | ⟨.left⟩ => hx .left | ⟨.middle⟩ => hx .corner | ⟨.right⟩ => hx .right,
      fun y hy => only y fun
        | .left => hy (op .left) | .right => hy (op .right) | .corner => hy (op .middle)⟩

/-- cat.pushouts.dual.proof-by-duality step 2. -/
theorem wedgeColimit (f : Z ⟶ X) (g : Z ⟶ Y) (i : X ⟶ Q) (j : Y ⟶ Q) :
    Pullback f.op g.op i.op j.op ↔ Colimit (wedge f g) (wedgeColegs f g i (f ≫ i) j) := by
  calc
    Pullback f.op g.op i.op j.op ↔
        Limit (corner f.op g.op) (cornerLegs f.op g.op i.op j.op (i.op ≫ f.op)) :=
      pullback_iff_limit _ _ _ _
    _ ↔ Limit (reverse (wedge f g)) (star (wedgeColegs f g i (f ≫ i) j)) :=
      (reversedWedge f g (star (wedgeColegs f g i (f ≫ i) j))).symm
    _ ↔ Colimit (wedge f g) (wedgeColegs f g i (f ≫ i) j) := (colimit_iff _).symm

/-- cat.pushouts.dual, clause 7, read in the opposite category. -/
theorem paste {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q} (h : Pushout f g i j) (k : Y ⟶ W)
    (s : Q ⟶ R) (r : W ⟶ R) (e : j ≫ s = k ≫ r) : Pushout j k s r ↔ Pushout f (g ≫ k) (i ≫ s) r := by
  have right : Pullback g.op f.op j.op i.op := ((starred f g i j).mp h).swap
  have left : r.op ≫ k.op = s.op ≫ j.op := congrArg Quiver.Hom.op e.symm
  calc
    Pushout j k s r ↔ Pullback k.op j.op r.op s.op :=
      (starred j k s r).trans ⟨fun p => p.swap, fun p => p.swap⟩
    _ ↔ Pullback (k.op ≫ g.op) f.op r.op (s.op ≫ i.op) :=
      ⟨PastingAndSlices.paste right, PastingAndSlices.cancelWeak right.comm right.unique left⟩
    _ ↔ Pushout f (g ≫ k) (i ≫ s) r :=
      Iff.trans ⟨fun p => p.swap, fun p => p.swap⟩ (starred f (g ≫ k) (i ≫ s) r).symm

/-- cat.pushouts.dual.proof-by-duality step 4, clauses 2 to 7. -/
theorem laws :
    (∀ {X Y Z Q Q' : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q} {i' : X ⟶ Q'} {j' : Y ⟶ Q'},
      Pushout f g i j → Pushout f g i' j' →
      ∃ x : Q ⟶ Q', (i ≫ x = i' ∧ j ≫ x = j') ∧ IsIso x ∧
        ∀ y : Q ⟶ Q', i ≫ y = i' → j ≫ y = j' → y = x) ∧
    (∀ {X Y Z Q Q' : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q} (o : Q ⟶ Q'),
      Pushout f g i j → IsIso o → Pushout f g (i ≫ o) (j ≫ o)) ∧
    (∀ {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y), IsIso f →
      (∃ f' : X ⟶ Z, Inverse f f' ∧ Pushout f g (f' ≫ g) (𝟙 Y)) ∧
      ∀ {Q : C} (i : X ⟶ Q) (j : Y ⟶ Q), Pushout f g i j → IsIso j) ∧
    (∀ {X Y Z Q : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q},
      Pushout f g i j → Epi f → Epi j) ∧
    (∀ {X Z : C} (f : Z ⟶ X), Epi f ↔ Pushout f f (𝟙 X) (𝟙 X)) ∧
    ∀ {X Y Z Q R W : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q}, Pushout f g i j →
      ∀ (k : Y ⟶ W) (s : Q ⟶ R) (r : W ⟶ R), j ≫ s = k ≫ r →
        (Pushout j k s r ↔ Pushout f (g ≫ k) (i ≫ s) r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h k s r e => paste h k s r e⟩
  · -- Clause 2.
    intro X Y Z Q Q' f g i j i' j' h h'
    obtain ⟨x, hx, iso, only⟩ := (unique ((starred f g i j).mp h) ((starred f g i' j').mp h')).1
    exact ⟨x.unop, ⟨congrArg Quiver.Hom.unop hx.1, congrArg Quiver.Hom.unop hx.2⟩,
      (FormalDuality.isoNotions x.unop).2.mpr iso,
      fun y hi hj => Quiver.Hom.op_inj (only y.op (congrArg Quiver.Hom.op hi)
        (congrArg Quiver.Hom.op hj))⟩
  · -- Clause 3.
    intro X Y Z Q Q' f g i j o h iso
    exact (starred f g (i ≫ o) (j ≫ o)).mpr
      (copy ((starred f g i j).mp h) o.op ((FormalDuality.isoNotions o).2.mp iso))
  · -- Clause 4.
    intro X Y Z f g iso
    obtain ⟨⟨f', inv, pull⟩, all⟩ :=
      isomorphism g.op f.op ((FormalDuality.isoNotions f).2.mp iso)
    refine ⟨⟨f'.unop, (FormalDuality.isoNotions f).1 f'.unop |>.mpr inv,
      (starred f g (f'.unop ≫ g) (𝟙 Y)).mpr pull.swap⟩, fun i j h => ?_⟩
    exact (FormalDuality.isoNotions j).2.mpr (all j.op i.op ((starred f g i j).mp h).swap)
  · -- Clause 5.
    intro X Y Z Q f g i j h epic
    exact (FormalDuality.cancelNotions j).2.mpr
      (monic ((starred f g i j).mp h).swap ((FormalDuality.cancelNotions f).2.mp epic))
  · -- Clause 6.
    intro X Z f
    calc
      Epi f ↔ Mono f.op := (FormalDuality.cancelNotions f).2
      _ ↔ Pullback f.op f.op (𝟙 (op X)) (𝟙 (op X)) := monicTest f.op
      _ ↔ Pushout f f (𝟙 X) (𝟙 X) := (starred f f (𝟙 X) (𝟙 X)).symm

/-- cat.pushouts.dual.proof-by-duality, clauses 1 to 7. -/
theorem dual (C : Type u) [Category.{v} C] :
    (∀ {X Y Z Q : C} (f : Z ⟶ X) (g : Z ⟶ Y) (i : X ⟶ Q) (j : Y ⟶ Q),
      (Pushout f g i j ↔ Pullback f.op g.op i.op j.op) ∧
      (Pullback f.op g.op i.op j.op ↔ Colimit (wedge f g) (wedgeColegs f g i (f ≫ i) j))) ∧
    (∀ {X Y Z Q Q' : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q} {i' : X ⟶ Q'} {j' : Y ⟶ Q'},
      Pushout f g i j → Pushout f g i' j' →
      ∃ x : Q ⟶ Q', (i ≫ x = i' ∧ j ≫ x = j') ∧ IsIso x ∧
        ∀ y : Q ⟶ Q', i ≫ y = i' → j ≫ y = j' → y = x) ∧
    (∀ {X Y Z Q Q' : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q} (o : Q ⟶ Q'),
      Pushout f g i j → IsIso o → Pushout f g (i ≫ o) (j ≫ o)) ∧
    (∀ {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y), IsIso f →
      (∃ f' : X ⟶ Z, Inverse f f' ∧ Pushout f g (f' ≫ g) (𝟙 Y)) ∧
      ∀ {Q : C} (i : X ⟶ Q) (j : Y ⟶ Q), Pushout f g i j → IsIso j) ∧
    (∀ {X Y Z Q : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q},
      Pushout f g i j → Epi f → Epi j) ∧
    (∀ {X Z : C} (f : Z ⟶ X), Epi f ↔ Pushout f f (𝟙 X) (𝟙 X)) ∧
    ∀ {X Y Z Q R W : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ Q} {j : Y ⟶ Q}, Pushout f g i j →
      ∀ (k : Y ⟶ W) (s : Q ⟶ R) (r : W ⟶ R), j ≫ s = k ≫ r →
        (Pushout j k s r ↔ Pushout f (g ≫ k) (i ≫ s) r) :=
  ⟨fun f g i j => ⟨starred f g i j, wedgeColimit f g i j⟩, laws⟩

/-! ### cat.pushouts.corner-colimit -/

/-- The reversed corner starts at `Z`. -/
def startsCorner : DiagramClosure.Starts Corᵒᵖ (op .corner) where
  edge
    | ⟨.corner⟩, h => (h rfl).elim
    | ⟨.left⟩, _ => Quiver.Hom.op (CorEdge.f : Cor.left ⟶ Cor.corner)
    | ⟨.right⟩, _ => Quiver.Hom.op (CorEdge.g : Cor.right ⟶ Cor.corner)
  only {i j} e := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨_ | _⟩ := e
    · exact ⟨rfl, nofun, HEq.rfl⟩
    · exact ⟨rfl, nofun, HEq.rfl⟩

/-- The three legs of a cocone under a corner. -/
def cornerColegs (f : X ⟶ Z) (g : Y ⟶ Z) (a : X ⟶ Q) (b : Y ⟶ Q) (c : Z ⟶ Q) :
    ∀ n, (corner f g).obj n ⟶ Q
  | .left => a
  | .right => b
  | .corner => c

/-- cat.pushouts.corner-colimit.proof-by-duality. The last conjunct is the argument without duality. -/
theorem cornerColimit (f : X ⟶ Z) (g : Y ⟶ Z) :
    Colimit (corner f g) (cornerColegs f g f g (𝟙 Z)) ∧
    (∀ {Q : C} (l : ∀ n, (corner f g).obj n ⟶ Q), Cocone (corner f g) l →
      (Colimit (corner f g) l ↔ IsIso (l .corner))) ∧
    ∀ {Q : C} (l : ∀ n, (corner f g).obj n ⟶ Q), Cocone (corner f g) l →
      (l .left = f ≫ l .corner ∧ l .right = g ≫ l .corner) ∧
      ∀ x : Z ⟶ Q, 𝟙 Z ≫ x = l .corner ↔ x = l .corner := by
  -- Steps 1 to 3 for a cocone.
  have test {Q : C} (l : ∀ n, (corner f g).obj n ⟶ Q) (h : Cocone (corner f g) l) :
      Colimit (corner f g) l ↔ IsIso (l .corner) := by
    calc
      Colimit (corner f g) l ↔ Limit (reverse (corner f g)) (star l) := colimit_iff l
      _ ↔ IsIso (l .corner).op :=
        (firstIndexGeneral (reverse (corner f g)) startsCorner).2.1 (star l) ((cocone_iff l).mp h)
      _ ↔ IsIso (l .corner) := (FormalDuality.isoNotions (l .corner)).2.symm
  refine ⟨?_, test, fun l h => ⟨⟨(h CorEdge.f).symm, (h CorEdge.g).symm⟩,
    fun x => by rw [Category.id_comp]⟩⟩
  refine (test _ ?_).mpr (inferInstanceAs (IsIso (𝟙 Z)))
  exact fun {m n} e => match m, n, e with
    | _, _, .f => Category.comp_id f
    | _, _, .g => Category.comp_id g

/-! ### cat.pushouts.from-coproduct -/

/-- cat.pushouts.from-coproduct.proof. -/
theorem fromCoproduct {S : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i₁ : X ⟶ S} {i₂ : Y ⟶ S} {π : S ⟶ Q}
    (sum : Coproduct i₁ i₂) (coeq : Coequaliser (f ≫ i₁) (g ≫ i₂) π) :
    Pushout f g (i₁ ≫ π) (i₂ ≫ π) := by
  -- Step 1. The square commutes.
  refine ⟨?_, fun T a b e => ?_⟩
  · calc
      f ≫ i₁ ≫ π = (f ≫ i₁) ≫ π := (Category.assoc _ _ _).symm
      _ = (g ≫ i₂) ≫ π := coeq.fork
      _ = g ≫ i₂ ≫ π := Category.assoc _ _ _
  -- Step 2. Pairs become coforks.
  obtain ⟨m, ⟨ha, hb⟩, onlyM⟩ := sum T a b
  have cofork : f ≫ a = g ≫ b ↔ (f ≫ i₁) ≫ m = (g ≫ i₂) ≫ m := by
    rw [Category.assoc, Category.assoc, ha, hb]
  -- Step 3. A factor.
  obtain ⟨x, hx, onlyX⟩ := coeq.mediate T m (cofork.mp e)
  refine ⟨x, ⟨by rw [Category.assoc, hx, ha], by rw [Category.assoc, hx, hb]⟩, ?_⟩
  -- Step 4. Only one factor.
  rintro y ⟨ya, yb⟩
  exact onlyX y (onlyM (π ≫ y) ⟨(Category.assoc _ _ _).symm.trans ya,
    (Category.assoc _ _ _).symm.trans yb⟩)

/-- A pushout for every wedge. -/
def HasPushouts (C : Type u) [Category.{v} C] : Prop :=
  ∀ {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y), ∃ (Q : C) (i : X ⟶ Q) (j : Y ⟶ Q), Pushout f g i j

/-- cat.pushouts.from-coproduct, the theorem and the last sentence of the statement. -/
theorem fromCoproducts (C : Type u) [Category.{v} C] :
    (∀ {X Y Z S Q : C} {f : Z ⟶ X} {g : Z ⟶ Y} {i₁ : X ⟶ S} {i₂ : Y ⟶ S} {π : S ⟶ Q},
      Coproduct i₁ i₂ → Coequaliser (f ≫ i₁) (g ≫ i₂) π → Pushout f g (i₁ ≫ π) (i₂ ≫ π)) ∧
    (FiniteProducts.HasBinaryCoproducts C → Coequalisers.HasCoequalisers C → HasPushouts C) := by
  refine ⟨fromCoproduct, fun sums coeqs X Y Z f g => ?_⟩
  obtain ⟨S, i₁, i₂, sum⟩ := sums X Y
  obtain ⟨Q, π, coeq⟩ := coeqs Z S (f ≫ i₁) (g ≫ i₂)
  exact ⟨Q, _, _, fromCoproduct sum coeq⟩

end General

/-! ### Sets -/

section Sets

/-- A square of functions with its universal property is a pushout in the category of sets. -/
theorem ofFunctions {X Y Z Q : Type u} {f : Z → X} {g : Z → Y} {i : X → Q} {j : Y → Q}
    (comm : i ∘ f = j ∘ g)
    (mediate : ∀ (T : Type u) (a : X → T) (b : Y → T), a ∘ f = b ∘ g →
      ∃! m : Q → T, m ∘ i = a ∧ m ∘ j = b) : Pushout (↾f) (↾g) (↾i) (↾j) := by
  refine ⟨ConcreteCategory.hom_ext _ _ (congrFun comm), fun S a b h => ?_⟩
  obtain ⟨m, ⟨one, two⟩, only⟩ := mediate S (fun s => a s) (fun s => b s) (funext (types_congr_hom h))
  refine ⟨↾m, ⟨ConcreteCategory.hom_ext _ _ (congrFun one),
    ConcreteCategory.hom_ext _ _ (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  have same : (fun z => n z) = m :=
    only _ ⟨funext (types_congr_hom one'), funext (types_congr_hom two')⟩
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

/-- cat.pushouts.pushout, the example. In `X` and `Y` the glued points `x` and `y` are `false`, and `x'`
and `y'` are `true`. In `Q` the elements `m`, `x'`, `y'` are `0`, `1`, `2`. -/
def firstLeg (b : Bool) : Fin 3 := if b then 1 else 0

def secondLeg (b : Bool) : Fin 3 := if b then 2 else 0

theorem fitTogether {T : Type w} (a b : Bool → T) (e : a false = b false) :
    ∃! m : Fin 3 → T, m ∘ firstLeg = a ∧ m ∘ secondLeg = b := by
  refine ⟨fun | 0 => a false | 1 => a true | 2 => b true,
    ⟨funext fun | false => rfl | true => rfl, funext fun | false => e | true => rfl⟩, ?_⟩
  rintro m ⟨ha, hb⟩
  funext n
  match n with
  | 0 => exact congrFun ha false
  | 1 => exact congrFun ha true
  | 2 => exact congrFun hb true

theorem twoSetsAtAPoint :
    (∀ (T : Type w) (a b : Bool → T), a false = b false →
      ∃! m : Fin 3 → T, m ∘ firstLeg = a ∧ m ∘ secondLeg = b) ∧
    Pushout (C := Type) (↾(fun _ : PUnit => false)) (↾(fun _ : PUnit => false)) (↾firstLeg)
      (↾secondLeg) :=
  ⟨fun _ a b e => fitTogether a b e,
    ofFunctions rfl fun _ a b e => fitTogether a b (congrFun e PUnit.unit)⟩

/-- cat.pushouts.sets. The smallest equivalence relation on the disjoint union that relates `(f z, 0)` to
`(g z, 1)`. As in `ProductExamples.disjoint_union`, `Sum.inl x` is `(x, 0)` and `Sum.inr y` is `(y, 1)`. -/
abbrev glue {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) : Setoid (X ⊕ Y) :=
  pairClosure (Sum.inl ∘ f) (Sum.inr ∘ g)

/-- The two legs. -/
def leg₁ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (x : X) : Classes (glue f g) :=
  project (glue f g) (.inl x)

def leg₂ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (y : Y) : Classes (glue f g) :=
  project (glue f g) (.inr y)

/-- `glue f g` relates the required pairs, and every equivalence relation that does contains it. -/
theorem glueSmallest {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) :
    (∀ z, (glue f g).r (.inl (f z)) (.inr (g z))) ∧
    ∀ R : Setoid (X ⊕ Y), (∀ z, R.r (.inl (f z)) (.inr (g z))) →
      ∀ s s', (glue f g).r s s' → R.r s s' := by
  refine ⟨fun z => pairRelated (Sum.inl ∘ f) (Sum.inr ∘ g) z, fun R rows s s' h => h R ?_⟩
  rintro _ _ ⟨z, rfl, rfl⟩
  exact rows z

/-- Every class has the form `i x` or `j y`. -/
theorem everyClass {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y)
    (c : Classes (glue f g)) : (∃ x, c = leg₁ f g x) ∨ ∃ y, c = leg₂ f g y := by
  obtain ⟨s, rfl⟩ := classOnto _ c
  cases s with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr y => exact Or.inr ⟨y, rfl⟩

/-- cat.pushouts.sets.proof steps 1 to 3 in the category of sets. -/
theorem setPushout {X Y Z : Type u} (f : Z → X) (g : Z → Y) :
    Pushout (↾f) (↾g) (↾leg₁ f g) (↾leg₂ f g) := by
  -- Step 1. The coproduct.
  have sum := ProductExamples.disjoint_union.{u, u, u}.1 X Y
  -- Step 2. The coequaliser.
  have coeq : Coequaliser (↾f ≫ ↾(Sum.inl : X → X ⊕ Y)) (↾g ≫ ↾(Sum.inr : Y → X ⊕ Y))
      (↾project (glue f g)) := by
    obtain ⟨fork, mediate⟩ := Forks.coequaliser (Sum.inl ∘ f : Z → X ⊕ Y) (Sum.inr ∘ g)
    refine ⟨ConcreteCategory.hom_ext _ _ (congrFun fork), fun S k hk => ?_⟩
    obtain ⟨m, hm, only⟩ := mediate S (fun s => k s) (funext (types_congr_hom hk))
    exact ⟨↾m, ConcreteCategory.hom_ext _ _ (congrFun hm), fun n hn =>
      ConcreteCategory.hom_ext _ _ (congrFun (only (fun c => n c) (funext (types_congr_hom hn))))⟩
  -- Step 3. The general theorem.
  exact fromCoproduct sum coeq

/-- x.cat.pushouts.sets.solution (a), with test sets in any universe. The combined function has the same
value at related elements. -/
theorem setFactor {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) {T : Type w} (a : X → T)
    (b : Y → T) (e : a ∘ f = b ∘ g) :
    (∀ s s', (glue f g).r s s' → Sum.elim a b s = Sum.elim a b s') ∧
    ∃! m : Classes (glue f g) → T, m ∘ leg₁ f g = a ∧ m ∘ leg₂ f g = b := by
  have constant := respectsPairs (Sum.inl ∘ f) (Sum.inr ∘ g) (Sum.elim a b) e
  obtain ⟨m, hm, _⟩ := ExactKernel.onClasses (Sum.inl ∘ f) (Sum.inr ∘ g) (Sum.elim a b) e
  refine ⟨constant, m, ⟨funext fun x => congrFun hm (.inl x), funext fun y => congrFun hm (.inr y)⟩, ?_⟩
  rintro n ⟨na, nb⟩
  funext c
  rcases everyClass f g c with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (congrFun na x).trans (congrFun hm (.inl x)).symm
  · exact (congrFun nb y).trans (congrFun hm (.inr y)).symm

/-- If a label is constant on the pairs, and every element is related to the representative of its label,
then the classes are the sets with one label. -/
theorem labels {S : Type u} {D : Type t} {L : Type w} (a b : D → S) (k : S → L) (hk : k ∘ a = k ∘ b)
    (rep : L → S) (hrep : ∀ s, (pairClosure a b).r s (rep (k s))) (onto : Function.Surjective k) :
    (∀ s s', (pairClosure a b).r s s' ↔ k s = k s') ∧
    ∃ r : Classes (pairClosure a b) → L, r ∘ project (pairClosure a b) = k ∧ Function.Bijective r := by
  have test (s s' : S) : (pairClosure a b).r s s' ↔ k s = k s' := by
    refine ⟨respectsPairs a b k hk s s', fun e => ?_⟩
    have back := (pairClosure a b).symm (hrep s')
    rw [← e] at back
    exact (pairClosure a b).trans (hrep s) back
  obtain ⟨r, hr, _⟩ := ExactKernel.onClasses a b k hk
  refine ⟨test, r, hr, fun c d e => ?_, fun l => ?_⟩
  · obtain ⟨s, rfl⟩ := classOnto _ c
    obtain ⟨s', rfl⟩ := classOnto _ d
    exact (classTest _ s s').mpr ((test s s').mpr
      ((congrFun hr s).symm.trans (e.trans (congrFun hr s'))))
  · obtain ⟨s, rfl⟩ := onto l
    exact ⟨project _ s, congrFun hr s⟩

/-- cat.pushouts.sets, the example. `p`, `q`, `r` are `0`, `1`, `2`, and `s`, `t` are `0`, `1`. -/
def exampleF : Fin 2 → Fin 3 := ![0, 1]

def exampleG : Fin 2 → Fin 2 := ![0, 0]

theorem example₁ :
    (leg₁ exampleF exampleG 0).1 = {.inl 0, .inl 1, .inr 0} ∧
    (leg₁ exampleF exampleG 2).1 = {.inl 2} ∧ (leg₂ exampleF exampleG 1).1 = {.inr 1} ∧
    (∀ c, c = leg₁ exampleF exampleG 0 ∨ c = leg₁ exampleF exampleG 2 ∨ c = leg₂ exampleF exampleG 1) ∧
    leg₁ exampleF exampleG 0 = leg₁ exampleF exampleG 1 ∧
    ¬ Function.Injective (leg₁ exampleF exampleG) := by
  let k : Fin 3 ⊕ Fin 2 → Fin 3 := Sum.elim ![0, 0, 1] ![0, 2]
  let rep : Fin 3 → Fin 3 ⊕ Fin 2 := ![.inr 0, .inl 2, .inr 1]
  have row := (glueSmallest exampleF exampleG).1
  obtain ⟨test, _⟩ := labels (Sum.inl ∘ exampleF) (Sum.inr ∘ exampleG) k (by decide) rep (fun
    | .inl 0 => row 0 | .inl 1 => row 1 | .inl 2 => (glue _ _).refl _
    | .inr 0 => (glue _ _).refl _ | .inr 1 => (glue _ _).refl _) (by decide)
  have equal : leg₁ exampleF exampleG 0 = leg₁ exampleF exampleG 1 :=
    (classTest _ _ _).mpr ((test _ _).mpr rfl)
  refine ⟨?_, ?_, ?_, ?_, equal, fun inj => absurd (inj equal) (by decide)⟩
  · ext s
    refine (test s (.inl 0)).trans ?_
    change k s = k (.inl 0) ↔ s = .inl 0 ∨ s = .inl 1 ∨ s = .inr 0
    revert s
    decide
  · ext s
    refine (test s (.inl 2)).trans ?_
    change k s = k (.inl 2) ↔ s = .inl 2
    revert s
    decide
  · ext s
    refine (test s (.inr 1)).trans ?_
    change k s = k (.inr 1) ↔ s = .inr 1
    revert s
    decide
  · intro c
    obtain ⟨s, rfl⟩ := classOnto _ c
    have cases : k s = k (.inl 0) ∨ k s = k (.inl 2) ∨ k s = k (.inr 1) := by
      revert s
      decide
    exact cases.imp (fun e => (classTest _ _ _).mpr ((test _ _).mpr e)) (Or.imp
      (fun e => (classTest _ _ _).mpr ((test _ _).mpr e))
      fun e => (classTest _ _ _).mpr ((test _ _).mpr e))

/-- cat.pushouts.sets, the case of an empty `Z`. The projection is a bijection. -/
theorem nothingGlued {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (none : IsEmpty Z) :
    Function.Bijective (project (glue f g)) := by
  refine ⟨fun s s' h => ?_, classOnto _⟩
  have related := (classTest _ s s').mp h
  -- Equality is an equivalence relation with all the required pairs.
  exact (glueSmallest f g).2 ⟨Eq, fun _ => rfl, Eq.symm, Eq.trans⟩ (fun z => none.elim z) s s' related

/-- cat.pushouts.sets.proof steps 1 to 4, the smallest relation, the example and the empty case. -/
theorem sets :
    (∀ {X Y Z : Type u} (f : Z → X) (g : Z → Y), Pushout (↾f) (↾g) (↾leg₁ f g) (↾leg₂ f g)) ∧
    HasPushouts (Type u) ∧
    (∀ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y),
      (∀ z, (glue f g).r (.inl (f z)) (.inr (g z))) ∧
      (∀ R : Setoid (X ⊕ Y), (∀ z, R.r (.inl (f z)) (.inr (g z))) →
        ∀ s s', (glue f g).r s s' → R.r s s') ∧
      ∀ {T : Type w} (a : X → T) (b : Y → T), a ∘ f = b ∘ g →
        (∃! m : Classes (glue f g) → T, m ∘ leg₁ f g = a ∧ m ∘ leg₂ f g = b) ∧
        (∀ s s', (glue f g).r s s' → Sum.elim a b s = Sum.elim a b s') ∧
        ∀ m : Classes (glue f g) → T, m ∘ leg₁ f g = a → m ∘ leg₂ f g = b →
          (∀ x, m (project (glue f g) (.inl x)) = a x) ∧
          (∀ y, m (project (glue f g) (.inr y)) = b y)) ∧
    (∀ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (c : Classes (glue f g)),
      (∃ x, c = leg₁ f g x) ∨ ∃ y, c = leg₂ f g y) ∧
    ((leg₁ exampleF exampleG 0).1 = {.inl 0, .inl 1, .inr 0} ∧
      (leg₁ exampleF exampleG 2).1 = {.inl 2} ∧ (leg₂ exampleF exampleG 1).1 = {.inr 1} ∧
      (∀ c, c = leg₁ exampleF exampleG 0 ∨ c = leg₁ exampleF exampleG 2 ∨
        c = leg₂ exampleF exampleG 1) ∧
      leg₁ exampleF exampleG 0 = leg₁ exampleF exampleG 1 ∧
      ¬ Function.Injective (leg₁ exampleF exampleG)) ∧
    ∀ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y), IsEmpty Z →
      Function.Bijective (project (glue f g)) := by
  refine ⟨setPushout, fun {X Y Z} f g => ⟨_, _, _, setPushout (fun z => f z) (fun z => g z)⟩,
    fun f g => ⟨(glueSmallest f g).1, (glueSmallest f g).2, fun a b e => ?_⟩, everyClass, example₁,
    nothingGlued⟩
  -- Step 4. The mediating function on representatives.
  exact ⟨(setFactor f g a b e).2, (setFactor f g a b e).1,
    fun m ha hb => ⟨fun x => congrFun ha x, fun y => congrFun hb y⟩⟩

/-! ### cat.pushouts.union -/

/-- cat.pushouts.union.proof steps 3 and 4. Glue two functions that agree on the intersection. -/
theorem glueFunctions {U : Type u} (X Y : Set U) {T : Type w} (a : X → T) (b : Y → T)
    (agree : ∀ (z : U) (hx : z ∈ X) (hy : z ∈ Y), a ⟨z, hx⟩ = b ⟨z, hy⟩) :
    ∃! m : ↥(X ∪ Y) → T, m ∘ into Set.subset_union_left = a ∧ m ∘ into Set.subset_union_right = b := by
  classical
  let m (z : ↥(X ∪ Y)) : T := if hx : z.1 ∈ X then a ⟨z.1, hx⟩ else b ⟨z.1, z.2.resolve_left hx⟩
  have onX (z : ↥(X ∪ Y)) (hx : z.1 ∈ X) : m z = a ⟨z.1, hx⟩ := dite_eq_left hx
  have onY (z : ↥(X ∪ Y)) (hy : z.1 ∈ Y) : m z = b ⟨z.1, hy⟩ := by
    by_cases hx : z.1 ∈ X
    · -- The decisive case: `z` lies in both subsets.
      exact (onX z hx).trans (agree z.1 hx hy)
    · exact dite_eq_right hx
  refine ⟨m, ⟨funext fun x => onX _ x.2, funext fun y => onY _ y.2⟩, ?_⟩
  -- Step 4. The values are prescribed everywhere.
  rintro n ⟨na, nb⟩
  funext z
  rcases z.2 with hx | hy
  · exact (congrFun na ⟨z.1, hx⟩).trans (onX z hx).symm
  · exact (congrFun nb ⟨z.1, hy⟩).trans (onY z hy).symm

/-- cat.pushouts.union.proof step 5. Without common elements any two functions agree. -/
theorem noCondition {U : Type u} {X Y : Set U} (empty : X ∩ Y = ∅) {T : Type w} (a : X → T) (b : Y → T)
    (z : U) (hx : z ∈ X) (hy : z ∈ Y) : a ⟨z, hx⟩ = b ⟨z, hy⟩ := by
  have both : z ∈ X ∩ Y := ⟨hx, hy⟩
  rw [empty] at both
  exact both.elim

/-- cat.pushouts.union, both clauses and the case of disjoint subsets. -/
theorem union {U : Type u} (X Y : Set U) :
    Pullback (↾into (Set.subset_union_left : X ⊆ X ∪ Y)) (↾into (Set.subset_union_right : Y ⊆ X ∪ Y))
      (↾into (Set.inter_subset_left : X ∩ Y ⊆ X)) (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y)) ∧
    Pushout (↾into (Set.inter_subset_left : X ∩ Y ⊆ X)) (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y))
      (↾into (Set.subset_union_left : X ⊆ X ∪ Y)) (↾into (Set.subset_union_right : Y ⊆ X ∪ Y)) ∧
    (∀ {T : Type w} (a : X → T) (b : Y → T),
      (∀ (z : U) (hx : z ∈ X) (hy : z ∈ Y), a ⟨z, hx⟩ = b ⟨z, hy⟩) →
      ∃! m : ↥(X ∪ Y) → T, m ∘ into Set.subset_union_left = a ∧ m ∘ into Set.subset_union_right = b) ∧
    (X ∩ Y = ∅ →
      Coproduct (↾into (Set.subset_union_left : X ⊆ X ∪ Y)) (↾into (Set.subset_union_right : Y ⊆ X ∪ Y)) ∧
      ∀ {T : Type w} (a : X → T) (b : Y → T), ∃! m : ↥(X ∪ Y) → T,
        m ∘ into Set.subset_union_left = a ∧ m ∘ into Set.subset_union_right = b) := by
  -- Step 2 and clause 2.
  have push : Pushout (↾into (Set.inter_subset_left : X ∩ Y ⊆ X))
      (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y)) (↾into (Set.subset_union_left : X ⊆ X ∪ Y))
      (↾into (Set.subset_union_right : Y ⊆ X ∪ Y)) :=
    ofFunctions rfl fun T a b e => glueFunctions X Y a b fun z hx hy => congrFun e ⟨z, hx, hy⟩
  refine ⟨?_, push, fun a b => glueFunctions X Y a b, fun empty => ?_⟩
  · -- Step 1. The intersection, as in cat.pullback-laws.sets.
    refine PullbackLaws.ofFunctions rfl fun T a b e => intersectionFunctions X Y T a b ?_
    exact funext fun s => congrArg Subtype.val (congrFun e s)
  · -- Step 5. No condition is left.
    refine ⟨fun S a b => push.mediate S a b ?_, fun a b => glueFunctions X Y a b (noCondition empty a b)⟩
    exact ConcreteCategory.hom_ext _ _ fun z =>
      noCondition empty (fun x => a x) (fun y => b y) z.1 z.2.1 z.2.2

/-! ### cat.pushouts.image -/

/-- cat.forks.equaliser. The inclusion of the subset on which two functions agree. -/
theorem agreement {Y Q : Type u} (c₁ c₂ : Y ⟶ Q) (J : Set Y) (hJ : {y | c₁ y = c₂ y} = J) :
    Equaliser (Factorisations.incl J) c₁ c₂ := by
  subst hJ
  obtain ⟨fork, mediate⟩ := Forks.equaliser (fun y => c₁ y) fun y => c₂ y
  refine ⟨ConcreteCategory.hom_ext _ _ (congrFun fork), fun S k hk => ?_⟩
  obtain ⟨m, hm, only⟩ := mediate S (fun s => k s) (funext (types_congr_hom hk))
  exact ⟨↾m, ConcreteCategory.hom_ext _ _ (congrFun hm), fun n hn =>
    ConcreteCategory.hom_ext _ _ (congrFun (only (fun s => n s) (funext (types_congr_hom hn))))⟩

/-- cat.pushouts.image.proof steps 1 and 2. The legs agree on the values of `f` and nowhere else. -/
theorem agreeOnImage {X Y Q : Type u} (f : X ⟶ Y) (c₁ c₂ : Y ⟶ Q) (h : Pushout f f c₁ c₂) :
    {y | c₁ y = c₂ y} = Set.range f := by
  classical
  ext y
  constructor
  · -- Step 2. Two test functions.
    intro agree
    let a : Y ⟶ ULift.{u} Bool := ↾(fun _ => ⟨true⟩)
    let b : Y ⟶ ULift.{u} Bool := ↾(fun z => ⟨decide (z ∈ Set.range f)⟩)
    have onValues (x : X) : decide (f x ∈ Set.range f) = true := decide_eq_true ⟨x, rfl⟩
    have same : f ≫ a = f ≫ b :=
      TypeCat.homEquiv.injective (funext fun x => congrArg ULift.up (onValues x).symm)
    obtain ⟨m, ⟨ha, hb⟩, _⟩ := h.mediate _ a b same
    have value : a y = b y := by
      calc
        a y = m (c₁ y) := (types_congr_hom ha y).symm
        _ = m (c₂ y) := congrArg m agree
        _ = b y := types_congr_hom hb y
    exact of_decide_eq_true (congrArg ULift.down value).symm
  · -- Step 1. Values of `f`.
    rintro ⟨x, rfl⟩
    exact types_congr_hom h.comm x

/-- cat.pushouts.image.proof steps 1 to 5. -/
theorem image {X Y Q : Type u} (f : X ⟶ Y) (c₁ c₂ : Y ⟶ Q) (h : Pushout f f c₁ c₂) :
    ({y | c₁ y = c₂ y} = Set.range f ∧ Equaliser (Factorisations.incl (Set.range f)) c₁ c₂) ∧
    (f ≫ c₁ = f ≫ c₂ ∧
      (∀ x, (Factorisations.onto f (Set.range f) rfl x).1 = f x) ∧
      (∀ e : X ⟶ ↥(Set.range f), e ≫ Factorisations.incl (Set.range f) = f ↔
        e = Factorisations.onto f (Set.range f) rfl) ∧
      Factorisations.EpiMono f (Factorisations.onto f (Set.range f) rfl)
        (Factorisations.incl (Set.range f))) ∧
    (Function.Surjective f → c₁ = c₂) ∧ (IsEmpty X → ∀ y, c₁ y ≠ c₂ y) := by
  have subset := agreeOnImage f c₁ c₂ h
  -- Step 3. The equaliser.
  have equaliser := agreement c₁ c₂ (Set.range f) subset
  -- Step 4. The factorisation.
  have factor := (Factorisations.throughImage.1 f).2.2.2
  refine ⟨⟨subset, equaliser⟩, ⟨h.comm, fun _ => rfl, fun e => ⟨fun he => ?_, ?_⟩, factor⟩, ?_, ?_⟩
  · exact (equaliser.mediate X f h.comm).unique he factor.factor
  · rintro rfl
    exact factor.factor
  -- Step 5. Extreme cases.
  · intro onto
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    have member : y ∈ Set.range f := onto y
    rw [← subset] at member
    exact member
  · intro none y agree
    have member : y ∈ {y | c₁ y = c₂ y} := agree
    rw [subset] at member
    obtain ⟨x, _⟩ := member
    exact none.elim x

/-! ### The problem -/

/-- x.cat.pushouts.sets, part (b). -/
def problemF : Fin 3 → Fin 3 := ![0, 1, 1]

def problemG : Fin 3 → Fin 2 := ![0, 0, 1]

theorem twoClasses : (leg₁ problemF problemG 0).1 = {.inl 0, .inl 1, .inr 0, .inr 1} ∧
    (leg₁ problemF problemG 2).1 = {.inl 2} ∧ Nat.card (Classes (glue problemF problemG)) = 2 := by
  let k : Fin 3 ⊕ Fin 2 → Fin 2 := Sum.elim ![0, 0, 1] ![0, 0]
  let rep : Fin 2 → Fin 3 ⊕ Fin 2 := ![.inr 0, .inl 2]
  have row := (glueSmallest problemF problemG).1
  -- The chain from `t` to `q` to `s`.
  have chain : (glue problemF problemG).r (.inr 1) (.inr 0) :=
    (glue problemF problemG).trans ((glue problemF problemG).symm (row 2)) (row 1)
  obtain ⟨test, r, _, bij⟩ := labels (Sum.inl ∘ problemF) (Sum.inr ∘ problemG) k (by decide) rep (fun
    | .inl 0 => row 0 | .inl 1 => row 1 | .inl 2 => (glue _ _).refl _
    | .inr 0 => (glue _ _).refl _ | .inr 1 => chain) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · ext s
    refine (test s (.inl 0)).trans ?_
    change k s = k (.inl 0) ↔ s = .inl 0 ∨ s = .inl 1 ∨ s = .inr 0 ∨ s = .inr 1
    revert s
    decide
  · ext s
    refine (test s (.inl 2)).trans ?_
    change k s = k (.inl 2) ↔ s = .inl 2
    revert s
    decide
  · exact (Nat.card_congr (Equiv.ofBijective r bij)).trans (Nat.card_fin 2)

/-- x.cat.pushouts.sets.solution (a), the last paragraph. A strictly larger equivalence relation gives a
commuting square through which the pair `i`, `j` does not factor. -/
theorem largerFails {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (R : Setoid (X ⊕ Y))
    (larger : ∀ s s', (glue f g).r s s' → R.r s s') (strict : ∃ s s', R.r s s' ∧ ¬ (glue f g).r s s') :
    (project R ∘ Sum.inl) ∘ f = (project R ∘ Sum.inr) ∘ g ∧
    ¬ ∃ m : Classes R → Classes (glue f g),
      m ∘ (project R ∘ Sum.inl) = leg₁ f g ∧ m ∘ (project R ∘ Sum.inr) = leg₂ f g := by
  refine ⟨funext fun z => (classTest R _ _).mpr (larger _ _ ((glueSmallest f g).1 z)), ?_⟩
  rintro ⟨m, hi, hj⟩
  obtain ⟨s, s', hR, different⟩ := strict
  have value : ∀ s, m (project R s) = project (glue f g) s
    | .inl x => congrFun hi x
    | .inr y => congrFun hj y
  have equal : project (glue f g) s = project (glue f g) s' := by
    rw [← value, ← value, (classTest R s s').mpr hR]
  exact different ((classTest _ _ _).mp equal)

/-- x.cat.pushouts.sets.solution, parts (a) to (c). -/
theorem problem :
    ((∀ {X Y Z : Type u} (f : Z → X) (g : Z → Y), Pushout (↾f) (↾g) (↾leg₁ f g) (↾leg₂ f g)) ∧
      (∀ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) {T : Type w} (a : X → T)
        (b : Y → T), a ∘ f = b ∘ g →
        (∀ s s', (glue f g).r s s' → Sum.elim a b s = Sum.elim a b s') ∧
        ∃! m : Classes (glue f g) → T, m ∘ leg₁ f g = a ∧ m ∘ leg₂ f g = b) ∧
      ∀ {X : Type u} {Y : Type v} {Z : Type t} (f : Z → X) (g : Z → Y) (R : Setoid (X ⊕ Y)),
        (∀ s s', (glue f g).r s s' → R.r s s') → (∃ s s', R.r s s' ∧ ¬ (glue f g).r s s') →
        (project R ∘ Sum.inl) ∘ f = (project R ∘ Sum.inr) ∘ g ∧
        ¬ ∃ m : Classes R → Classes (glue f g),
          m ∘ (project R ∘ Sum.inl) = leg₁ f g ∧ m ∘ (project R ∘ Sum.inr) = leg₂ f g) ∧
    ((leg₁ problemF problemG 0).1 = {.inl 0, .inl 1, .inr 0, .inr 1} ∧
      (leg₁ problemF problemG 2).1 = {.inl 2} ∧ Nat.card (Classes (glue problemF problemG)) = 2) ∧
    ∀ {A B Q : Type u} (h : A ⟶ B) (c₁ c₂ : B ⟶ Q), Pushout h h c₁ c₂ →
      {y | c₁ y = c₂ y} = Set.range h ∧ Equaliser (Factorisations.incl (Set.range h)) c₁ c₂ ∧
      Function.Surjective (Factorisations.onto h (Set.range h) rfl) ∧
      Function.Injective (Factorisations.incl (Set.range h)) ∧
      Factorisations.EpiMono h (Factorisations.onto h (Set.range h) rfl)
        (Factorisations.incl (Set.range h)) := by
  refine ⟨⟨setPushout, fun f g _ a b e => setFactor f g a b e, largerFails⟩, twoClasses,
    fun h c₁ c₂ p => ?_⟩
  have result := image h c₁ c₂ p
  have through := Factorisations.throughImage.1 h
  exact ⟨result.1.1, result.1.2, through.2.1, through.2.2.1, result.2.1.2.2.2⟩

end Sets

/-! ### Groups -/

section Groups

/-- The two groups as one family, in a common universe. -/
def sides (X : Type u) (Y : Type v) : Bool → Type (max u v)
  | false => ULift.{v} X
  | true => ULift.{u} Y

instance (X : Type u) (Y : Type v) [Group X] [Group Y] : ∀ b, Group (sides X Y b)
  | false => inferInstanceAs (Group (ULift.{v} X))
  | true => inferInstanceAs (Group (ULift.{u} Y))

/-- The free product of two groups: the coproduct of cat.cocomplete.standard.proof step 1. -/
abbrev FreeTwo (X : Type u) (Y : Type v) [Group X] [Group Y] : Type (max u v) :=
  MonoidColimits.Free (sides X Y)

/-- The homomorphisms from the two groups. -/
def fromLeft (X : Type u) (Y : Type v) [Group X] [Group Y] : X →* FreeTwo X Y :=
  (MonoidColimits.asHom (MonoidColimits.into (sides X Y) false)).comp
    (MulEquiv.ulift (α := X)).symm.toMonoidHom

def fromRight (X : Type u) (Y : Type v) [Group X] [Group Y] : Y →* FreeTwo X Y :=
  (MonoidColimits.asHom (MonoidColimits.into (sides X Y) true)).comp
    (MulEquiv.ulift (α := Y)).symm.toMonoidHom

/-- cat.pushouts.groups.proof step 1, for test groups in any universe. -/
theorem freeFactor {X : Type u} {Y : Type v} {T : Type t} [Group X] [Group Y] [Group T] (a : X →* T)
    (b : Y →* T) : ∃! m : FreeTwo X Y →* T, m.comp (fromLeft X Y) = a ∧ m.comp (fromRight X Y) = b := by
  let legs : ∀ i, sides X Y i →* T
    | false => a.comp (MulEquiv.ulift (α := X)).toMonoidHom
    | true => b.comp (MulEquiv.ulift (α := Y)).toMonoidHom
  obtain ⟨m, hm, only⟩ := MonoidColimits.groupCopairing (sides X Y) legs
  refine ⟨m, ⟨MonoidHom.ext fun x => DFunLike.congr_fun (hm false) (ULift.up x),
    MonoidHom.ext fun y => DFunLike.congr_fun (hm true) (ULift.up y)⟩, fun n hn => only n ?_⟩
  rintro (_ | _)
  · exact MonoidHom.ext fun x => DFunLike.congr_fun hn.1 x.down
  · exact MonoidHom.ext fun y => DFunLike.congr_fun hn.2 y.down

/-- cat.pushouts.groups.proof step 1. The free product of two groups is a coproduct. -/
theorem freeProduct (X Y : GrpCat.{u}) :
    Coproduct (P := GrpCat.of (FreeTwo X Y)) (GrpCat.ofHom (fromLeft X Y))
      (GrpCat.ofHom (fromRight X Y)) := by
  intro T a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := freeFactor a.hom b.hom
  exact ⟨GrpCat.ofHom m, ⟨GrpCat.hom_ext one, GrpCat.hom_ext two⟩, fun n hn =>
    GrpCat.hom_ext (only n.hom ⟨congrArg GrpCat.Hom.hom hn.1, congrArg GrpCat.Hom.hom hn.2⟩)⟩

/-- cat.pushouts.groups. The normal closure of the elements `jX (f z) * (jY (g z))⁻¹`. -/
abbrev kernel {X Y Z W : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (jX : X ⟶ W) (jY : Y ⟶ W) : Subgroup W :=
  Coequalisers.N (f ≫ jX).hom (g ≫ jY).hom

/-- The projection onto the quotient. -/
def proj {X Y Z W : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (jX : X ⟶ W) (jY : Y ⟶ W) :
    W ⟶ GrpCat.of (W ⧸ kernel f g jX jY) :=
  GrpCat.ofHom (QuotientGroup.mk' (kernel f g jX jY))

/-- cat.pushouts.groups.proof steps 2 and 3, for any free product `W`. -/
theorem groupPushout {X Y Z W : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (jX : X ⟶ W) (jY : Y ⟶ W)
    (free : Coproduct jX jY) : Pushout f g (jX ≫ proj f g jX jY) (jY ≫ proj f g jX jY) :=
  fromCoproduct free (Coequalisers.groupCoequaliser (f ≫ jX) (g ≫ jY))

/-- cat.pushouts.groups.proof step 4. The trivial group `Z`. -/
theorem trivialGroup {X Y Z W : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (jX : X ⟶ W) (jY : Y ⟶ W)
    (free : Coproduct jX jY) (one : ∀ z : Z, z = 1) :
    kernel f g jX jY = ⊥ ∧ Pushout f g jX jY := by
  have bottom : kernel f g jX jY = ⊥ := by
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) bot_le
    rintro _ ⟨z, rfl⟩
    change (f ≫ jX).hom z * ((g ≫ jY).hom z)⁻¹ ∈ (⊥ : Subgroup W)
    rw [one z, map_one, map_one, inv_one, mul_one]
    exact Subgroup.mem_bot.mpr rfl
  -- The projection is an isomorphism.
  have iso : IsIso (proj f g jX jY) := by
    refine (isoGroups _).mpr ⟨fun a b e => ?_, QuotientGroup.mk'_surjective _⟩
    have member : a⁻¹ * b ∈ kernel f g jX jY := QuotientGroup.eq.mp e
    rw [bottom, Subgroup.mem_bot] at member
    exact inv_mul_eq_one.mp member
  obtain ⟨back, inv⟩ := (isIso_iff _).mp iso
  -- Clause 3 of cat.pushouts.dual, for the inverse of the projection.
  have copied := laws.2.1 back (groupPushout f g jX jY free) ((isIso_iff back).mpr ⟨_, inv.2, inv.1⟩)
  rw [Category.assoc, Category.assoc, inv.1, Category.comp_id, Category.comp_id] at copied
  exact ⟨bottom, copied⟩

/-- The remark on the normal closure, and the universal property for groups in independent universes. If
`W` is a free product for test groups in one universe, the quotient is a pushout for these test groups. -/
theorem groupFactor {X : Type u} {Y : Type v} {Z : Type w} {W : Type w'} [Group X] [Group Y] [Group Z]
    [Group W] (f : Z →* X) (g : Z →* Y) (jX : X →* W) (jY : Y →* W) {T : Type t} [Group T]
    (free : ∀ (a : X →* T) (b : Y →* T), ∃! m : W →* T, m.comp jX = a ∧ m.comp jY = b)
    (a : X →* T) (b : Y →* T) (e : a.comp f = b.comp g) :
    (∀ m : W →* T, m.comp jX = a → m.comp jY = b →
      (∀ z, m (jX (f z) * (jY (g z))⁻¹) = 1) ∧ Coequalisers.N (jX.comp f) (jY.comp g) ≤ m.ker) ∧
    ∃! r : W ⧸ Coequalisers.N (jX.comp f) (jY.comp g) →* T,
      (r.comp (QuotientGroup.mk' _)).comp jX = a ∧ (r.comp (QuotientGroup.mk' _)).comp jY = b := by
  have cofork (m : W →* T) (ha : m.comp jX = a) (hb : m.comp jY = b) :
      m.comp (jX.comp f) = m.comp (jY.comp g) := by
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc, ha, hb, e]
  refine ⟨fun m ha hb => ?_, ?_⟩
  · have contains := (Coequalisers.coforks _ _ m).mp (cofork m ha hb)
    exact ⟨fun z => contains (Subgroup.subset_normalClosure ⟨z, rfl⟩), contains⟩
  · obtain ⟨m, ⟨ha, hb⟩, onlyM⟩ := free a b
    obtain ⟨r, hr, onlyR⟩ := Coequalisers.factor _ _ m (cofork m ha hb)
    refine ⟨r, ⟨by rw [hr, ha], by rw [hr, hb]⟩, fun s hs => onlyR s (onlyM _ hs)⟩

/-- cat.pushouts.groups, the theorem, the existence of pushouts, the trivial group, the remark on legs,
and the normal closure. -/
theorem groups :
    (∀ {X Y Z W : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (jX : X ⟶ W) (jY : Y ⟶ W), Coproduct jX jY →
      kernel f g jX jY = Subgroup.normalClosure (Set.range fun z => jX (f z) * (jY (g z))⁻¹) ∧
      Pushout f g (jX ≫ proj f g jX jY) (jY ≫ proj f g jX jY) ∧
      ((∀ z : Z, z = 1) → kernel f g jX jY = ⊥ ∧ Pushout f g jX jY)) ∧
    ((∀ X Y : GrpCat.{u}, ∃ (W : GrpCat.{u}) (jX : X ⟶ W) (jY : Y ⟶ W), Coproduct jX jY) ∧
      HasPushouts GrpCat.{u} ∧
      ∀ {X : Type u} {Y : Type v} {T : Type t} [Group X] [Group Y] [Group T] (a : X →* T) (b : Y →* T),
        ∃! m : FreeTwo X Y →* T, m.comp (fromLeft X Y) = a ∧ m.comp (fromRight X Y) = b) ∧
    (∀ {X Z Q : GrpCat.{u}} (f : Z ⟶ X) (i : X ⟶ Q) (j : Z ⟶ Q), (∀ x : X, x = 1) →
      Pushout f (𝟙 Z) i j → (∀ z, j z = 1) ∧ (Nontrivial Z → ¬ Function.Injective j)) ∧
    ∀ {X : Type u} {Y : Type v} {Z : Type w} {W : Type w'} [Group X] [Group Y] [Group Z] [Group W]
      (f : Z →* X) (g : Z →* Y) (jX : X →* W) (jY : Y →* W) {T : Type t} [Group T],
      (∀ (a : X →* T) (b : Y →* T), ∃! m : W →* T, m.comp jX = a ∧ m.comp jY = b) →
      ∀ (a : X →* T) (b : Y →* T), a.comp f = b.comp g →
        (∀ m : W →* T, m.comp jX = a → m.comp jY = b →
          (∀ z, m (jX (f z) * (jY (g z))⁻¹) = 1) ∧ Coequalisers.N (jX.comp f) (jY.comp g) ≤ m.ker) ∧
        ∃! r : W ⧸ Coequalisers.N (jX.comp f) (jY.comp g) →* T,
          (r.comp (QuotientGroup.mk' _)).comp jX = a ∧
          (r.comp (QuotientGroup.mk' _)).comp jY = b := by
  refine ⟨fun f g jX jY free => ⟨rfl, groupPushout f g jX jY free, trivialGroup f g jX jY free⟩,
    ⟨fun X Y => ⟨_, _, _, freeProduct X Y⟩,
      fun {X Y Z} f g => ⟨_, _, _, groupPushout f g _ _ (freeProduct X Y)⟩, freeFactor⟩,
    fun {X Z Q} f i j one h => ?_, fun f g jX jY _ _ free => groupFactor f g jX jY free⟩
  have zero (z : Z) : j z = 1 := by
    calc
      j z = i (f z) := (DFunLike.congr_fun (congrArg GrpCat.Hom.hom h.comm) z).symm
      _ = 1 := by rw [one (f z), map_one]
  refine ⟨zero, fun two inj => ?_⟩
  obtain ⟨a, b, different⟩ := two
  exact different (inj ((zero a).trans (zero b).symm))

end Groups

end Arche.Lessons.Category.Pushouts
