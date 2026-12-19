import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Types.Basic
import Arche.Lessons.Category.SubobjectMeets
import Arche.Lessons.Category.Cancellation
import Arche.Lessons.Category.Recursion
import Arche.Lessons.Category.Cues
import Arche.Lessons.Category.Evaluation

/-!
For cat.receipts.detect and the two independence witnesses, Lean's `a ≫ f` is
the prose `f ∘ a`. Only the interpretation of probes as global elements needs terminality.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SeparatingTerminal

open CategoryTheory SubobjectMeets

universe u v

variable {C : Type u} [Category.{v} C]

/-- cat.receipts.separator, definition of a distinguishing probe. -/
def Separator (S : C) : Prop :=
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f ≠ g → ∃ s : S ⟶ X, s ≫ f ≠ s ≫ g

/-- cat.receipts.detect, condition 2 with arbitrary probe object. -/
def Detects (S : C) : Prop :=
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ x : S ⟶ X, x ≫ f = x ≫ g) → f = g

/-- cat.receipts.separator, terminal object for global elements. -/
def Terminal (T : C) : Prop := ∀ X : C, ∃! _f : X ⟶ T, True

/-- cat.receipts.detect.proof, step 1. -/
theorem equal (S : C) : Separator S → Detects S := by
  intro sep X Y f g agree
  by_contra diff
  obtain ⟨s, h⟩ := sep f g diff
  exact h (agree s)

/-- cat.receipts.detect.proof, step 2. -/
theorem separate (S : C) : Detects S → Separator S := by
  intro test X Y f g diff
  by_contra none
  apply diff
  apply test
  intro s
  by_contra h
  exact none ⟨s, h⟩

/-- cat.receipts.detect.proof, step 3. -/
theorem empty (S : C) : Detects S → ∀ X Y : C, IsEmpty (S ⟶ X) → ∀ f g : X ⟶ Y, f = g :=
  fun test _ _ h f g => test f g fun x => (h.false x).elim

/-- cat.receipts.detect.proof, steps 1–3 with the stated terminal hypothesis. -/
theorem detect (T : C) (_ht : Terminal T) : (Separator T ↔ Detects T) ∧
    (Separator T → ∀ X : C, IsEmpty (T ⟶ X) → ∀ (Y : C) (f g : X ⟶ Y), f = g) :=
  ⟨⟨equal T, separate T⟩, fun s X h Y => empty T (equal T s) X Y h⟩

/-- cat.receipts.split.witness, step 1. Thinness makes separation vacuous. -/
theorem parallel_equal : (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f = g) → ∀ S : C, Separator S := by
  intro thin S X Y f g diff
  exact (diff (thin f g)).elim

/-- cat.receipts.degenerate, both clauses used in cat.receipts.detect-assumptions. -/
def Degenerate (D : Type u) [Category.{v} D] : Prop :=
  (∀ X Y : D, ∃! _i : X ≅ Y, True) ∧ ∀ ⦃X Y : D⦄ (f : X ⟶ Y), IsIso f

/-- cat.receipts.detect-assumptions, non-degeneracy paragraph. -/
theorem degenerate_detects : Degenerate C →
    (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f = g) ∧ (∀ S : C, Separator S) ∧ ∀ S : C, Detects S := by
  intro h
  have thin : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f = g := by
    intro X Y f g
    let _ := h.2 f
    let _ := h.2 g
    exact congrArg Iso.hom ((h.1 X Y).unique (y₁ := asIso f) (y₂ := asIso g) trivial trivial)
  exact ⟨thin, parallel_equal thin, fun S => equal S (parallel_equal thin S)⟩

/-- cat.receipts.rest.claim, the hypotheses in list order. -/
structure Rest (D : Type u) [Category.{v} D] where
  one : D
  one_terminal : Terminal one
  void : D
  void_empty : IsEmpty (one ⟶ void)
  prod : D → D → D
  fst : ∀ X Y, prod X Y ⟶ X
  snd : ∀ X Y, prod X Y ⟶ Y
  pair : ∀ X Y S (a : S ⟶ X) (b : S ⟶ Y),
    ∃! w : S ⟶ prod X Y, w ≫ fst X Y = a ∧ w ≫ snd X Y = b
  exp : D → D → D
  ev : ∀ Y Z, prod (exp Y Z) Y ⟶ Z
  curry : ∀ A Y Z (f : prod A Y ⟶ Z), ∃! g : A ⟶ exp Y Z,
    ∃ h : prod A Y ⟶ prod (exp Y Z) Y,
      h ≫ fst _ _ = fst _ _ ≫ g ∧ h ≫ snd _ _ = snd _ _ ∧ h ≫ ev Y Z = f
  pull : ∀ {X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z),
    ∃ (E : D) (p : E ⟶ X) (q : E ⟶ Y), IsPull f g p q
  omega : D
  truth : one ⟶ omega
  classify : ∀ {S X : D} (s : S ⟶ X), Mono s →
    ∃! χ : X ⟶ omega, ∃ t : S ⟶ one, IsPull χ truth s t
  nat : D
  zero : one ⟶ nat
  succ : nat ⟶ nat
  iterate : ∀ Y (j : one ⟶ Y) (k : Y ⟶ Y),
    ∃! w : nat ⟶ Y, zero ≫ w = j ∧ succ ≫ w = w ≫ k
  section_ : ∀ {A B : D} (e : A ⟶ B), Epi e → ∃ r : B ⟶ A, r ≫ e = 𝟙 B

local notation "mkF" => TypeCat.ofHom

variable {X Y Z E : Type u × Type u}

/-- cat.receipts.rest.witness, step 1. -/
theorem coordinates (a b : X ⟶ Y) (c : Y ⟶ Z) :
    (a = b ↔ a.1 = b.1 ∧ a.2 = b.2) ∧ (a ≫ c).1 = a.1 ≫ c.1 ∧
    (a ≫ c).2 = a.2 ≫ c.2 :=
  ⟨⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Prod.ext h.1 h.2⟩, rfl, rfl⟩

/-- cat.receipts.rest.witness, step 1. Pair the unique solutions. -/
theorem unique_pair {A B : Type u} {P : A → Prop} {Q : B → Prop}
    (l : ∃! a, P a) (r : ∃! b, Q b) : ∃! f : A × B, P f.1 ∧ Q f.2 := by
  obtain ⟨a, ha, ua⟩ := l
  obtain ⟨b, hb, ub⟩ := r
  exact ⟨(a,b), ⟨ha,hb⟩, fun f h => Prod.ext (ua _ h.1) (ub _ h.2)⟩

/-- cat.receipts.rest.witness, step 2. Singleton coordinates. -/
theorem singleton (A : Type u) : ∃! _f : A ⟶ PUnit.{u+1}, True :=
  ⟨mkF fun _ => PUnit.unit, trivial, fun _ _ =>
    TypeCat.homEquiv.injective (funext fun _ => Subsingleton.elim _ _)⟩

/-- cat.receipts.rest.witness, step 2. -/
theorem pairs_terminal : Terminal ((PUnit.{u+1}, PUnit.{u+1}) : Type u × Type u) := by
  intro A
  obtain ⟨a, _, ha⟩ := unique_pair (singleton A.1) (singleton A.2)
  exact ⟨a, trivial, fun b _ => ha b ⟨trivial, trivial⟩⟩

/-- cat.receipts.rest.witness, step 2. Evaluate and reconstruct both coordinates. -/
def global (A : Type u × Type u) : (((PUnit.{u+1}, PUnit.{u+1}) : Type u × Type u) ⟶ A) ≃ A.1 × A.2 where
  toFun x := (x.1 PUnit.unit, x.2 PUnit.unit)
  invFun a := (mkF fun _ => a.1, mkF fun _ => a.2)
  left_inv _ := Prod.ext (TypeCat.homEquiv.injective (funext fun _ => rfl))
    (TypeCat.homEquiv.injective (funext fun _ => rfl))
  right_inv _ := rfl

/-- cat.receipts.rest.witness, step 2. -/
theorem pairs_void :
    IsEmpty (((PUnit.{u+1}, PUnit.{u+1}) : Type u × Type u) ⟶
      ((PEmpty.{u+1}, PEmpty.{u+1}) : Type u × Type u)) :=
  ⟨fun x => PEmpty.elim ((global _ x).1)⟩

/-- cat.receipts.rest.witness, step 1. Regroup two equations by coordinate. -/
theorem regroup {A B D F : Type u} {a b : A × B} {c d : D × F} :
    (a.1 = b.1 ∧ c.1 = d.1) ∧ (a.2 = b.2 ∧ c.2 = d.2) ↔ a = b ∧ c = d :=
  ⟨fun h => ⟨Prod.ext h.1.1 h.2.1, Prod.ext h.1.2 h.2.2⟩,
    by rintro ⟨rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩

/-- cat.receipts.rest.witness, step 1. Rewrite a paired predicate. -/
theorem combine {A B : Type u} {P : A → Prop} {Q : B → Prop} {R : A × B → Prop}
    (l : ∃! a, P a) (r : ∃! b, Q b) (e : ∀ f, P f.1 ∧ Q f.2 ↔ R f) :
    ∃! f, R f := by
  obtain ⟨f,h,k⟩ := unique_pair l r
  exact ⟨f, (e f).mp h, fun g hg => k g ((e g).mpr hg)⟩

/-- cat.receipts.rest.witness, step 2. Coordinate products. -/
def product (A B : Type u × Type u) : Type u × Type u := (A.1 × B.1, A.2 × B.2)

/-- cat.receipts.rest.witness, step 2. First projections. -/
def left (A B : Type u × Type u) : product A B ⟶ A := (mkF Prod.fst, mkF Prod.fst)

/-- cat.receipts.rest.witness, step 2. Second projections. -/
def right (A B : Type u × Type u) : product A B ⟶ B := (mkF Prod.snd, mkF Prod.snd)

/-- cat.receipts.rest.witness, step 2. The forced pair in one set. -/
theorem pairSet {A B T : Type u} (a : T ⟶ A) (b : T ⟶ B) :
    ∃! w : T ⟶ A × B, w ≫ mkF Prod.fst = a ∧ w ≫ mkF Prod.snd = b := by
  refine ⟨mkF fun t => (a t, b t), ⟨rfl,rfl⟩, ?_⟩
  rintro w ⟨h,k⟩
  exact TypeCat.homEquiv.injective (funext fun t =>
    Prod.ext (types_congr_hom h t) (types_congr_hom k t))

/-- cat.receipts.rest.witness, step 2. -/
theorem pairs_product (A B T : Type u × Type u) (a : T ⟶ A) (b : T ⟶ B) :
    ∃! w : T ⟶ product A B, w ≫ left A B = a ∧ w ≫ right A B = b := by
  apply combine (pairSet a.1 b.1) (pairSet a.2 b.2)
  intro w
  exact regroup (a := w ≫ left A B) (b := a) (c := w ≫ right A B) (d := b)

/-- cat.receipts.rest.witness, step 2. Function sets. -/
def power (B D : Type u × Type u) : Type u × Type u := (B.1 → D.1, B.2 → D.2)

/-- cat.receipts.rest.witness, step 2. Evaluation. -/
def evaluate (B D : Type u × Type u) : product (power B D) B ⟶ D :=
  (mkF fun p => p.1 p.2, mkF fun p => p.1 p.2)

/-- cat.receipts.rest.witness, step 2. Uniqueness via cat.exponentials.set. -/
theorem pairs_curry (A B D : Type u × Type u) (f : product A B ⟶ D) :
    ∃! g : A ⟶ power B D, ∃ h : product A B ⟶ product (power B D) B,
      h ≫ left _ _ = left _ _ ≫ g ∧ h ≫ right _ _ = right _ _ ∧ h ≫ evaluate B D = f := by
  obtain ⟨g, ⟨l,r⟩, uniq⟩ := unique_pair
    (Evaluation.setReader (A := A.1) (B := B.1) (C := D.1) f.1)
    (Evaluation.setReader (A := A.2) (B := B.2) (C := D.2) f.2)
  refine ⟨(mkF g.1, mkF g.2), ⟨(mkF fun p => (g.1 p.1,p.2), mkF fun p => (g.2 p.1,p.2)),
    rfl, rfl, Prod.ext (TypeCat.homEquiv.injective (funext fun p => l p.1 p.2))
      (TypeCat.homEquiv.injective (funext fun p => r p.1 p.2))⟩, ?_⟩
  rintro k ⟨h,h₁,h₂,he⟩
  have eq : h = (mkF fun p => (k.1 p.1,p.2), mkF fun p => (k.2 p.1,p.2)) :=
    (pairs_product _ _ _ (left A B ≫ k) (right A B)).unique ⟨h₁,h₂⟩ ⟨rfl,rfl⟩
  rw [eq] at he
  have same := uniq (⇑k.1, ⇑k.2) ⟨fun a b => types_congr_hom (congrArg Prod.fst he) (a,b),
    fun a b => types_congr_hom (congrArg Prod.snd he) (a,b)⟩
  exact Prod.ext (TypeCat.homEquiv.injective (congrArg Prod.fst same))
    (TypeCat.homEquiv.injective (congrArg Prod.snd same))

/-- cat.receipts.rest.witness, step 2. Pair mediators for any two pullbacks. -/
theorem joinPull {f : X ⟶ Z} {g : Y ⟶ Z} {p : E ⟶ X} {q : E ⟶ Y}
    (l : IsPull f.1 g.1 p.1 q.1) (r : IsPull f.2 g.2 p.2 q.2) : IsPull f g p q := by
  refine ⟨Prod.ext l.comm r.comm, ?_⟩
  intro T a b h
  apply combine (l.mediate _ a.1 b.1 (congrArg Prod.fst h))
    (r.mediate _ a.2 b.2 (congrArg Prod.snd h))
  intro w
  exact regroup (a := w ≫ p) (b := a) (c := w ≫ q) (d := b)

/-- cat.receipts.rest.witness, step 2. A compatible pair lands in the subtype. -/
theorem pullSet {A B D : Type u} (f : A ⟶ D) (g : B ⟶ D) :
    IsPull f g (mkF fun x : {p : A × B // f p.1 = g p.2} => x.val.1)
      (mkF fun x => x.val.2) := by
  refine ⟨TypeCat.homEquiv.injective (funext fun x => x.property), ?_⟩
  intro T a b h
  refine ⟨mkF fun t => ⟨(a t,b t), types_congr_hom h t⟩, ⟨rfl,rfl⟩, ?_⟩
  rintro w ⟨l,r⟩
  exact TypeCat.homEquiv.injective (funext fun t =>
    Subtype.ext (Prod.ext (types_congr_hom l t) (types_congr_hom r t)))

/-- cat.receipts.rest.witness, step 2. -/
theorem pairs_pull (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (D : Type u × Type u) (p : D ⟶ X) (q : D ⟶ Y), IsPull f g p q := by
  refine ⟨({x : X.1 × Y.1 // f.1 x.1 = g.1 x.2}, {x : X.2 × Y.2 // f.2 x.1 = g.2 x.2}),
    (mkF fun x => x.val.1, mkF fun x => x.val.1),
    (mkF fun x => x.val.2, mkF fun x => x.val.2), ?_⟩
  exact joinPull (pullSet _ _) (pullSet _ _)

/-- cat.receipts.rest.witness, step 2. Lift zero. -/
def start : PUnit.{u+1} ⟶ ULift.{u} ℕ := mkF fun _ => ⟨0⟩

/-- cat.receipts.rest.witness, step 2. Lift successor. -/
def nextNat : ULift.{u} ℕ ⟶ ULift.{u} ℕ := mkF fun n => ⟨n.down.succ⟩

/-- cat.receipts.rest.witness, step 2. Transport cat.recursion.iterator. -/
theorem iterateSet {A : Type u} (j : PUnit.{u+1} ⟶ A) (k : A ⟶ A) :
    ∃! w : ULift.{u} ℕ ⟶ A, start ≫ w = j ∧ nextNat ≫ w = w ≫ k := by
  obtain ⟨v, ⟨z,s⟩, uniq⟩ := Recursion.iterator (j PUnit.unit) k
  refine ⟨mkF fun n => v n.down, ⟨TypeCat.homEquiv.injective (funext fun _ => z),
    TypeCat.homEquiv.injective (funext fun n => s n.down)⟩, ?_⟩
  rintro w ⟨a,b⟩
  have h := uniq (fun n => w ⟨n⟩) ⟨types_congr_hom a PUnit.unit,
    fun n => types_congr_hom b ⟨n⟩⟩
  exact TypeCat.homEquiv.injective (funext fun n => congrFun h n.down)

/-- cat.receipts.rest.witness, step 2. -/
theorem pairs_iterate (A : Type u × Type u)
    (j : ((PUnit.{u+1}, PUnit.{u+1}) : Type u × Type u) ⟶ A) (k : A ⟶ A) :
    ∃! w : ((ULift.{u} ℕ, ULift.{u} ℕ) : Type u × Type u) ⟶ A,
      (start,start) ≫ w = j ∧ (nextNat,nextNat) ≫ w = w ≫ k := by
  apply combine (iterateSet j.1 k.1) (iterateSet j.2 k.2)
  intro w
  change ((ULift.{u} ℕ, ULift.{u} ℕ) : Type u × Type u) ⟶ A at w
  exact regroup (a := (start,start) ≫ w) (b := j) (c := (nextNat,nextNat) ≫ w) (d := w ≫ k)

/-- cat.receipts.rest.witness, step 3. Empty test coordinate. -/
def blank {A : Type u} : PEmpty.{u+1} ⟶ A := mkF PEmpty.elim

/-- cat.receipts.rest.witness, step 3. A forced singleton coordinate. -/
def fixed {A : Type u} : A ⟶ PUnit.{u+1} := mkF fun _ => PUnit.unit

/-- cat.receipts.rest.witness, step 3. Extend tests by empty functions. -/
theorem mono_coordinates (m : X ⟶ Y) (hm : Mono m) :
    Function.Injective m.1 ∧ Function.Injective m.2 := by
  constructor
  · apply (Cancellation.monoSet m.1).mp
    constructor
    intro T a b h
    exact congrArg Prod.fst (hm.right_cancellation (Z := (T, PEmpty.{u+1}))
      (a, blank) (b, blank) (Prod.ext h rfl))
  · apply (Cancellation.monoSet m.2).mp
    constructor
    intro T a b h
    exact congrArg Prod.snd (hm.right_cancellation (Z := (PEmpty.{u+1}, T))
      (blank, a) (blank, b) (Prod.ext rfl h))

/-- cat.receipts.rest.witness, step 3. Extend tests by singleton-valued functions. -/
theorem epi_coordinates (e : X ⟶ Y) (he : Epi e) :
    Function.Surjective e.1 ∧ Function.Surjective e.2 := by
  constructor
  · apply (Cancellation.epiSet e.1).mp
    constructor
    intro T a b h
    exact congrArg Prod.fst (he.left_cancellation (Z := (T, PUnit.{u+1}))
      (a, fixed) (b, fixed) (Prod.ext h rfl))
  · apply (Cancellation.epiSet e.2).mp
    constructor
    intro T a b h
    exact congrArg Prod.snd (he.left_cancellation (Z := (PUnit.{u+1}, T))
      (fixed, a) (fixed, b) (Prod.ext rfl h))

/-- cat.receipts.rest.witness, step 4. Every arrow from the empty set is forced. -/
theorem forced {A : Type u} (a b : PEmpty.{u+1} ⟶ A) : a = b :=
  TypeCat.homEquiv.injective (funext fun x => PEmpty.elim x)

/-- cat.receipts.rest.witness, step 4. Recover each mediator by an empty extension. -/
theorem pull_coordinates (f : X ⟶ Z) (g : Y ⟶ Z) (p : E ⟶ X) (q : E ⟶ Y) :
    IsPull f g p q ↔ IsPull f.1 g.1 p.1 q.1 ∧ IsPull f.2 g.2 p.2 q.2 := by
  refine ⟨fun h => ?_, fun h => joinPull h.1 h.2⟩
  constructor
  · refine ⟨congrArg Prod.fst h.comm, ?_⟩
    intro T a b eq
    obtain ⟨w, ⟨l,r⟩, uniq⟩ := h.mediate (T, PEmpty.{u+1}) (a, blank) (b, blank)
      (Prod.ext eq (forced _ _))
    refine ⟨w.1, ⟨congrArg Prod.fst l, congrArg Prod.fst r⟩, ?_⟩
    rintro z ⟨za,zb⟩
    exact congrArg Prod.fst (uniq (z, blank)
      ⟨Prod.ext za (forced _ _), Prod.ext zb (forced _ _)⟩)
  · refine ⟨congrArg Prod.snd h.comm, ?_⟩
    intro T a b eq
    obtain ⟨w, ⟨l,r⟩, uniq⟩ := h.mediate (PEmpty.{u+1}, T) (blank, a) (blank, b)
      (Prod.ext (forced _ _) eq)
    refine ⟨w.2, ⟨congrArg Prod.snd l, congrArg Prod.snd r⟩, ?_⟩
    rintro z ⟨za,zb⟩
    exact congrArg Prod.snd (uniq (blank, z)
      ⟨Prod.ext (forced _ _) za, Prod.ext (forced _ _) zb⟩)

/-- cat.receipts.rest.witness, step 4. Select yes. -/
def yes : PUnit.{u+1} ⟶ ULift.{u} Bool := mkF fun _ => ⟨true⟩

/-- cat.receipts.rest.witness, step 4. Transport the entire square and its unique lifts. -/
theorem transport {A B : Type u} (s : A ⟶ B) (χ : B ⟶ ULift.{u} Bool) :
    (∃ t : A ⟶ PUnit.{u+1}, IsPull χ yes s t) ↔ Cues.Pulls (⇑s) Cues.yes (fun b => (χ b).down) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun _ => (), funext fun a => congrArg ULift.down (types_congr_hom h.comm a), ?_⟩
    intro T a b eq
    obtain ⟨w, ⟨l,_⟩, uniq⟩ := h.mediate T (mkF a) fixed
      (TypeCat.homEquiv.injective (funext fun x => ULift.ext (congrFun eq x)))
    refine ⟨⇑w, ⟨funext (types_congr_hom l), funext fun _ => Subsingleton.elim _ _⟩, ?_⟩
    rintro z ⟨za,_⟩
    have same := uniq (mkF z) ⟨TypeCat.homEquiv.injective za,
      (singleton T).unique trivial trivial⟩
    exact funext (types_congr_hom same)
  · rintro ⟨t,comm,med⟩
    refine ⟨fixed, TypeCat.homEquiv.injective
      (funext fun x => ULift.ext (congrFun comm x)), ?_⟩
    intro T a b eq
    obtain ⟨w, ⟨l,_⟩, uniq⟩ := med T a (fun _ => ())
      (funext fun x => congrArg ULift.down (types_congr_hom eq x))
    refine ⟨mkF w, ⟨TypeCat.homEquiv.injective l, (singleton T).unique trivial trivial⟩, ?_⟩
    rintro z ⟨za,_⟩
    exact TypeCat.homEquiv.injective (uniq z ⟨funext (types_congr_hom za),
      funext fun _ => Subsingleton.elim _ _⟩)

/-- cat.receipts.rest.witness, step 4. Lift the unique classifying row. -/
theorem classifySet {A B : Type u} (s : A ⟶ B) (hs : Function.Injective s) :
    ∃! χ : B ⟶ ULift.{u} Bool, ∃ t : A ⟶ PUnit.{u+1}, IsPull χ yes s t := by
  obtain ⟨h,uniq⟩ := Cues.classifier hs
  refine ⟨mkF fun b => ⟨Cues.row s b⟩, (transport s _).mpr h, ?_⟩
  intro χ hχ
  have eq := uniq _ ((transport s χ).mp hχ)
  exact TypeCat.homEquiv.injective (funext fun b => ULift.ext (congrFun eq b))

/-- cat.receipts.rest.witness, step 4. Pair the classifying rows. -/
theorem pairs_classify (s : X ⟶ Y) (hs : Mono s) :
    ∃! χ : Y ⟶ ((ULift.{u} Bool, ULift.{u} Bool) : Type u × Type u),
      ∃ t : X ⟶ ((PUnit.{u+1}, PUnit.{u+1}) : Type u × Type u),
      IsPull χ (yes,yes) s t := by
  obtain ⟨l,r⟩ := mono_coordinates s hs
  apply combine (classifySet s.1 l) (classifySet s.2 r)
  intro χ
  change Y ⟶ ((ULift.{u} Bool, ULift.{u} Bool) : Type u × Type u) at χ
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), (pull_coordinates (Y := (PUnit.{u+1}, PUnit.{u+1})) χ (yes,yes) s (a,b)).mpr ⟨ha,hb⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨a,b⟩ := (pull_coordinates (Y := (PUnit.{u+1}, PUnit.{u+1})) χ (yes,yes) s t).mp h
    exact ⟨⟨t.1,a⟩, ⟨t.2,b⟩⟩

/-- cat.receipts.rest.witness, step 5. Choose a preimage in each fibre. -/
theorem pairs_section (e : X ⟶ Y) (he : Epi e) : ∃ r : Y ⟶ X, r ≫ e = 𝟙 Y := by
  obtain ⟨l,r⟩ := epi_coordinates e he
  choose a ha using l
  choose b hb using r
  exact ⟨(mkF a,mkF b), Prod.ext (TypeCat.homEquiv.injective (funext ha))
    (TypeCat.homEquiv.injective (funext hb))⟩

/-- cat.receipts.rest.witness, steps 1–5. All the remaining structure. -/
def pairsRest : Rest (Type u × Type u) where
  one := (PUnit.{u+1}, PUnit.{u+1})
  one_terminal := pairs_terminal
  void := (PEmpty.{u+1}, PEmpty.{u+1})
  void_empty := pairs_void
  prod := product
  fst := left
  snd := right
  pair := pairs_product
  exp := power
  ev := evaluate
  curry := pairs_curry
  pull := pairs_pull
  omega := (ULift.{u} Bool, ULift.{u} Bool)
  truth := (yes, yes)
  classify := pairs_classify
  nat := (ULift.{u} ℕ, ULift.{u} ℕ)
  zero := (start, start)
  succ := (nextNat, nextNat)
  iterate := pairs_iterate
  section_ := pairs_section

/-- cat.receipts.rest.witness, step 6. The second coordinate prevents any global test. -/
theorem fails :
    let A : Type u × Type u := (PUnit.{u+1}, PEmpty.{u+1})
    let B : Type u × Type u := (ULift.{u} Bool, PUnit.{u+1})
    ∃ f g : A ⟶ B, f.1 PUnit.unit = ULift.up true ∧ g.1 PUnit.unit = ULift.up false ∧
      f ≠ g ∧ IsEmpty (pairsRest.one ⟶ A) ∧ ∀ x : pairsRest.one ⟶ A, x ≫ f = x ≫ g := by
  intro A B
  let f : A ⟶ B := (yes, blank)
  let g : A ⟶ B := (mkF fun _ => ⟨false⟩, blank)
  have no : IsEmpty (pairsRest.one ⟶ A) :=
    ⟨fun x => PEmpty.elim (x.2 PUnit.unit)⟩
  refine ⟨f,g,rfl,rfl,?_,no,fun x => (no.false x).elim⟩
  intro eq
  exact (by decide : true ≠ false)
    (congrArg ULift.down (types_congr_hom (congrArg Prod.fst eq) PUnit.unit))

/-- cat.receipts.rest.witness, steps 1–6. Failure of both formulations. -/
theorem rest_fails : ∃ M : Rest (Type u × Type u), M.one = (PUnit, PUnit) ∧
    (∃ (A B : Type u × Type u) (f g : A ⟶ B), f ≠ g ∧ IsEmpty (M.one ⟶ A) ∧
      ∀ x : M.one ⟶ A, x ≫ f = x ≫ g) ∧ ¬ Separator M.one ∧ ¬ Detects M.one := by
  obtain ⟨f,g,_,_,diff,no,agree⟩ := fails.{u}
  have bad : ¬ Detects pairsRest.{u}.one := fun d => diff (d f g agree)
  exact ⟨pairsRest, rfl, ⟨_,_,f,g,diff,no,agree⟩, fun s => bad (equal _ s), bad⟩

/-- cat.receipts.rest.claim, refuted by cat.receipts.rest.witness step 6. -/
theorem rest_claim_false :
    ¬ ∀ (D : Type (u+1)) [Category.{u} D] (M : Rest D), Separator M.one := by
  intro h
  obtain ⟨M,_,_,bad,_⟩ := rest_fails.{u}
  exact bad (h _ M)

/-- cat.receipts.split.witness, steps 1–3 and the final observation about D. -/
theorem split_fails : Terminal true ∧ (∀ ⦃p q : Bool⦄ (a b : p ⟶ q), a = b) ∧
    Separator true ∧ ¬ Degenerate Bool ∧ ∃ f : false ⟶ true, Epi f ∧
    (¬ ∃ r : true ⟶ false, r ≫ f = 𝟙 true) ∧ IsEmpty (true ⟶ false) ∧
    ∀ (q : Bool) (a b : false ⟶ q), a = b := by
  have terminal : Terminal true := by
    intro p
    have le : p ≤ true := by
      cases p
      · exact Bool.false_le _
      · exact le_rfl
    exact ⟨homOfLE le,trivial,fun _ _ => Subsingleton.elim _ _⟩
  have thin : ∀ ⦃p q : Bool⦄ (a b : p ⟶ q), a = b := by
    intro p q a b
    exact Subsingleton.elim a b
  have sep := parallel_equal thin true
  have no : IsEmpty (true ⟶ false) :=
    ⟨fun r => (by decide : ¬ true ≤ false) (leOfHom r)⟩
  have nondeg : ¬ Degenerate Bool := fun d => no.false (d.1 true false).exists.choose.hom
  let f : false ⟶ true := homOfLE (Bool.false_le _)
  have epic : Epi f := by
    constructor
    intro q g h _
    exact thin g h
  have nonsplit : ¬ ∃ r : true ⟶ false, r ≫ f = 𝟙 true := fun h => no.false h.choose
  have out := (detect true terminal).2 sep false no
  exact ⟨terminal,thin,sep,nondeg,f,epic,nonsplit,no,out⟩

/-- cat.receipts.split.claim, refuted by cat.receipts.split.witness steps 1–3. -/
theorem split_claim_false :
    ¬ ∀ (D : Type) [Category.{0} D], ¬ Degenerate D → ∀ T : D, Terminal T → Separator T →
      ∀ {A B : D} (f : A ⟶ B), Epi f → ∃ r : B ⟶ A, r ≫ f = 𝟙 B := by
  intro h
  obtain ⟨term,_,sep,nd,f,epic,bad,_⟩ := split_fails
  exact bad (h Bool nd true term sep f epic)

end Arche.Lessons.Category.SeparatingTerminal
