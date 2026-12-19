import Arche.Lessons.Category.Universal
import Arche.Lessons.Category.Ferry
import Arche.Lessons.Category.CancelRules
import Arche.Lessons.Category.IsomorphismRules
import Arche.Lessons.Category.OneObject

/-!
Certificates for the atoms of ticket 502 in cat.equalisers. In Lean, `f ≫ g` is the prose `g ∘ f`.
An equaliser is `Universal.Equaliser`, the textbook condition "exactly one factor". Mathlib's limits
are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Equalisers

open CategoryTheory Universal
open IsomorphismRules (Inverse isIso_iff)
open OneObject (oneObject)

universe u v w t

/-- cat.equalisers.all. Every pair of parallel arrows has an equaliser. -/
def HasEqualisers (C : Type u) [Category.{v} C] : Prop :=
  ∀ (X Y : C) (f g : X ⟶ Y), ∃ (E : C) (e : E ⟶ X), Equaliser e f g

section
variable {C : Type u} [Category.{v} C]

/-- cat.pullback.cancel, from its certificate `Ferry.cancel`. -/
theorem monic {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Equaliser e f g)
    {Z : C} (j k : Z ⟶ E) (same : j ≫ e = k ≫ e) : j = k :=
  Ferry.cancel (h := f) (k := g) ⟨h.fork, h.mediate⟩ Z j k same

/-! ### Equal arrows, and preorders -/

/-- cat.equalisers.equal-pair.proof, step 1 (equal). -/
theorem equalOfIdentity {X Y : C} {f g : X ⟶ Y} (h : Equaliser (𝟙 X) f g) : f = g := by
  calc
    f = 𝟙 X ≫ f := (Category.id_comp f).symm
    _ = 𝟙 X ≫ g := h.fork
    _ = g := Category.id_comp g

/-- cat.equalisers.equal-pair.proof, step 2 (identity). The only factor of `k` is `k`. -/
theorem identityOfEqual {X Y : C} {f g : X ⟶ Y} (h : f = g) : Equaliser (𝟙 X) f g where
  fork := congrArg (𝟙 X ≫ ·) h
  mediate S k _ := by
    have factor (u : S ⟶ X) : u ≫ 𝟙 X = u := Category.comp_id u
    exact ⟨k, factor k, fun u hu => (factor u).symm.trans hu⟩

/-- cat.equalisers.equal-pair.proof, step 3 (thin). -/
theorem thin (one : ∀ (X Y : C) (f g : X ⟶ Y), f = g) :
    HasEqualisers C ∧ ∀ (X Y : C) (f g : X ⟶ Y), Equaliser (𝟙 X) f g := by
  have each (X Y : C) (f g : X ⟶ Y) : Equaliser (𝟙 X) f g := identityOfEqual (one X Y f g)
  exact ⟨fun X Y f g => ⟨X, 𝟙 X, each X Y f g⟩, each⟩

end

/-- cat.equalisers.equal-pair, both clauses, and the category of any preorder. -/
theorem equalPair (C : Type u) [Category.{v} C] :
    (∀ {X Y : C} (f g : X ⟶ Y), Equaliser (𝟙 X) f g ↔ f = g) ∧
    ((∀ (X Y : C) (f g : X ⟶ Y), f = g) →
      HasEqualisers C ∧ ∀ (X Y : C) (f g : X ⟶ Y), Equaliser (𝟙 X) f g) ∧
    (∀ {P : Type w} (r : P → P → Prop) (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c),
      @HasEqualisers P (Thin.thinCat hr ht).toCategory) :=
  ⟨fun _ _ => ⟨equalOfIdentity, identityOfEqual⟩, thin, fun _ hr ht =>
    letI := (Thin.thinCat hr ht).toCategory
    (thin fun _ _ f g => Thin.ends f g).1⟩

/-! ### A group with one object -/

section Group
variable (P : Type u) [Unique P] (G : Type w) [Group G]

/-- cat.equalisers.group.proof, from 2 to 1 (cancel). Multiply by the inverse on the right. -/
theorem cancelRight {G : Type w} [Group G] {g h x : G} (e : g * x = h * x) : g = h := by
  calc
    g = (g * x) * x⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = (h * x) * x⁻¹ := congrArg (· * x⁻¹) e
    _ = h := by rw [mul_assoc, mul_inv_cancel, mul_one]

/-- cat.equalisers.group, the three equivalent clauses, and the sentences after them. `P` has one
object, and the arrows of `oneObject P G` are the elements of `G`. -/
theorem group :
    letI := (oneObject P G).toCategory
    (∀ (S X Y : P) (x : S ⟶ X) (g h : X ⟶ Y),
      x ≫ g = x ≫ h ↔ (show G from g) * (show G from x) = (show G from h) * (show G from x)) ∧
    (∀ (X Y : P) (g h : X ⟶ Y),
      (g = h ↔ ∃ (S : P) (x : S ⟶ X), x ≫ g = x ≫ h) ∧
      (g = h ↔ ∃ (E : P) (e : E ⟶ X), Equaliser e g h) ∧
      (g ≠ h → (¬ ∃ (S : P) (x : S ⟶ X), x ≫ g = x ≫ h) ∧
        ¬ ∃ (E : P) (e : E ⟶ X), Equaliser e g h)) ∧
    (HasEqualisers P ↔ ∀ g : G, g = 1) := by
  let _ := (oneObject P G).toCategory
  -- From 3 to 2.
  have fork (X Y : P) (g h : X ⟶ Y) :
      (∃ (E : P) (e : E ⟶ X), Equaliser e g h) → ∃ (S : P) (x : S ⟶ X), x ≫ g = x ≫ h :=
    fun ⟨E, e, he⟩ => ⟨E, e, he.fork⟩
  -- From 2 to 1.
  have cancel (X Y : P) (g h : X ⟶ Y) :
      (∃ (S : P) (x : S ⟶ X), x ≫ g = x ≫ h) → g = h :=
    fun ⟨_, _, hx⟩ => cancelRight (G := G) hx
  -- From 1 to 3.
  have identity (X Y : P) (g h : X ⟶ Y) : g = h → ∃ (E : P) (e : E ⟶ X), Equaliser e g h :=
    fun e => ⟨X, 𝟙 X, identityOfEqual e⟩
  refine ⟨fun _ _ _ _ _ _ => Iff.rfl, fun X Y g h => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨fun e => fork X Y g h (identity X Y g h e), cancel X Y g h⟩
  · exact ⟨identity X Y g h, fun e => cancel X Y g h (fork X Y g h e)⟩
  · exact fun ne => ⟨fun k => ne (cancel X Y g h k), fun e => ne (cancel X Y g h (fork X Y g h e))⟩
  -- All equalisers.
  · intro all g
    by_contra ne
    have none : ¬ ∃ (E : P) (e : E ⟶ default), Equaliser e
        (show (default : P) ⟶ default from g) (show (default : P) ⟶ default from (1 : G)) :=
      fun e => ne (cancel _ _ _ _ (fork _ _ _ _ e))
    exact none (all default default _ _)
  · intro trivial X Y g h
    exact identity X Y g h ((trivial g).trans (trivial h).symm)

end Group

/-! ### Epic equalisers -/

section
variable {C : Type u} [Category.{v} C] {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y}

/-- cat.equalisers.epic.proof, step 1 (equal). -/
theorem equalOfEpic (h : Equaliser e f g) (epic : Epi e) : f = g :=
  epic.left_cancellation f g h.fork

/-- cat.equalisers.epic.proof, steps 2 and 3 (right, left). The factor of `1_X` is the inverse. -/
theorem inverseOfEqual (h : Equaliser e f g) (same : f = g) : ∃ u : X ⟶ E, Inverse e u := by
  -- Step 2.
  have fork : 𝟙 X ≫ f = 𝟙 X ≫ g := congrArg (𝟙 X ≫ ·) same
  obtain ⟨u, right, _⟩ := h.mediate X (𝟙 X) fork
  -- Step 3.
  have after : (e ≫ u) ≫ e = 𝟙 E ≫ e := by
    calc
      (e ≫ u) ≫ e = e ≫ (u ≫ e) := Category.assoc _ _ _
      _ = e ≫ 𝟙 X := congrArg (e ≫ ·) right
      _ = e := Category.comp_id e
      _ = 𝟙 E ≫ e := (Category.id_comp e).symm
  have left : e ≫ u = 𝟙 E := monic h _ _ after
  exact ⟨u, left, right⟩

/-- cat.equalisers.epic, the three equivalent clauses and the remark on monic epic arrows. -/
theorem epic :
    (∀ {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y), Equaliser e f g →
      (Epi e ↔ f = g) ∧ (f = g ↔ IsIso e) ∧ (IsIso e ↔ Epi e)) ∧
    (∀ {E X : C} (e : E ⟶ X), Mono e → Epi e → ¬ IsIso e →
      ¬ ∃ (Y : C) (f g : X ⟶ Y), Equaliser e f g) := by
  have one {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Equaliser e f g) : Epi e → f = g :=
    equalOfEpic h
  have two {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Equaliser e f g) : f = g → IsIso e :=
    fun same => (isIso_iff e).mpr (inverseOfEqual h same)
  -- Step 4.
  have three {E X : C} {e : E ⟶ X} : IsIso e → Epi e := fun iso =>
    ((CancelRules.isoCriteria e).2.2 iso).2
  refine ⟨fun e f g h => ⟨⟨one h, fun s => three (two h s)⟩, ⟨two h, fun i => one h (three i)⟩,
    three, fun p => two h (one h p)⟩, ?_⟩
  rintro E X e _ he no ⟨Y, f, g, h⟩
  exact no (two h (one h he))

end

/-- x.cat.equalisers.parallel.solution, parts (a) to (d). -/
theorem parallel :
    (∀ {P : Type u} (r : P → P → Prop) (hr : ∀ a, r a a)
      (ht : ∀ a b c, r a b → r b c → r a c),
      @HasEqualisers P (Thin.thinCat hr ht).toCategory) ∧
    (∀ (P : Type u) [Unique P] (G : Type w) [Group G],
      letI := (oneObject P G).toCategory
      ∀ (X Y : P) (g h : X ⟶ Y), g ≠ h →
        (¬ ∃ (S : P) (x : S ⟶ X), x ≫ g = x ≫ h) ∧
        ¬ ∃ (E : P) (e : E ⟶ X), Equaliser e g h) ∧
    (∀ {C : Type u} [Category.{v} C] {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y), Equaliser e f g →
      Mono e) ∧
    (∀ {C : Type u} [Category.{v} C] {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y), Equaliser e f g →
      Epi e → ∃ u : X ⟶ E, Inverse e u) := by
  refine ⟨(equalPair PUnit.{1}).2.2, fun P _ G _ X Y g h => ((group P G).2.1 X Y g h).2.2, ?_, ?_⟩
  · intro C _ E X Y e f g h
    constructor
    intro Z j k same
    -- The common arrow `m` is a fork, and both `j` and `k` are factors of it.
    have fork : (j ≫ e) ≫ f = (j ≫ e) ≫ g := by
      rw [Category.assoc, h.fork, ← Category.assoc]
    exact (h.mediate Z (j ≫ e) fork).unique rfl same.symm
  · exact fun e f g h he => inverseOfEqual h (equalOfEpic h he)

/-! ### Subsets -/

section Subsets
open Function

/-! `CharacteristicEqualiser.equaliser` proves steps 1 to 3 of cat.cues.classifier.proof-equaliser
with all sets in one universe. Here `S`, `X` and the test sets have independent universes. -/

/-- The map that says yes exactly at the elements of `A`. -/
noncomputable def mark {X : Type v} (A : Set X) : X → Bool := by
  classical exact fun x => decide (x ∈ A)

theorem mark_yes {X : Type v} (A : Set X) (x : X) : mark A x = true ↔ x ∈ A := by
  simp [mark]

/-- The map that says yes everywhere. -/
def top (X : Type v) : X → Bool := fun _ => true

/-- cat.forks.fork for maps of sets, with the test sets in any universe. -/
def SetEqualiser {S : Type u} {X : Type v} {Y : Type t} (s : S → X) (f g : X → Y) : Prop :=
  f ∘ s = g ∘ s ∧ ∀ (R : Type w) (k : R → X), f ∘ k = g ∘ k → ∃! r : R → S, s ∘ r = k

variable {S : Type u} {X : Type v}

/-- cat.equalisers.subset.proof, step 1 (fork), for every map `s`. -/
theorem subsetFork (s : S → X) : mark (Set.range s) ∘ s = top X ∘ s :=
  funext fun d => (mark_yes _ (s d)).mpr ⟨d, rfl⟩

/-- cat.equalisers.subset.proof, step 2 (lands), for every marked set. -/
theorem lands (A : Set X) {R : Type w} (k : R → X) (h : mark A ∘ k = top X ∘ k) (r : R) :
    k r ∈ A :=
  (mark_yes A (k r)).mp (congrFun h r)

/-- cat.equalisers.subset.proof, steps 1 to 4. The test sets lie in any universe. -/
theorem injectionEqualiser (s : S → X) (hs : Injective s) :
    SetEqualiser.{u, v, w} s (mark (Set.range s)) (top X) := by
  refine ⟨subsetFork s, ?_⟩
  intro R k h
  -- Step 3.
  have preimage (r : R) : ∃! d, s d = k r := by
    obtain ⟨d, hd⟩ := lands _ k h r
    exact ⟨d, hd, fun d' h' => hs (h'.trans hd.symm)⟩
  choose r hr _ using preimage
  -- Step 4.
  exact ⟨r, funext hr, fun w hw => funext fun x => hs ((congrFun hw x).trans (hr x).symm)⟩

/-- cat.equalisers.subset, clauses 1 and 2, the sentence on monic arrows and the constant map. The
last two conjuncts are the extreme cases at the end of the proof. -/
theorem subset :
    (∀ {X : Type v} (A : Set X),
      SetEqualiser.{v, v, w} (Subtype.val : A → X) (mark A) (top X)) ∧
    (∀ {S : Type u} {X : Type v} (s : S → X), Injective s →
      SetEqualiser.{u, v, w} s (mark (Set.range s)) (top X)) ∧
    (∀ {S X : Type u} (s : S ⟶ X), Mono s →
      SetEqualiser.{u, u, w} (s : S → X) (mark (Set.range (s : S → X))) (top X)) ∧
    (∀ X : Type v, top X = (fun _ : Unit => true) ∘ fun _ : X => ()) ∧
    (∀ {S : Type u} {X : Type v} (s : S → X), IsEmpty S → ∀ {R : Type w} (k : R → X),
      mark (Set.range s) ∘ k = top X ∘ k → IsEmpty R) ∧
    (∀ {S : Type u} {X : Type v} (s : S → X), Surjective s →
      mark (Set.range s) = top X ∧ ∀ {R : Type w} (k : R → X),
        mark (Set.range s) ∘ k = top X ∘ k) := by
  refine ⟨?_, injectionEqualiser, ?_, fun _ => rfl, ?_, ?_⟩
  · intro X A
    have h := injectionEqualiser.{v, v, w} (Subtype.val : A → X) Subtype.val_injective
    rwa [Subtype.range_coe] at h
  · exact fun s hs => injectionEqualiser _ ((Cancellation.monoSet s).mp hs)
  · intro S X s none R k h
    exact ⟨fun r => (lands _ k h r).elim fun d _ => none.false d⟩
  · intro S X s onto
    have same : mark (Set.range s) = top X := funext fun x => (mark_yes _ x).mpr (onto x)
    exact ⟨same, fun k => congrArg (· ∘ k) same⟩

/-- x.cat.equalisers.subset.solution, parts (a) and (b). The factor is the same rule. -/
theorem subsetSolution {X : Type v} (A : Set X) :
    (∀ {R : Type w} (k : R → X), mark A ∘ k = top X ∘ k → ∀ r, k r ∈ A) ∧
    SetEqualiser.{v, v, w} (Subtype.val : A → X) (mark A) (top X) := by
  have inside {R : Type w} (k : R → X) (h : mark A ∘ k = top X ∘ k) : ∀ r, k r ∈ A := lands A k h
  refine ⟨inside, funext fun d => (mark_yes A d.val).mpr d.property, ?_⟩
  intro R k h
  exact ⟨fun r => ⟨k r, inside k h r⟩, rfl, fun w hw => funext fun r => Subtype.ext (congrFun hw r)⟩

end Subsets

/-- cat.equalisers.all, its examples: equal arrows, sets, a nontrivial group, and no objects. -/
theorem allExamples :
    (∀ {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y), Equaliser (𝟙 X) f f) ∧
    HasEqualisers (Type u) ∧
    (∀ (P : Type u) [Unique P] (G : Type w) [Group G], (∃ g : G, g ≠ 1) →
      ¬ @HasEqualisers P (oneObject P G).toCategory) ∧
    (∀ (C : Type u) [Category.{v} C], IsEmpty C → HasEqualisers C) := by
  refine ⟨fun f => identityOfEqual rfl, ?_, ?_, fun C _ none X => (none.false X).elim⟩
  · intro X Y f g
    have sets := Forks.equaliser (f : X → Y) (g : X → Y)
    refine ⟨{x // f x = g x}, TypeCat.ofHom (Forks.includeRow f g), ?_, ?_⟩
    · ext x
      exact x.property
    · intro S k h
      obtain ⟨r, hr, only⟩ := sets.2 S k (funext fun x => types_congr_hom h x)
      refine ⟨TypeCat.ofHom r, ?_, ?_⟩
      · ext x
        exact congrFun hr x
      · intro w hw
        ext x
        exact congrArg Subtype.val
          (congrFun (only (w : S → _) (funext fun x => types_congr_hom hw x)) x)
  · rintro P _ G _ ⟨g, hg⟩ all
    exact hg ((group P G).2.2.mp all g)

end Arche.Lessons.Category.Equalisers
