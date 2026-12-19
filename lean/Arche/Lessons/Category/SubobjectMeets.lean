import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
For cat.receipts.meet and cat.receipts.meet-classes, Lean's `a ≫ f` is the prose `f ∘ a`.
The two legs remain separate even for equal inputs. No vertex needs a point.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SubobjectMeets

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {R S X P : C}

/-- cat.receipts.meet.proof, steps 1–4. A universal commuting square. -/
structure IsPull (r : R ⟶ X) (s : S ⟶ X) (p : P ⟶ R) (q : P ⟶ S) : Prop where
  comm : p ≫ r = q ≫ s
  mediate : ∀ (T : C) (i : T ⟶ R) (j : T ⟶ S), i ≫ r = j ≫ s →
    ∃! u : T ⟶ P, u ≫ p = i ∧ u ≫ q = j

/-- cat.receipts.meet.proof, steps 3–4. Factorisation for arbitrary arrows. -/
def Below {T N : C} (t : T ⟶ X) (n : N ⟶ X) : Prop := ∃ h : T ⟶ N, h ≫ n = t

section Square

variable {r : R ⟶ X} {s : S ⟶ X} {p : P ⟶ R} {q : P ⟶ S}

/-- cat.receipts.meet.proof, step 1. Cancel the opposite side and compare mediators. -/
theorem leg_mono (comm : p ≫ r = q ≫ s)
    (uniq : ∀ (T : C) (a b : T ⟶ P), a ≫ p = b ≫ p → a ≫ q = b ≫ q → a = b)
    (hs : Mono s) : Mono p where
  right_cancellation {T} a b e := by
    have eq : (a ≫ q) ≫ s = (b ≫ q) ≫ s := calc
      _ = (a ≫ p) ≫ r := by rw [Category.assoc, Category.assoc, comm]
      _ = (b ≫ p) ≫ r := by rw [e]
      _ = (b ≫ q) ≫ s := by rw [Category.assoc, Category.assoc, comm]
    exact uniq T a b e (hs.right_cancellation _ _ eq)

/-- cat.receipts.meet.proof, step 1. Both arrows mediate the square induced by a. -/
theorem IsPull.unique (h : IsPull r s p q) (T : C) (a b : T ⟶ P)
    (ep : a ≫ p = b ≫ p) (eq : a ≫ q = b ≫ q) : a = b := by
  have square : (a ≫ p) ≫ r = (a ≫ q) ≫ s := by
    rw [Category.assoc, Category.assoc, h.comm]
  exact (h.mediate T _ _ square).unique ⟨rfl, rfl⟩ ⟨ep.symm, eq.symm⟩

/-- cat.receipts.meet.proof, step 1. Exchange the two legs and their equations. -/
theorem IsPull.swap (h : IsPull r s p q) : IsPull s r q p where
  comm := h.comm.symm
  mediate T j i e := by
    obtain ⟨u, hu, only⟩ := h.mediate T i j e.symm
    exact ⟨u, ⟨hu.2, hu.1⟩, fun v hv => only v ⟨hv.2, hv.1⟩⟩

/-- cat.receipts.meet.proof, step 2. Cancel r and then p. -/
theorem diagonal_mono (hp : Mono p) (hr : Mono r) : Mono (p ≫ r) where
  right_cancellation a b e := by
    rw [← Category.assoc, ← Category.assoc] at e
    exact hp.right_cancellation a b (hr.right_cancellation _ _ e)

/-- cat.receipts.meet.proof, step 3. The left leg gives the first factor. -/
theorem below_left : Below (p ≫ r) r := ⟨p, rfl⟩

/-- cat.receipts.meet.proof, step 3. Commutativity gives the second factor. -/
theorem below_right (comm : p ≫ r = q ≫ s) : Below (p ≫ r) s := ⟨q, comm.symm⟩

/-- cat.receipts.meet.proof, step 4. Existence suffices for any lower bound. -/
theorem greatest (existsMed : ∀ (T : C) (i : T ⟶ R) (j : T ⟶ S), i ≫ r = j ≫ s →
    ∃ u : T ⟶ P, u ≫ p = i ∧ u ≫ q = j) {T : C} {t : T ⟶ X}
    (tr : Below t r) (ts : Below t s) : Below t (p ≫ r) := by
  obtain ⟨i, hi⟩ := tr
  obtain ⟨j, hj⟩ := ts
  obtain ⟨u, hu, _⟩ := existsMed T i j (hi.trans hj.symm)
  refine ⟨u, ?_⟩
  calc
    u ≫ (p ≫ r) = (u ≫ p) ≫ r := (Category.assoc ..).symm
    _ = i ≫ r := by rw [hu]
    _ = t := hi

end Square

/-- cat.receipts.meet.proof, steps 1–4. All three parts of cat.receipts.meet. -/
theorem meet (r : R ⟶ X) (s : S ⟶ X) (p : P ⟶ R) (q : P ⟶ S)
    (hr : Mono r) (hs : Mono s) (h : IsPull r s p q) :
    (Mono p ∧ Mono q ∧ Mono (p ≫ r)) ∧ p ≫ r = q ≫ s ∧
    (Below (p ≫ r) r ∧ Below (p ≫ r) s) ∧
    ∀ (T : C) (t : T ⟶ X), Mono t → Below t r → Below t s → Below t (p ≫ r) := by
  have hp := leg_mono h.comm h.unique hs
  have hq := leg_mono h.swap.comm h.swap.unique hr
  exact ⟨⟨hp, hq, diagonal_mono hp hr⟩, h.comm, ⟨below_left, below_right h.comm⟩,
    fun _ _ _ => greatest (fun T i j e => (h.mediate T i j e).exists)⟩

/-- cat.receipts.meet.proof, steps 3–4 applied to the repeated input. -/
theorem meet_self {r : R ⟶ X} {p q : P ⟶ R} (_hr : Mono r) (h : IsPull r r p q) :
    Below (p ≫ r) r ∧ Below r (p ≫ r) := by
  have rr : Below r r := ⟨𝟙 R, Category.id_comp r⟩
  exact ⟨below_left, greatest (fun T i j e => (h.mediate T i j e).exists) rr rr⟩

/-- cat.receipts.meet-classes.proof, step 1. A representative over X. -/
structure Monic (X : C) where
  source : C
  arrow : source ⟶ X
  mono : Mono arrow

/-- cat.receipts.meet-classes.proof, step 1. Compare representatives by factors. -/
def Monic.Le (a b : Monic X) : Prop := Below a.arrow b.arrow

/-- cat.receipts.meet-classes.proof, steps 1 and 3. Identity factor. -/
theorem Monic.refl (a : Monic X) : a.Le a := ⟨𝟙 _, Category.id_comp _⟩

/-- cat.receipts.meet-classes.proof, step 1. Compose successive factors. -/
theorem Monic.Le.trans {a b c : Monic X} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  obtain ⟨f, hf⟩ := ab
  obtain ⟨g, hg⟩ := bc
  exact ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩

/-- cat.receipts.meet-classes.proof, step 1. Mutual factorisation. -/
@[instance_reducible]
def Monic.setoid (X : C) : Setoid (Monic X) where
  r a b := a.Le b ∧ b.Le a
  iseqv := ⟨fun a => ⟨a.refl, a.refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

attribute [local instance] Monic.setoid

/-- cat.receipts.meet-classes.proof, step 1. Classes of monics. -/
def Sub (X : C) := Quotient (Monic.setoid X)

/-- cat.receipts.meet-classes.proof, step 1. Take a class. -/
def cls (a : Monic X) : Sub X := Quotient.mk (Monic.setoid X) a

/-- cat.receipts.meet-classes.proof, step 1. Compose three factors in each direction. -/
theorem le_congr {a a' b b' : Monic X} (ha : a ≈ a') (hb : b ≈ b') :
    a.Le b ↔ a'.Le b' :=
  ⟨fun e => (ha.2.trans e).trans hb.1, fun e => (ha.1.trans e).trans hb.2⟩

/-- cat.receipts.meet-classes.proof, step 1. Descend the comparison to classes. -/
def Sub.Le : Sub X → Sub X → Prop :=
  Quotient.lift₂ Monic.Le (fun _ _ _ _ ha hb => propext (le_congr ha hb))

/-- cat.receipts.meet-classes.proof, step 1. Test on any representatives. -/
theorem cls_le (a b : Monic X) : Sub.Le (cls a) (cls b) ↔ a.Le b := Iff.rfl

/-- cat.receipts.meet-classes.proof, step 1. Mutual factorisation identifies classes. -/
theorem cls_antisymm {a b : Sub X} (ab : Sub.Le a b) (ba : Sub.Le b a) : a = b := by
  -- Choose representatives and use the defining equivalence.
  obtain ⟨r, rfl⟩ := Quotient.exists_rep a
  obtain ⟨s, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound ⟨ab, ba⟩

/-- cat.receipts.meet-classes.proof, step 2. Package the monic from cat.receipts.meet. -/
def diagonal (r s : Monic X) {p : P ⟶ r.source} {q : P ⟶ s.source}
    (h : IsPull r.arrow s.arrow p q) : Monic X :=
  ⟨P, p ≫ r.arrow, (meet _ _ p q r.mono s.mono h).1.2.2⟩

section Compare

variable {r s r' s' : Monic X} {P' : C}
  {p : P ⟶ r.source} {q : P ⟶ s.source} {p' : P' ⟶ r'.source} {q' : P' ⟶ s'.source}

/-- cat.receipts.meet-classes.proof, step 2. Map the first square into the second. -/
theorem monotone (hr : r.Le r') (hs : s.Le s') (h : IsPull r.arrow s.arrow p q)
    (h' : IsPull r'.arrow s'.arrow p' q') :
    (diagonal r s h).Le (diagonal r' s' h') := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨l, hl⟩ := hs
  have square : (p ≫ k) ≫ r'.arrow = (q ≫ l) ≫ s'.arrow := calc
    _ = p ≫ r.arrow := by rw [Category.assoc, hk]
    _ = q ≫ s.arrow := h.comm
    _ = (q ≫ l) ≫ s'.arrow := by rw [Category.assoc, hl]
  obtain ⟨u, hu, _⟩ := (h'.mediate P _ _ square).exists
  refine ⟨u, ?_⟩
  calc
    u ≫ (p' ≫ r'.arrow) = (u ≫ p') ≫ r'.arrow := (Category.assoc ..).symm
    _ = (p ≫ k) ≫ r'.arrow := by rw [hu]
    _ = p ≫ r.arrow := by rw [Category.assoc, hk]

/-- cat.receipts.meet-classes.proof, step 3. Compare in both directions. -/
theorem independent (hr : r ≈ r') (hs : s ≈ s') (h : IsPull r.arrow s.arrow p q)
    (h' : IsPull r'.arrow s'.arrow p' q') :
    cls (diagonal r s h) = cls (diagonal r' s' h') :=
  Quotient.sound ⟨monotone hr.1 hs.1 h h', monotone hr.2 hs.2 h' h⟩

/-- cat.receipts.meet-classes.proof, step 4. Greatest lower bound on classes. -/
def IsMeet (c a b : Sub X) : Prop :=
  Sub.Le c a ∧ Sub.Le c b ∧ ∀ d, Sub.Le d a → Sub.Le d b → Sub.Le d c

/-- cat.receipts.meet-classes.proof, step 4. Test a representative of the lower bound. -/
theorem cls_meet (h : IsPull r.arrow s.arrow p q) :
    IsMeet (cls (diagonal r s h)) (cls r) (cls s) := by
  obtain ⟨_, _, ⟨left, right⟩, best⟩ := meet _ _ p q r.mono s.mono h
  refine ⟨(cls_le _ _).mpr left, (cls_le _ _).mpr right, ?_⟩
  intro d
  obtain ⟨t, rfl⟩ := Quotient.exists_rep d
  intro tr ts
  exact (cls_le _ _).mpr (best _ _ t.mono ((cls_le t r).mp tr) ((cls_le t s).mp ts))

end Compare

/-- cat.receipts.meet-classes.proof, step 5. A value witnessed by a pullback. -/
def IsValue (a b c : Sub X) : Prop :=
  ∃ (r s : Monic X) (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
    (h : IsPull r.arrow s.arrow p q), cls r = a ∧ cls s = b ∧ c = cls (diagonal r s h)

/-- cat.receipts.meet-classes.proof, step 5. Independence identifies any two values. -/
theorem value_unique {a b c d : Sub X} (hc : IsValue a b c) (hd : IsValue a b d) :
    c = d := by
  obtain ⟨r, s, _, _, _, h, rfl, rfl, rfl⟩ := hc
  obtain ⟨r', s', _, _, _, h', hr, hs, rfl⟩ := hd
  exact independent (Quotient.exact hr.symm) (Quotient.exact hs.symm) h h'

/-- cat.receipts.meet-classes.proof, step 5. Pull back representatives. -/
theorem value_exists (all : ∀ r s : Monic X, ∃ (P : C) (p : P ⟶ r.source)
    (q : P ⟶ s.source), IsPull r.arrow s.arrow p q) (a b : Sub X) :
    ∃ c, IsValue a b c := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep a
  obtain ⟨s, rfl⟩ := Quotient.exists_rep b
  obtain ⟨P, p, q, h⟩ := all r s
  exact ⟨_, r, s, P, p, q, h, rfl, rfl, rfl⟩

/-- cat.receipts.meet-classes.proof, step 5. The prescribed equations force a value. -/
theorem operation_value (all : ∀ r s : Monic X, ∃ (P : C) (p : P ⟶ r.source)
    (q : P ⟶ s.source), IsPull r.arrow s.arrow p q) (op : Sub X → Sub X → Sub X)
    (law : ∀ (r s : Monic X) (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
      (h : IsPull r.arrow s.arrow p q), op (cls r) (cls s) = cls (diagonal r s h))
    (a b : Sub X) : IsValue a b (op a b) := by
  obtain ⟨_, r, s, P, p, q, h, rfl, rfl, _⟩ := value_exists all a b
  exact ⟨r, s, P, p, q, h, rfl, rfl, law r s P p q h⟩

/-- cat.receipts.meet-classes.proof, steps 1–5. All four parts of cat.receipts.meet-classes. -/
theorem meet_classes (X : C) :
    (∀ (r s r' s' : Monic X) (P P' : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
      (p' : P' ⟶ r'.source) (q' : P' ⟶ s'.source)
      (h : IsPull r.arrow s.arrow p q) (h' : IsPull r'.arrow s'.arrow p' q'),
      r.Le r' → s.Le s' → (diagonal r s h).Le (diagonal r' s' h')) ∧
    (∀ (r s r' s' : Monic X) (P P' : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
      (p' : P' ⟶ r'.source) (q' : P' ⟶ s'.source)
      (h : IsPull r.arrow s.arrow p q) (h' : IsPull r'.arrow s'.arrow p' q'),
      r ≈ r' → s ≈ s' → cls (diagonal r s h) = cls (diagonal r' s' h')) ∧
    (∀ (r s : Monic X) (P P' : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
      (p' : P' ⟶ r.source) (q' : P' ⟶ s.source)
      (h : IsPull r.arrow s.arrow p q) (h' : IsPull r.arrow s.arrow p' q'),
      cls (diagonal r s h) = cls (diagonal r s h')) ∧
    (∀ (r s : Monic X) (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
      (h : IsPull r.arrow s.arrow p q), IsMeet (cls (diagonal r s h)) (cls r) (cls s)) ∧
    ((∀ r s : Monic X, ∃ (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source),
      IsPull r.arrow s.arrow p q) →
      ∃! op : Sub X → Sub X → Sub X, ∀ (r s : Monic X) (P : C)
        (p : P ⟶ r.source) (q : P ⟶ s.source) (h : IsPull r.arrow s.arrow p q),
        op (cls r) (cls s) = cls (diagonal r s h)) ∧
    ((∀ r s : Monic X, ∃ (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source),
      IsPull r.arrow s.arrow p q) →
      ∀ op : Sub X → Sub X → Sub X,
        (∀ (r s : Monic X) (P : C) (p : P ⟶ r.source) (q : P ⟶ s.source)
          (h : IsPull r.arrow s.arrow p q), op (cls r) (cls s) = cls (diagonal r s h)) →
        ∀ a b, IsMeet (op a b) a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s r' s' P P' p q p' q' h h' hr hs
    exact monotone hr hs h h'
  · intro r s r' s' P P' p q p' q' h h' hr hs
    exact independent hr hs h h'
  · intro r s P P' p q p' q' h h'
    exact independent ⟨r.refl, r.refl⟩ ⟨s.refl, s.refl⟩ h h'
  · intro r s P p q h
    exact cls_meet h
  · intro all
    let op := fun a b => Classical.choose (value_exists all a b)
    have val (a b) : IsValue a b (op a b) := Classical.choose_spec (value_exists all a b)
    refine ⟨op, ?_, ?_⟩
    · intro r s P p q h
      exact value_unique (val _ _) ⟨r, s, P, p, q, h, rfl, rfl, rfl⟩
    · intro other law
      funext a b
      exact value_unique (operation_value all other law a b) (val a b)
  · intro all op law a b
    obtain ⟨r, s, _, _, _, h, rfl, rfl, e⟩ := operation_value all op law a b
    rw [e]
    exact cls_meet h

universe w

/-- cat.receipts.meet.proof, last paragraph. Disjoint images give an empty vertex. -/
theorem meet_disjoint {R S X P : Type w} {r : R ⟶ X} {s : S ⟶ X}
    {p : P ⟶ R} {q : P ⟶ S} (_hr : Function.Injective r) (_hs : Function.Injective s)
    (disjoint : ∀ a b, r a ≠ s b) (h : IsPull r s p q) : IsEmpty P := by
  -- Any point gives a common image value.
  refine ⟨fun x => disjoint (p x) (q x) ?_⟩
  exact congrArg (fun t : P ⟶ X => t x) h.comm

end Arche.Lessons.Category.SubobjectMeets
