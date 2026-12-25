import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Basic

/-!
# If every non-empty set carries a group, then the axiom of choice holds

Lean's type theory has a choice axiom, so the implication is proved here as a theorem of ZF would be:
maps are graphs, that is total single-valued relations, a group operation is such a graph, and no
proof in this file uses `Classical.choice`. The law of the excluded middle, which ZF has and which
Lean derives from its choice axiom, is the explicit argument `em`. Hartogs' lemma, which the prose
quotes, is proved here in the same way.
-/

namespace Arche.Lessons.GroupProofs.Order.GroupsGiveChoice

universe u v w

/-! ### Definitions -/

/-- The graph of a map: total and single-valued. -/
def IsMap {A : Type u} {B : Type v} (f : A → B → Prop) : Prop := ∀ a, ∃! b, f a b

/-- An injective graph. -/
def Inj {A : Type u} {B : Type v} (f : A → B → Prop) : Prop :=
  ∀ a a' b, f a b → f a' b → a = a'

/-- The graph `m a b c`, read `ab = c`, of a group operation on `Y`. -/
structure IsGroupGraph {Y : Type u} (m : Y → Y → Y → Prop) : Prop where
  map : ∀ a b, ∃! c, m a b c
  assoc : ∀ a b c p q r, m a b p → m b c q → (m p c r ↔ m a q r)
  one_inv : ∃ e, (∀ a, m e a a ∧ m a e a) ∧ ∀ a, ∃ b, m a b e ∧ m b a e

/-- Every non-empty set admits a group operation. -/
def EverySetAGroup : Prop :=
  ∀ Y : Type u, Nonempty Y → ∃ m : Y → Y → Y → Prop, IsGroupGraph m

/-- The axiom of choice: every family of non-empty sets has a choice function. -/
def Choice : Prop :=
  ∀ (I A : Type u) (F : I → Set A), (∀ i, ∃ a, a ∈ F i) →
    ∃ f : I → A → Prop, IsMap f ∧ ∀ i a, f i a → a ∈ F i

/-- A strict well-order: total, transitive, and every non-empty set has a least element. -/
structure WO {A : Type u} (r : A → A → Prop) : Prop where
  tri : ∀ a b, r a b ∨ a = b ∨ r b a
  trans : ∀ a b c, r a b → r b c → r a c
  least : ∀ S : A → Prop, (∃ a, S a) → ∃ a, S a ∧ ∀ b, S b → ¬ r b a

theorem WO.irrefl {A : Type u} {r : A → A → Prop} (h : WO r) (a : A) : ¬ r a a := by
  obtain ⟨b, hb, l⟩ := h.least (fun x => x = a) ⟨a, rfl⟩
  intro haa
  subst hb
  exact l b rfl haa

/-! ### Comparing points of well-orders -/

section Compare

/-- One step of the comparison of the segments below `a` and below `b`. -/
def Step {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (R : A → B → Prop)
    (a : A) (b : B) : Prop :=
  (∀ a', r a' a → ∃ b', s b' b ∧ R a' b') ∧ ∀ b', s b' b → ∃ a', r a' a ∧ R a' b'

/-- `a` and `b` have the same place in their orders: some relation matches the points below them
step by step. -/
def Same {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (a : A) (b : B) : Prop :=
  ∃ R : A → B → Prop, R a b ∧ ∀ x y, R x y → Step r s R x y

variable {A : Type u} {B : Type v} {C : Type w} {r : A → A → Prop} {s : B → B → Prop}
  {t : C → C → Prop}

theorem same_step {a : A} {b : B} (h : Same r s a b) : Step r s (Same r s) a b := by
  obtain ⟨R, hR, step⟩ := h
  have := step a b hR
  exact ⟨fun a' ha' => (this.1 a' ha').elim fun b' h => ⟨b', h.1, R, h.2, step⟩,
    fun b' hb' => (this.2 b' hb').elim fun a' h => ⟨a', h.1, R, h.2, step⟩⟩

theorem same_of_step {a : A} {b : B} (h : Step r s (Same r s) a b) : Same r s a b := by
  refine ⟨Step r s (Same r s), h, fun x y hxy => ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩⟩
  · obtain ⟨y', hy', e⟩ := hxy.1 x' hx'
    exact ⟨y', hy', same_step e⟩
  · obtain ⟨x', hx', e⟩ := hxy.2 y' hy'
    exact ⟨x', hx', same_step e⟩

theorem same_refl (a : A) : Same r r a a :=
  ⟨fun x y => x = y, rfl, fun x y h => by
    subst h
    exact ⟨fun x' h => ⟨x', h, rfl⟩, fun x' h => ⟨x', h, rfl⟩⟩⟩

theorem same_symm {a : A} {b : B} (h : Same r s a b) : Same s r b a := by
  obtain ⟨R, hR, step⟩ := h
  exact ⟨fun y x => R x y, hR, fun y x h => ⟨(step x y h).2, (step x y h).1⟩⟩

theorem same_trans {a : A} {b : B} {c : C} (h : Same r s a b) (k : Same s t b c) :
    Same r t a c := by
  obtain ⟨R, hR, step⟩ := h
  obtain ⟨S, hS, step'⟩ := k
  refine ⟨fun x z => ∃ y, R x y ∧ S y z, ⟨b, hR, hS⟩, ?_⟩
  rintro x z ⟨y, hxy, hyz⟩
  constructor
  · intro x' hx'
    obtain ⟨y', hy', e⟩ := (step x y hxy).1 x' hx'
    obtain ⟨z', hz', e'⟩ := (step' y z hyz).1 y' hy'
    exact ⟨z', hz', y', e, e'⟩
  · intro z' hz'
    obtain ⟨y', hy', e'⟩ := (step' y z hyz).2 z' hz'
    obtain ⟨x', hx', e⟩ := (step x y hxy).2 y' hy'
    exact ⟨x', hx', y', e, e'⟩

/-- In one well-order a point has the same place only as itself: from `x < y` in the same place one
gets a smaller such `x`, without end. -/
theorem not_same_of_lt (h : WO r) {a b : A} (ab : r a b) : ¬ Same r r a b := by
  intro e
  obtain ⟨x, ⟨y, xy, exy⟩, least⟩ := h.least (fun x => ∃ y, r x y ∧ Same r r x y) ⟨a, b, ab, e⟩
  obtain ⟨x', hx', e'⟩ := (same_step exy).2 x xy
  exact least x' ⟨x, hx', e'⟩ hx'

/-- Of two well-orders, one has all its points matched in the other. -/
theorem all_matched (em : ∀ p : Prop, p ∨ ¬ p) (hr : WO r) (hs : WO s) :
    (∀ a, ∃ b, Same r s a b) ∨ ∀ b, ∃ a, Same r s a b := by
  rcases em (∃ a, ¬ ∃ b, Same r s a b) with ha | ha
  · rcases em (∃ b, ¬ ∃ a, Same r s a b) with hb | hb
    · -- the least points without a match would match each other
      exfalso
      obtain ⟨a, na, la⟩ := hr.least _ ha
      obtain ⟨b, nb, lb⟩ := hs.least _ hb
      apply na
      refine ⟨b, same_of_step ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩⟩
      · rcases em (∃ b, Same r s a' b) with ⟨b', e⟩ | no
        · rcases hs.tri b' b with lt | eq | gt
          · exact ⟨b', lt, e⟩
          · subst eq; exact (nb ⟨a', e⟩).elim
          · obtain ⟨x, _, ex⟩ := (same_step e).2 b gt
            exact (nb ⟨x, ex⟩).elim
        · exact (la a' no ha').elim
      · rcases em (∃ a, Same r s a b') with ⟨a', e⟩ | no
        · rcases hr.tri a' a with lt | eq | gt
          · exact ⟨a', lt, e⟩
          · subst eq; exact (na ⟨b', e⟩).elim
          · obtain ⟨y, _, ey⟩ := (same_step e).1 a gt
            exact (na ⟨y, ey⟩).elim
        · exact (lb b' no hb').elim
    · exact Or.inr fun b => (em _).elim id fun no => (hb ⟨b, no⟩).elim
  · exact Or.inl fun a => (em _).elim id fun no => (ha ⟨a, no⟩).elim

/-- Two points of well-orders are comparable. -/
theorem compare (em : ∀ p : Prop, p ∨ ¬ p) (hr : WO r) (hs : WO s) (a : A) (b : B) :
    (∃ b', s b' b ∧ Same r s a b') ∨ Same r s a b ∨ ∃ a', r a' a ∧ Same r s a' b := by
  rcases all_matched em hr hs with h | h
  · obtain ⟨b', e⟩ := h a
    rcases hs.tri b' b with lt | eq | gt
    · exact Or.inl ⟨b', lt, e⟩
    · subst eq; exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ((same_step e).2 b gt))
  · obtain ⟨a', e⟩ := h b
    rcases hr.tri a' a with lt | eq | gt
    · exact Or.inr (Or.inr ⟨a', lt, e⟩)
    · subst eq; exact Or.inr (Or.inl e)
    · exact Or.inl ((same_step e).1 a gt)

end Compare

/-! ### Hartogs' lemma -/

section Hartogs

/-- A point of a well-ordered subset of `X` with one more element. -/
structure Point (X : Type u) where
  dom : Option X → Prop
  rel : {x // dom x} → {x // dom x} → Prop
  wo : WO rel
  pt : {x // dom x}

variable {X : Type u}

/-- The same point set and order, with another point. -/
def Point.at (c : Point X) (a : {x // c.dom x}) : Point X := ⟨c.dom, c.rel, c.wo, a⟩

/-- Two such points are identified when they have the same place. -/
def pointSetoid (X : Type u) : Setoid (Point X) where
  r c d := Same c.rel d.rel c.pt d.pt
  iseqv := ⟨fun _ => same_refl _, same_symm, same_trans⟩

/-- The well-ordered set of Hartogs' lemma: the places of points. -/
def H (X : Type u) : Type u := Quotient (pointSetoid X)

def cl (c : Point X) : H X := Quotient.mk (pointSetoid X) c

theorem cl_eq {c d : Point X} : cl c = cl d ↔ Same c.rel d.rel c.pt d.pt :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- `v < w` when `v` is the place of a point below a representative of `w`. -/
def lt (v w : H X) : Prop := ∃ (d : Point X) (b : {x // d.dom x}),
  d.rel b d.pt ∧ v = cl (d.at b) ∧ w = cl d

/-- Any representative of the larger place may be used. -/
theorem lt_cl {v : H X} {d : Point X} (h : lt v (cl d)) :
    ∃ b, d.rel b d.pt ∧ v = cl (d.at b) := by
  obtain ⟨d', b', hb', rfl, e⟩ := h
  obtain ⟨b, hb, eb⟩ := (same_step (cl_eq.mp e)).2 b' hb'
  exact ⟨b, hb, cl_eq.mpr (same_symm eb)⟩

theorem lt_wo (em : ∀ p : Prop, p ∨ ¬ p) : WO (lt (X := X)) where
  tri v w := by
    induction v using Quotient.ind with | _ c =>
    induction w using Quotient.ind with | _ d =>
    rcases compare em c.wo d.wo c.pt d.pt with ⟨b, hb, e⟩ | e | ⟨a, ha, e⟩
    · exact Or.inl ⟨d, b, hb, cl_eq.mpr e, rfl⟩
    · exact Or.inr (Or.inl (cl_eq.mpr e))
    · exact Or.inr (Or.inr ⟨c, a, ha, cl_eq.mpr (same_symm e), rfl⟩)
  trans u v w huv hvw := by
    obtain ⟨d, b, hb, rfl, rfl⟩ := hvw
    obtain ⟨a, ha, rfl⟩ := lt_cl huv
    exact ⟨d, a, d.wo.trans _ _ _ ha hb, rfl, rfl⟩
  least S hS := by
    obtain ⟨v, hv⟩ := hS
    induction v using Quotient.ind with | _ c =>
    obtain ⟨a, ha, least⟩ := c.wo.least (fun a => S (cl (c.at a))) ⟨c.pt, hv⟩
    refine ⟨cl (c.at a), ha, fun w hw h => ?_⟩
    obtain ⟨b, hb, rfl⟩ := lt_cl h
    exact least b hw hb

/-- Add a greatest element. -/
def addTop {A : Type u} (r : A → A → Prop) : Option A → Option A → Prop
  | some a, some b => r a b
  | some _, none => True
  | none, _ => False

theorem addTop_wo (em : ∀ p : Prop, p ∨ ¬ p) {A : Type u} {r : A → A → Prop} (h : WO r) :
    WO (addTop r) where
  tri
    | some a, some b => (h.tri a b).elim Or.inl fun k => Or.inr (k.elim (fun e => Or.inl (e ▸ rfl)) Or.inr)
    | some _, none => Or.inl trivial
    | none, some _ => Or.inr (Or.inr trivial)
    | none, none => Or.inr (Or.inl rfl)
  trans
    | some a, some b, some c, hab, hbc => h.trans a b c hab hbc
    | some _, some _, none, _, _ => trivial
    | some _, none, _, _, k => k.elim
    | none, _, _, k, _ => k.elim
  least S hS := by
    rcases em (∃ a, S (some a)) with hs | hs
    · obtain ⟨a, ha, l⟩ := h.least _ hs
      refine ⟨some a, ha, fun b hb k => ?_⟩
      cases b with
      | none => exact k
      | some b => exact l b hb k
    · refine ⟨none, ?_, fun b hb k => ?_⟩
      · obtain ⟨a, ha⟩ := hS
        cases a with
        | none => exact ha
        | some a => exact (hs ⟨a, ha⟩).elim
      · cases b with
        | none => exact k
        | some b => exact hs ⟨b, hb⟩

/-- The order carried to the values of an injective graph. -/
theorem image_wo {A : Type u} {B : Type v} {r : A → A → Prop} (h : WO r) {f : A → B → Prop}
    (hf : IsMap f) (inj : Inj f) :
    WO fun x y : {b // ∃ a, f a b} => ∃ a a', f a x.1 ∧ f a' y.1 ∧ r a a' where
  tri := by
    rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩
    rcases h.tri a b with lt | eq | gt
    · exact Or.inl ⟨a, b, ha, hb, lt⟩
    · subst eq
      exact Or.inr (Or.inl (Subtype.ext ((hf a).unique ha hb)))
    · exact Or.inr (Or.inr ⟨b, a, hb, ha, gt⟩)
  trans := by
    rintro x y z ⟨a, b, ha, hb, ab⟩ ⟨b', c, hb', hc, bc⟩
    have e := inj _ _ _ hb hb'
    subst e
    exact ⟨a, c, ha, hc, h.trans _ _ _ ab bc⟩
  least S hS := by
    obtain ⟨⟨x, a, ha⟩, hx⟩ := hS
    obtain ⟨m, ⟨y, hy, hm⟩, l⟩ :=
      h.least (fun a => ∃ y : {b // ∃ a, f a b}, S y ∧ f a y.1) ⟨a, ⟨x, a, ha⟩, hx, ha⟩
    refine ⟨y, hy, ?_⟩
    rintro z hz ⟨b, b', hb, hb', lt⟩
    have e := inj _ _ _ hb' hm
    subst e
    exact l b ⟨z, hz, hb⟩ lt

/-- A graph with the added elements matched. -/
def withTop {A : Type u} {B : Type v} (i : A → B → Prop) : Option A → Option B → Prop
  | some a, some b => i a b
  | some _, none => False
  | none, some _ => False
  | none, none => True

theorem withTop_map {A : Type u} {B : Type v} {i : A → B → Prop} (hi : IsMap i) :
    IsMap (withTop i) := by
  intro a
  cases a with
  | none =>
    refine ⟨none, trivial, fun y hy => ?_⟩
    cases y with
    | none => rfl
    | some y => exact False.elim hy
  | some w =>
    obtain ⟨x, hx, uniq⟩ := hi w
    refine ⟨some x, hx, fun y hy => ?_⟩
    cases y with
    | none => exact False.elim hy
    | some y => exact congrArg some (uniq y hy)

theorem withTop_inj {A : Type u} {B : Type v} {i : A → B → Prop} (inj : Inj i) :
    Inj (withTop i) := by
  intro a a' b h h'
  cases b with
  | none =>
    cases a with
    | some a => exact False.elim h
    | none =>
      cases a' with
      | some a' => exact False.elim h'
      | none => rfl
  | some b =>
    cases a with
    | none => exact False.elim h
    | some a =>
      cases a' with
      | none => exact False.elim h'
      | some a' => exact congrArg some (inj a a' b h h')

/-- Hartogs' lemma (O3'): no map from `H X` to `X` is injective. Such a map `i` would give a
well-ordered subset of `X` with a greatest element added, in which the point `i(w)` has the place `w`
for every `w`; for the place `w` of the added element this is impossible. -/
theorem hartogs (em : ∀ p : Prop, p ∨ ¬ p) (X : Type u) :
    WO (lt (X := X)) ∧ ¬ ∃ i : H X → X → Prop, IsMap i ∧ Inj i := by
  have wo := lt_wo (X := X) em
  refine ⟨wo, ?_⟩
  rintro ⟨i, hi, inj⟩
  let f := withTop i
  have hf : IsMap f := withTop_map hi
  have finj : Inj f := withTop_inj inj
  let star : Point X := ⟨_, _, image_wo (addTop_wo em wo) hf finj, ⟨none, none, trivial⟩⟩
  -- the point `i(w)` has the place `w`
  have place : ∀ (c : Point X) (y : {x // star.dom x}), f (some (cl c)) y.1 →
      Same c.rel star.rel c.pt y := by
    intro c y hy
    refine ⟨fun a y => f (some (cl (c.at a))) y.1, hy, fun a y hay => ⟨fun a' ha' => ?_, ?_⟩⟩
    · obtain ⟨y', hy', _⟩ := hf (some (cl (c.at a')))
      exact ⟨⟨y', _, hy'⟩, ⟨_, _, hy', hay, (⟨c.at a, a', ha', rfl, rfl⟩ : lt _ _)⟩, hy'⟩
    · rintro y' ⟨v, w, hv, hw, vw⟩
      have e := finj _ _ _ hw hay
      subst e
      cases v with
      | none => exact False.elim vw
      | some v =>
        obtain ⟨a', ha', rfl⟩ := lt_cl (d := c.at a) vw
        exact ⟨a', ha', hv⟩
  obtain ⟨y, hy, _⟩ := hf (some (cl star))
  have e := place star ⟨y, _, hy⟩ hy
  exact not_same_of_lt star.wo (a := ⟨y, _, hy⟩) (b := star.pt)
    ⟨some (cl star), none, hy, trivial, trivial⟩ (same_symm e)

end Hartogs

/-! ### The argument of the prose -/

section Cancel

variable {Y : Type u} {m : Y → Y → Y → Prop}

theorem cancel_left (h : IsGroupGraph m) {a b b' p : Y} (h1 : m a b p) (h2 : m a b' p) : b = b' := by
  obtain ⟨e, one, inv⟩ := h.one_inv
  obtain ⟨c, _, ca⟩ := inv a
  have k1 := (h.assoc c a b e p b ca h1).mp (one b).1
  have k2 := (h.assoc c a b' e p b' ca h2).mp (one b').1
  exact (h.map c p).unique k1 k2

theorem cancel_right (h : IsGroupGraph m) {a a' b p : Y} (h1 : m a b p) (h2 : m a' b p) :
    a = a' := by
  obtain ⟨e, one, inv⟩ := h.one_inv
  obtain ⟨c, bc, _⟩ := inv b
  have k1 := (h.assoc a b c p e a h1 bc).mpr (one a).2
  have k2 := (h.assoc a' b c p e a' h2 bc).mpr (one a').2
  exact (h.map p c).unique k1 k2

end Cancel

section WellOrder

variable {X W : Type u}

/-- The lexicographic order of pairs. -/
def lex (r : W → W → Prop) (p q : W × W) : Prop := r p.1 q.1 ∨ (p.1 = q.1 ∧ r p.2 q.2)

/-- It is a well-ordering: a least first entry, then a least second entry. -/
theorem lex_wo {r : W → W → Prop} (h : WO r) : WO (lex r) where
  tri := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    rcases h.tri a c with lt | eq | gt
    · exact Or.inl (Or.inl lt)
    · subst eq
      rcases h.tri b d with lt | eq | gt
      · exact Or.inl (Or.inr ⟨rfl, lt⟩)
      · subst eq; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, gt⟩))
    · exact Or.inr (Or.inr (Or.inl gt))
  trans := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact Or.inl (h.trans _ _ _ h1 h2)
    · cases h2; exact Or.inl h1
    · cases h1; exact Or.inl h2
    · cases h1; cases h2; exact Or.inr ⟨rfl, h.trans _ _ _ h1' h2'⟩
  least S hS := by
    obtain ⟨⟨w, v⟩, hwv⟩ := hS
    obtain ⟨a, ⟨v', hv'⟩, la⟩ := h.least (fun a => ∃ v, S (a, v)) ⟨w, v, hwv⟩
    obtain ⟨b, hb, lb⟩ := h.least (fun b => S (a, b)) ⟨v', hv'⟩
    refine ⟨(a, b), hb, ?_⟩
    rintro ⟨c, d⟩ hcd (k | ⟨e, k⟩)
    · exact la c ⟨d, hcd⟩ k
    · cases e; exact lb d hcd k

/-- A well-order pulled back along an injective graph. -/
theorem pull_wo {B : Type u} {r : B → B → Prop} (h : WO r) {f : X → B → Prop} (hf : IsMap f)
    (inj : Inj f) : WO fun x y => ∃ p q, f x p ∧ f y q ∧ r p q where
  tri x y := by
    obtain ⟨p, hp, _⟩ := hf x
    obtain ⟨q, hq, _⟩ := hf y
    rcases h.tri p q with lt | eq | gt
    · exact Or.inl ⟨p, q, hp, hq, lt⟩
    · subst eq; exact Or.inr (Or.inl (inj _ _ _ hp hq))
    · exact Or.inr (Or.inr ⟨q, p, hq, hp, gt⟩)
  trans := by
    rintro x y z ⟨p, q, hp, hq, pq⟩ ⟨q', s, hq', hs, qs⟩
    have e := (hf y).unique hq hq'
    subst e
    exact ⟨p, s, hp, hs, h.trans _ _ _ pq qs⟩
  least S hS := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨p, hp, _⟩ := hf x
    obtain ⟨q, ⟨y, hy, hq⟩, l⟩ := h.least (fun p => ∃ x, S x ∧ f x p) ⟨p, x, hx, hp⟩
    refine ⟨y, hy, ?_⟩
    rintro z hz ⟨p', q', hp', hq', lt⟩
    have e := (hf y).unique hq hq'
    subst e
    exact l p' ⟨z, hz, hp'⟩ lt

/-- `w` is the least element of `W` with `xw ∈ W`, and `v = xw`. -/
def leastPair (r : W → W → Prop) (m : X ⊕ W → X ⊕ W → X ⊕ W → Prop) (x : X) (p : W × W) : Prop :=
  m (Sum.inl x) (Sum.inr p.1) (Sum.inr p.2) ∧
    ∀ w v, m (Sum.inl x) (Sum.inr w) (Sum.inr v) → ¬ r w p.1

/-- Left multiplication by `x` cannot send all of `W` into `X`, so there is exactly one such pair. -/
theorem leastPair_map (em : ∀ p : Prop, p ∨ ¬ p) {r : W → W → Prop} (h : WO r)
    (large : ¬ ∃ i : W → X → Prop, IsMap i ∧ Inj i) {m : X ⊕ W → X ⊕ W → X ⊕ W → Prop}
    (hm : IsGroupGraph m) : IsMap (leastPair r m) := by
  intro x
  have some_w : ∃ w v, m (Sum.inl x) (Sum.inr w) (Sum.inr v) := by
    rcases em (∃ w v, m (Sum.inl x) (Sum.inr w) (Sum.inr v)) with yes | no
    · exact yes
    · refine (large ⟨fun w z => m (Sum.inl x) (Sum.inr w) (Sum.inl z), fun w => ?_, ?_⟩).elim
      · obtain ⟨c, hc, uniq⟩ := hm.map (Sum.inl x) (Sum.inr w)
        cases c with
        | inl z => exact ⟨z, hc, fun z' hz' => Sum.inl.inj (uniq _ hz')⟩
        | inr v => exact (no ⟨w, v, hc⟩).elim
      · intro w w' z h1 h2
        exact Sum.inr.inj (cancel_left hm h1 h2)
  obtain ⟨w, ⟨v, hv⟩, l⟩ := h.least _ some_w
  refine ⟨(w, v), ⟨hv, fun w' v' h' => l w' ⟨v', h'⟩⟩, ?_⟩
  rintro ⟨w', v'⟩ ⟨h1, h2⟩
  have e : w' = w := by
    rcases h.tri w' w with lt | eq | gt
    · exact (l w' ⟨v', h1⟩ lt).elim
    · exact eq
    · exact (h2 w v hv gt).elim
  subst e
  have e' : v' = v := Sum.inr.inj ((hm.map _ _).unique h1 hv)
  subst e'
  rfl

/-- `x = v w⁻¹` is determined by the pair. -/
theorem leastPair_inj {r : W → W → Prop} {m : X ⊕ W → X ⊕ W → X ⊕ W → Prop}
    (hm : IsGroupGraph m) : Inj (leastPair r m) := fun _ _ _ h1 h2 =>
  Sum.inl.inj (cancel_right hm h1.1 h2.1)

/-- Every set can be well-ordered. -/
theorem well_order (em : ∀ p : Prop, p ∨ ¬ p) (groups : EverySetAGroup.{u}) (X : Type u) :
    ∃ r : X → X → Prop, WO r := by
  obtain ⟨wo, large⟩ := hartogs em X
  -- `W` is non-empty, since the empty map is injective
  have ne : Nonempty (H X) := (em _).elim id fun no =>
    (large ⟨fun _ _ => False, fun w => (no ⟨w⟩).elim, fun w => (no ⟨w⟩).elim⟩).elim
  obtain ⟨m, hm⟩ := groups (X ⊕ H X) (ne.elim fun w => ⟨Sum.inr w⟩)
  exact ⟨_, pull_wo (lex_wo wo) (leastPair_map em wo large hm) (leastPair_inj hm)⟩

end WellOrder

/-- `grp.order.every-set-a-group.proof-multiply-into-a-well-ordered-part`. A group operation on the
disjoint union of `X` and a well-ordered set too large to inject into `X` embeds `X` into pairs of
elements of that set, so `X` can be well-ordered; the least element of each member of a family is
then a choice function. -/
theorem group_structures_imply_choice (em : ∀ p : Prop, p ∨ ¬ p) :
    EverySetAGroup.{u} → Choice.{u} := by
  intro groups I A F ne
  obtain ⟨r, wo⟩ := well_order em groups A
  refine ⟨fun i a => a ∈ F i ∧ ∀ b, b ∈ F i → ¬ r b a, fun i => ?_, fun i a h => h.1⟩
  obtain ⟨a, ha, l⟩ := wo.least (fun a => a ∈ F i) (ne i)
  refine ⟨a, ⟨ha, l⟩, fun b hb => ?_⟩
  rcases wo.tri b a with lt | eq | gt
  · exact (l b hb.1 lt).elim
  · exact eq
  · exact (hb.2 a ha gt).elim

/-- The graph of the operation of a group is a group operation in the sense used here. -/
theorem graph_of_group (G : Type u) [Group G] : IsGroupGraph fun a b c : G => a * b = c where
  map a b := ⟨a * b, rfl, fun _ h => h.symm⟩
  assoc a b c p q r hp hq := by subst hp; subst hq; rw [mul_assoc]
  one_inv := ⟨1, fun a => ⟨one_mul a, mul_one a⟩, fun a =>
    ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩⟩

end Arche.Lessons.GroupProofs.Order.GroupsGiveChoice
