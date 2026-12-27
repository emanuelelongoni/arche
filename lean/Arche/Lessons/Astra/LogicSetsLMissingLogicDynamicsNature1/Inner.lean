import Mathlib
import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Inner
universe u v
variable {A : Type u} {X : Type v}
def Wins (r : A → A → Prop) (P : A → Prop) : Prop :=
  ∃ a, P a ∧ ∀ b, P b → r a b
structure Well (r : A → A → Prop) : Prop where
  trans : ∀ {a b c}, r a b → r b c → r a c
  anti : ∀ {a b}, r a b → r b a → a = b
  least : ∀ P : A → Prop, (∃ a, P a) → Wins r P
variable {r : A → A → Prop}
lemma Well.refl (h : Well r) (a : A) : r a a := by
  obtain ⟨b,e,l⟩ := h.least (· = a) ⟨a,rfl⟩
  subst b
  exact l a rfl
lemma natWell (em : ∀ p : Prop, p ∨ ¬p) : Well (fun a b : ℕ => a ≤ b) := by
  refine ⟨fun h k => Nat.le_trans h k,fun h k => Nat.le_antisymm h k,?_⟩
  rintro P ⟨a,ha⟩
  have bounded (n : ℕ) (ex : ∃ b, b ≤ n ∧ P b) : Wins (fun a b : ℕ => a ≤ b) P := by
    induction n with
    | zero =>
      obtain ⟨b,l,p⟩ := ex
      exact ⟨b,p,fun c _ => Nat.le_trans l (Nat.zero_le c)⟩
    | succ n ih =>
      rcases em (∃ b, b ≤ n ∧ P b) with yes|no
      · exact ih yes
      · obtain ⟨b,l,p⟩ := ex
        exact ⟨b,p,fun c hc => Nat.le_trans l (Nat.lt_of_not_ge fun le => no ⟨c,le,hc⟩)⟩
  exact bounded a ⟨a,Nat.le_refl _,ha⟩
def lex (r : A → A → Prop) : List A → List A → Prop
  | [], _ => True
  | _::_, [] => False
  | x::xs, y::ys => r x y ∧ (x = y → lex r xs ys)

lemma lex_trans (w : Well r) {a b c : List A} (h : lex r a b) (k : lex r b c) :
    lex r a c := by
  induction a generalizing b c with
  | nil => trivial
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim h
    | cons y ys =>
      cases c with
      | nil => exact False.elim k
      | cons z zs =>
        change r x y ∧ (x = y → lex r xs ys) at h
        change r y z ∧ (y = z → lex r ys zs) at k
        refine ⟨w.trans h.1 k.1,fun e => ?_⟩
        subst z
        have eq := w.anti h.1 k.1
        exact ih (h.2 eq) (k.2 eq.symm)

lemma lex_anti (w : Well r) {a b : List A} (h : lex r a b) (k : lex r b a) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => exact False.elim k
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim h
    | cons y ys =>
      change r x y ∧ (x = y → lex r xs ys) at h
      change r y x ∧ (y = x → lex r ys xs) at k
      have e := w.anti h.1 k.1
      exact congrArg₂ List.cons e (ih (h.2 e) (k.2 e.symm))

lemma lex_least (w : Well r) (n : ℕ) (P : List A → Prop) (ex : ∃ a, P a)
    (len : ∀ a, P a → a.length = n) : Wins (lex r) P := by
  induction n generalizing P with
  | zero =>
    obtain ⟨a,ha⟩ := ex
    obtain rfl := List.length_eq_zero_iff.mp (len a ha)
    exact ⟨[],ha,fun _ _ => True.intro⟩
  | succ n ih =>
    obtain ⟨x,hx,min⟩ := w.least (fun x => ∃ xs, P (x::xs)) (by
      obtain ⟨a,ha⟩ := ex
      cases a with
      | nil => exact (Nat.succ_ne_zero _ (len [] ha).symm).elim
      | cons x xs => exact ⟨x,xs,ha⟩)
    obtain ⟨xs,hxs,least⟩ := ih (fun t => P (x::t)) hx
      (fun t ht => Nat.succ.inj (len _ ht))
    refine ⟨x::xs,hxs,?_⟩
    rintro (_|⟨y,ys⟩) hy
    · exact (Nat.succ_ne_zero _ (len [] hy).symm).elim
    · refine ⟨min y ⟨ys,hy⟩,?_⟩
      rintro rfl
      exact least ys hy

def ranked (f : A → ℕ) (r : A → A → Prop) (x y : A) :=
  f x ≤ f y ∧ (f x = f y → r x y)

lemma ranked_well (em : ∀ p : Prop, p ∨ ¬p) (f : A → ℕ)
    (tr : ∀ {a b c}, r a b → r b c → r a c)
    (an : ∀ {a b}, f a = f b → r a b → r b a → a = b)
    (le : ∀ n (P : A → Prop), (∃ a, P a) → (∀ a, P a → f a = n) → Wins r P) :
    Well (ranked f r) := by
  constructor
  · intro a b c h k
    refine ⟨Nat.le_trans h.1 k.1,fun e => ?_⟩
    have eq := Nat.le_antisymm h.1 (k.1.trans_eq e.symm)
    exact tr (h.2 eq) (k.2 (eq.symm.trans e))
  · intro a b h k
    have eq := Nat.le_antisymm h.1 k.1
    exact an eq (h.2 eq) (k.2 eq.symm)
  · rintro P ⟨a,ha⟩
    obtain ⟨n,ex,min⟩ := (natWell em).least (fun n => ∃ b, P b ∧ f b = n)
      ⟨f a,a,ha,rfl⟩
    obtain ⟨b,⟨hb,e⟩,l⟩ := le n (fun b => P b ∧ f b = n) ex (fun _ h => h.2)
    exact ⟨b,hb,fun c hc => ⟨e.trans_le (min _ ⟨c,hc,rfl⟩),fun ec =>
      l c ⟨hc,ec.symm.trans e⟩⟩⟩

abbrev Code (A : Type u) := ℕ × List A

def byCode (r : A → A → Prop) : Code A → Code A → Prop :=
  ranked Prod.fst (fun a b => ranked List.length (lex r) a.2 b.2)

lemma codeWell (em : ∀ p : Prop, p ∨ ¬p) (w : Well r) : Well (byCode r) := by
  have h : Well (ranked List.length (lex r)) :=
    ranked_well em _ (lex_trans w) (fun _ => lex_anti w) (lex_least w)
  refine ranked_well em _ (fun u v => h.trans u v)
    (fun e u v => Prod.ext e (h.anti u v)) ?_
  rintro n P ⟨⟨i,t⟩,ht⟩ len
  obtain rfl : i = n := len _ ht
  obtain ⟨a,ha,l⟩ := h.least (fun a => P (i,a)) ⟨t,ht⟩
  refine ⟨(i,a),ha,?_⟩
  rintro ⟨j,b⟩ hb
  have : j = i := len _ hb
  subst j
  exact l _ hb


def blocks (r : A → A → Prop) (s : X → X → Prop) : A ⊕ X → A ⊕ X → Prop
  | .inl a, .inl b => r a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => s a b

lemma blocksWell (em : ∀ p : Prop, p ∨ ¬p) (w : Well r) {s : X → X → Prop} (v : Well s) :
    Well (blocks r s) := by
  constructor
  · rintro (a|a) (b|b) (c|c) h k
    · exact w.trans h k
    · trivial
    · exact False.elim k
    · trivial
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    · exact v.trans h k
  · rintro (a|a) (b|b) h k
    · exact congrArg Sum.inl (w.anti h k)
    · exact False.elim k
    · exact False.elim h
    · exact congrArg Sum.inr (v.anti h k)
  · intro P ex
    rcases em (∃ a, P (.inl a)) with yes|no
    · obtain ⟨a,ha,min⟩ := w.least _ yes
      exact ⟨.inl a,ha,fun y => by cases y; exact min _; exact fun _ => True.intro⟩
    · obtain ⟨x,hx,min⟩ := v.least (fun x => P (.inr x)) (by
        obtain ⟨a|x,h⟩ := ex
        · exact (no ⟨a,h⟩).elim
        · exact ⟨x,h⟩)
      refine ⟨.inr x,hx,?_⟩
      rintro (a|y) h
      · exact (no ⟨a,h⟩).elim
      · exact min y h

/-- Compare the least codes, without choosing a global inverse to f. -/
def push (r : A → A → Prop) (f : A → X) (x y : X) : Prop :=
  ∀ b, f b = y → ∃ a, f a = x ∧ r a b

lemma pushWell (w : Well r) {f : A → X} (onto : Function.Surjective f) :
    Well (push r f) := by
  constructor
  · intro x y z h k c hc
    obtain ⟨b,hb,l⟩ := k c hc
    obtain ⟨a,ha,m⟩ := h b hb
    exact ⟨a,ha,w.trans m l⟩
  · intro x y h k
    obtain ⟨a,ha,min⟩ := w.least (fun a => f a = x) (onto x)
    obtain ⟨b,hb,l⟩ := k a ha
    obtain ⟨c,hc,m⟩ := h b hb
    exact ha.symm.trans ((congrArg f (w.anti (w.trans (min c hc) m) l)).trans hb)
  · rintro P ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := onto x
    obtain ⟨a,ha,min⟩ := w.least (fun a => P (f a)) ⟨b,hx⟩
    exact ⟨f a,ha,fun _ hy c e => ⟨a,rfl,min c (Eq.mpr (congrArg P e) hy)⟩⟩

/-- Old elements carry their original tags; the other block consists of
formula numbers with finite parameter lists, ordered by number then shortlex. -/
def next (r : A → A → Prop) (i : A → X) (f : Code A → X) :=
  push (blocks r (byCode r)) (Sum.elim i f)

theorem successor (em : ∀ p : Prop, p ∨ ¬p) (w : Well r)
    {i : A → X} (inj : Function.Injective i) {f : Code A → X} (onto : Function.Surjective f) :
    Well (next r i f) ∧ (∀ a b, next r i f (i a) (i b) ↔ r a b) ∧
    (∀ a x, (∀ b, i b ≠ x) → next r i f (i a) x ∧ ¬ next r i f x (i a)) := by
  refine ⟨pushWell (blocksWell em w (codeWell em w)) ?_,?_,?_⟩
  · intro x
    obtain ⟨c,hc⟩ := onto x
    exact ⟨.inr c,hc⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨c|c,e,l⟩ := h (.inl b) rfl
      · obtain rfl : c = a := inj e
        exact l
      · exact False.elim l
    · intro h
      rintro (c|c) e
      · obtain rfl : c = b := inj e
        exact ⟨.inl a,rfl,h⟩
      · exact ⟨.inl a,rfl,True.intro⟩
  · intro a x no
    constructor
    · rintro (c|c) e
      · exact (no c e).elim
      · exact ⟨.inl a,rfl,True.intro⟩
    · intro h
      obtain ⟨c|c,e,l⟩ := h (.inl a) rfl
      · exact no c e
      · exact False.elim l


open Levels

def old {B : ZFSet.{u}} (tr : B.IsTransitive) (b : ↥B) : ↥(Def B) :=
  ⟨b.val,subset_Def tr b.property⟩

/-- External application to the actual set of definable subsets.
The scheme above is choice-free; the external ZFSet representation and its
numbering of formulas are Mathlib constructions in the metatheory. -/
theorem successor_Def {B : ZFSet.{u}} (tr : B.IsTransitive) {o : ↥B → ↥B → Prop} (w : Well o) :
    Well (next o (old tr) (decode B)) ∧
    (∀ a b, next o (old tr) (decode B) (old tr a) (old tr b) ↔ o a b) ∧
    (∀ a x, (∀ b, old tr b ≠ x) → next o (old tr) (decode B) (old tr a) x ∧
      ¬next o (old tr) (decode B) x (old tr a)) :=
  successor (i := old tr) (f := decode B) Classical.em w (fun _ _ e => Subtype.ext (congrArg (fun y : ↥(Def B) => y.val) e)) (surj B)

/-- A limit union of coherent initial segments. Stage relations are false
outside their domains. Every predicate meeting a stage has a least element
among its members in that stage. -/
structure Stage (U : X → Prop) (s : X → X → Prop) : Prop where
  dom : ∀ {a b}, s a b → U a ∧ U b
  trans : ∀ {a b c}, s a b → s b c → s a c
  anti : ∀ {a b}, s a b → s b a → a = b
  least : ∀ P : X → Prop, (∃ a, U a ∧ P a) → Wins s (fun a => U a ∧ P a)

def unionRel {ι : Type*} (s : ι → X → X → Prop) (a b : X) := ∃ i, s i a b

theorem limit {ι : Type*} (em : ∀ p : Prop, p ∨ ¬p) (U : ι → X → Prop)
    (s : ι → X → X → Prop) (well : ∀ i, Stage (U i) (s i))
    (cover : ∀ x, ∃ i, U i x)
    (coherent : ∀ i j a b, U i b → s j a b → s i a b)
    (first : ∀ i j a b, U i a → U j b → ¬U i b → s j a b) :
    Well (unionRel s) ∧ (∀ i a b, U i b → (unionRel s a b ↔ s i a b)) ∧
      ∀ i a b, U i a → ¬U i b → unionRel s a b ∧ ¬unionRel s b a := by
  have agree (i) (a b : X) (h : U i b) : unionRel s a b ↔ s i a b :=
    ⟨fun ⟨j,e⟩ => coherent i j a b h e,fun e => ⟨i,e⟩⟩
  have earlier (i) (a b : X) (ha : U i a) (hb : ¬U i b) :
      unionRel s a b ∧ ¬unionRel s b a := by
    obtain ⟨j,hj⟩ := cover b
    exact ⟨⟨j,first i j a b ha hj hb⟩,fun e => hb ((well i).dom ((agree i b a ha).mp e)).1⟩
  refine ⟨⟨?_,?_,?_⟩,agree,earlier⟩
  · rintro a b c h ⟨i,e⟩
    exact ⟨i,(well i).trans ((agree i a b ((well i).dom e).1).mp h) e⟩
  · rintro a b ⟨i,e⟩ h
    exact (well i).anti e ((agree i b a ((well i).dom e).1).mp h)
  · rintro P ⟨x,hx⟩
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨a,⟨ha,pa⟩,least⟩ := (well i).least P ⟨x,hi,hx⟩
    refine ⟨a,pa,fun b pb => ?_⟩
    rcases em (U i b) with hb|hb
    · exact ⟨i,least b ⟨hb,pb⟩⟩
    · exact (earlier i a b ha hb).1

#print axioms successor
#print axioms limit
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Inner
