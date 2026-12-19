import Arche.Lessons.Category.ArrowsOnly
import Arche.Lessons.Category.CancelRules
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.CategoryTheory.Opposites

/-!
Certificates for the atoms of ticket 478 about truth: the language, the dual of a formula, the
axioms, the opposite category, and the duality principle for sentences true in every category.
Derivations are in `FormalDerivations.lean`.

`Formula n m` is the type of formulas whose free variables are among n object variables and m arrow
variables. Variables are numbered, the last one bound has number 0. So formulas that differ only in
the names of bound variables are equal. As in the prose, `comp f g h` reads "g ∘ f is defined, and
it is h", and `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FormalDuality

open CategoryTheory IsomorphismRules ArrowsOnly

universe u v u' v'

/-! ### The language -/

/-- Object terms: an object variable, or the source or the target of an arrow variable. -/
inductive ObjTerm (n m : ℕ) : Type
  | var (i : Fin n)
  | src (f : Fin m)
  | tar (f : Fin m)

/-- The formulas of cat.duality.language. The only arrow terms are the arrow variables. -/
inductive Formula : ℕ → ℕ → Type
  | eqObj {n m : ℕ} (a b : ObjTerm n m) : Formula n m
  | eqArr {n m : ℕ} (f g : Fin m) : Formula n m
  | ident {n m : ℕ} (f : Fin m) (a : ObjTerm n m) : Formula n m
  | comp {n m : ℕ} (f g h : Fin m) : Formula n m
  | bot {n m : ℕ} : Formula n m
  | and {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  | or {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  | imp {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  | allObj {n m : ℕ} (φ : Formula (n + 1) m) : Formula n m
  | allArr {n m : ℕ} (φ : Formula n (m + 1)) : Formula n m
  | exObj {n m : ℕ} (φ : Formula (n + 1) m) : Formula n m
  | exArr {n m : ℕ} (φ : Formula n (m + 1)) : Formula n m

/-- A sentence has no free variables. -/
abbrev Sentence : Type := Formula 0 0

/-- The usual abbreviation. -/
abbrev Formula.iff {n m : ℕ} (φ ψ : Formula n m) : Formula n m := .and (.imp φ ψ) (.imp ψ φ)

/-! ### The dual of a formula -/

/-- Exchange source and target. -/
def ObjTerm.op {n m : ℕ} : ObjTerm n m → ObjTerm n m
  | .var i => .var i
  | .src f => .tar f
  | .tar f => .src f

/-- cat.duality.dual-formula. Quantifiers and connectives stay in place. -/
def Formula.op : {n m : ℕ} → Formula n m → Formula n m
  | _, _, .eqObj a b => .eqObj a.op b.op
  | _, _, .eqArr f g => .eqArr f g
  | _, _, .ident f a => .ident f a.op
  | _, _, .comp f g h => .comp g f h
  | _, _, .bot => .bot
  | _, _, .and φ ψ => .and φ.op ψ.op
  | _, _, .or φ ψ => .or φ.op ψ.op
  | _, _, .imp φ ψ => .imp φ.op ψ.op
  | _, _, .allObj φ => .allObj φ.op
  | _, _, .allArr φ => .allArr φ.op
  | _, _, .exObj φ => .exObj φ.op
  | _, _, .exArr φ => .exArr φ.op

theorem ObjTerm.op_op {n m : ℕ} (a : ObjTerm n m) : a.op.op = a := by
  cases a <;> rfl

/-- Dualising twice gives back the formula. -/
theorem Formula.op_op {n m : ℕ} (φ : Formula n m) : φ.op.op = φ := by
  induction φ <;> simp_all only [Formula.op, ObjTerm.op_op]

/-! ### Truth -/

/-- Two collections, possibly empty, with two functions and two relations. -/
structure Structure where
  Obj : Type u
  Arrow : Type v
  src : Arrow → Obj
  tar : Arrow → Obj
  Id : Arrow → Obj → Prop
  Comp : Arrow → Arrow → Arrow → Prop

/-- The value of a term. -/
def ObjTerm.eval (S : Structure.{u, v}) {n m : ℕ} (o : Fin n → S.Obj) (a : Fin m → S.Arrow) :
    ObjTerm n m → S.Obj
  | .var i => o i
  | .src f => S.src (a f)
  | .tar f => S.tar (a f)

/-- Truth of a formula under an assignment. A quantifier adds one value at number 0. -/
def Sat (S : Structure.{u, v}) : {n m : ℕ} → Formula n m →
    (Fin n → S.Obj) → (Fin m → S.Arrow) → Prop
  | _, _, .eqObj s t, o, a => s.eval S o a = t.eval S o a
  | _, _, .eqArr f g, _, a => a f = a g
  | _, _, .ident f t, o, a => S.Id (a f) (t.eval S o a)
  | _, _, .comp f g h, _, a => S.Comp (a f) (a g) (a h)
  | _, _, .bot, _, _ => False
  | _, _, .and φ ψ, o, a => Sat S φ o a ∧ Sat S ψ o a
  | _, _, .or φ ψ, o, a => Sat S φ o a ∨ Sat S ψ o a
  | _, _, .imp φ ψ, o, a => Sat S φ o a → Sat S ψ o a
  | _, _, .allObj φ, o, a => ∀ x, Sat S φ (Fin.cons x o) a
  | _, _, .allArr φ, o, a => ∀ x, Sat S φ o (Fin.cons x a)
  | _, _, .exObj φ, o, a => ∃ x, Sat S φ (Fin.cons x o) a
  | _, _, .exArr φ, o, a => ∃ x, Sat S φ o (Fin.cons x a)

/-- The structure of a category: all its objects, and all its arrows with their ends. -/
def ofCategory (C : Type u) [Category.{v} C] : Structure.{u, max u v} where
  Obj := C
  Arrow := Arr C
  src := Arr.src
  tar := Arr.tar
  Id f A := f = Arr.one A
  Comp := IsComp

/-- Truth of a formula in a category. -/
abbrev TrueIn (C : Type u) [Category.{v} C] {n m : ℕ} (φ : Formula n m) (o : Fin n → C)
    (a : Fin m → Arr C) : Prop := Sat (ofCategory C) φ o a

/-- Truth of a sentence in a structure. Nothing has to be assigned. -/
abbrev Holds (S : Structure.{u, v}) (φ : Sentence) : Prop := Sat S φ Fin.elim0 Fin.elim0

/-! ### The axioms -/

/-- Put a universal quantifier in front for every free arrow variable. -/
def closeArr {n : ℕ} : (m : ℕ) → Formula n m → Formula n 0
  | 0, φ => φ
  | m + 1, φ => closeArr m (.allArr φ)

/-- Then one for every free object variable. -/
def closeObj : (n : ℕ) → Formula n 0 → Sentence
  | 0, φ => φ
  | n + 1, φ => closeObj n (.allObj φ)

/-- The sentence for which an open axiom stands. -/
def close {n m : ℕ} (φ : Formula n m) : Sentence := closeObj n (closeArr m φ)

/-- Read out, the universal closure says that the open formula holds for all assignments. -/
theorem holds_close (S : Structure.{u, v}) {n m : ℕ} (φ : Formula n m) :
    Holds S (close φ) ↔ ∀ o a, Sat S φ o a := by
  have arrows : ∀ {n : ℕ} (m : ℕ) (φ : Formula n m) (o : Fin n → S.Obj),
      Sat S (closeArr m φ) o Fin.elim0 ↔ ∀ a, Sat S φ o a := by
    intro n m
    induction m with
    | zero =>
      exact fun φ o => ⟨fun h a => (Subsingleton.elim Fin.elim0 a) ▸ h, fun h => h _⟩
    | succ m ih =>
      intro φ o
      exact (ih _ o).trans ⟨fun h a => Fin.cons_self_tail a ▸ h (Fin.tail a) (a 0),
        fun h a x => h _⟩
  have objects : ∀ (n : ℕ) (φ : Formula n 0),
      Holds S (closeObj n φ) ↔ ∀ o, Sat S φ o Fin.elim0 := by
    intro n
    induction n with
    | zero => exact fun φ => ⟨fun h o => (Subsingleton.elim Fin.elim0 o) ▸ h, fun h => h _⟩
    | succ n ih =>
      intro φ
      exact (ih _).trans ⟨fun h o => Fin.cons_self_tail o ▸ h (Fin.tail o) (o 0),
        fun h o x => h _⟩
  exact (objects n _).trans (forall_congr' fun o => arrows m φ o)

/-- The first axiom of cat.duality.language. The variables f, g, h have the numbers 2, 1, 0. -/
def ax1 : Formula 0 3 := .imp (.comp 2 1 0)
  (.and (.eqObj (.tar 2) (.src 1)) (.and (.eqObj (.src 0) (.src 2)) (.eqObj (.tar 0) (.tar 1))))

/-- f, g are 1, 0. Under the quantifier f, g, h are 2, 1, 0. -/
def ax2 : Formula 0 2 := .imp (.eqObj (.tar 1) (.src 0)) (.exArr (.comp 2 1 0))

/-- f, g, h, h' are 3, 2, 1, 0. -/
def ax3 : Formula 0 4 := .imp (.and (.comp 3 2 1) (.comp 3 2 0)) (.eqArr 1 0)

/-- f, g, k, h, l, m are 5, 4, 3, 2, 1, 0. -/
def ax4 : Formula 0 6 :=
  .imp (.and (.comp 5 4 2) (.comp 4 3 1)) (.iff (.comp 2 3 0) (.comp 5 1 0))

/-- A is 0, and so is i under the quantifier. -/
def ax5 : Formula 1 0 := .exArr (.ident 0 (.var 0))

/-- i is 0 and A is 0. -/
def ax6 : Formula 1 1 :=
  .imp (.ident 0 (.var 0)) (.and (.eqObj (.src 0) (.var 0)) (.eqObj (.tar 0) (.var 0)))

/-- i, f are 1, 0. -/
def ax7 : Formula 0 2 := .imp (.ident 1 (.src 0)) (.comp 1 0 0)

/-- i, f are 1, 0. -/
def ax8 : Formula 0 2 := .imp (.ident 1 (.tar 0)) (.comp 0 1 0)

/-- The list CT. -/
def CT : List Sentence :=
  [close ax1, close ax2, close ax3, close ax4, close ax5, close ax6, close ax7, close ax8]

/-- All axioms are true in `S`. -/
def Models (S : Structure.{u, v}) (Γ : List Sentence) : Prop := ∀ φ ∈ Γ, Holds S φ

/-- The eight axioms, read in a structure. -/
structure Axioms (S : Structure.{u, v}) : Prop where
  ends : ∀ f g h, S.Comp f g h → S.tar f = S.src g ∧ S.src h = S.src f ∧ S.tar h = S.tar g
  exist : ∀ f g, S.tar f = S.src g → ∃ h, S.Comp f g h
  single : ∀ f g h h', S.Comp f g h ∧ S.Comp f g h' → h = h'
  assoc : ∀ f g k h l m, S.Comp f g h ∧ S.Comp g k l → (S.Comp h k m ↔ S.Comp f l m)
  hasId : ∀ A, ∃ i, S.Id i A
  idEnds : ∀ i A, S.Id i A → S.src i = A ∧ S.tar i = A
  idFirst : ∀ i f, S.Id i (S.src f) → S.Comp i f f
  idLast : ∀ i f, S.Id i (S.tar f) → S.Comp f i f

/-- The formulas of CT say what they should. -/
theorem models_iff (S : Structure.{u, v}) : Models S CT ↔ Axioms S := by
  unfold Models CT
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    holds_close]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun f g h => h1 Fin.elim0 ![h, g, f], fun f g => h2 Fin.elim0 ![g, f],
      fun f g h h' => h3 Fin.elim0 ![h', h, g, f], fun f g k h l m c => ?_,
      fun A => h5 ![A] Fin.elim0, fun i A => h6 ![A] ![i], fun i f => h7 Fin.elim0 ![f, i],
      fun i f => h8 Fin.elim0 ![f, i]⟩
    have both := h4 Fin.elim0 ![m, l, h, k, g, f] c
    exact ⟨both.1, both.2⟩
  · intro h
    exact ⟨fun _ a => h.ends (a 2) (a 1) (a 0), fun _ a => h.exist (a 1) (a 0),
      fun _ a => h.single (a 3) (a 2) (a 1) (a 0),
      fun _ a c => ⟨(h.assoc (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) c).1,
        (h.assoc (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) c).2⟩,
      fun o _ => h.hasId (o 0), fun o a => h.idEnds (a 0) (o 0),
      fun _ a => h.idFirst (a 1) (a 0), fun _ a => h.idLast (a 1) (a 0)⟩

/-- `S` is the category `c` on its objects: the arrows of `c` are those of `S` with the same ends,
`Id i A` means that i is the identity arrow of A, and `Comp f g h` that g ∘ f is defined and
equals h. -/
def Describes (S : Structure.{u, v}) (c : Category.{v'} S.Obj) : Prop :=
  ∃ e : Arr S.Obj ≃ S.Arrow, (∀ f, S.src (e f) = f.src ∧ S.tar (e f) = f.tar) ∧
    (∀ i A, S.Id i A ↔ i = e (Arr.one A)) ∧
    (∀ f g h, S.Comp (e f) (e g) (e h) ↔ IsComp f g h)

/-- cat.duality.axioms.proof, step 1 (category). The laws of a category make the axioms true. -/
theorem categoryAxioms (C : Type u) [Category.{v} C] : Axioms (ofCategory C) where
  ends _ _ _ c := IsComp.ends (C := C) c
  exist _ _ e := IsComp.exists (C := C) e
  single _ _ _ _ c := IsComp.single (C := C) c.1 c.2
  assoc f g k h l m c := by
    obtain ⟨gf, kg⟩ := c
    have gf : IsComp f g h := gf
    have kg : IsComp g k l := kg
    -- Both `k ∘ h` and `l ∘ f` are defined, and they are equal.
    have agree : ∃ n, IsComp h k n ∧ IsComp f l n := by
      cases gf with
      | mk f g =>
        cases kg with
        | mk _ k =>
          refine ⟨_, .mk (f ≫ g) k, ?_⟩
          rw [Category.assoc]
          exact .mk f (g ≫ k)
    obtain ⟨n, first, second⟩ := agree
    exact ⟨fun d => IsComp.single first d ▸ second, fun d => IsComp.single second d ▸ first⟩
  hasId A := ⟨(Arr.one (show C from A) : Arr C), rfl⟩
  idEnds i A h := by
    have h : i = Arr.one (C := C) A := h
    subst h
    exact ⟨rfl, rfl⟩
  idFirst i f h := by
    have h : i = Arr.one f.src := h
    subst h
    have c := IsComp.mk (𝟙 f.src) f.hom
    rw [Category.id_comp] at c
    exact c
  idLast i f h := by
    have h : i = Arr.one f.tar := h
    subst h
    have c := IsComp.mk f.hom (𝟙 f.tar)
    rw [Category.comp_id] at c
    exact c

/-- The same step for a structure that is given as a category. -/
theorem describedAxioms (S : Structure.{u, v}) (c : Category.{v'} S.Obj) (d : Describes S c) :
    Axioms S := by
  obtain ⟨e, ends, ids, comps⟩ := d
  have A := categoryAxioms S.Obj
  have src f := (ends f).1
  have tar f := (ends f).2
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨h, rfl⟩ := e.surjective h
    rw [comps, src, src, src, tar, tar, tar]
    exact A.ends f g h
  · intro f g
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [src, tar]
    intro h
    obtain ⟨k, hk⟩ := A.exist f g h
    exact ⟨e k, (comps _ _ _).mpr hk⟩
  · intro f g h h'
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨h, rfl⟩ := e.surjective h
    obtain ⟨h', rfl⟩ := e.surjective h'
    rw [comps, comps]
    exact fun c => congrArg e (A.single f g h h' c)
  · intro f g k h l m
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨h, rfl⟩ := e.surjective h
    obtain ⟨l, rfl⟩ := e.surjective l
    obtain ⟨m, rfl⟩ := e.surjective m
    rw [comps, comps, comps, comps]
    exact A.assoc f g k h l m
  · exact fun A => ⟨e (Arr.one A), (ids _ _).mpr rfl⟩
  · intro i A h
    rw [(ids i A).mp h, src, tar]
    exact ⟨rfl, rfl⟩
  · intro i f
    obtain ⟨f, rfl⟩ := e.surjective f
    rw [ids, src]
    rintro rfl
    exact (comps _ _ _).mpr (A.idFirst _ f rfl)
  · intro i f
    obtain ⟨f, rfl⟩ := e.surjective f
    rw [ids, tar]
    rintro rfl
    exact (comps _ _ _).mpr (A.idLast _ f rfl)

/-- cat.duality.axioms.proof, step 2 (structure). Identity arrows are unique. -/
theorem Axioms.oneId {S : Structure.{u, v}} (h : Axioms S) {i j : S.Arrow} {A : S.Obj}
    (hi : S.Id i A) (hj : S.Id j A) : i = j := by
  have first : S.Comp i j i := h.idLast j i ((h.idEnds i A hi).2.symm ▸ hj)
  have second : S.Comp i j j := h.idFirst i j ((h.idEnds j A hj).1.symm ▸ hi)
  exact h.single i j i j ⟨first, second⟩

/-- The arrows with given ends. -/
def Between (S : Structure.{u, v}) (A B : S.Obj) : Type v := {f : S.Arrow // S.src f = A ∧ S.tar f = B}

/-- The composite that axioms 2 and 3 provide, with the ends that axiom 1 gives. -/
noncomputable def Axioms.after {S : Structure.{u, v}} (h : Axioms S) {A B D : S.Obj}
    (f : Between S A B) (g : Between S B D) : Between S A D :=
  let c := h.exist f.1 g.1 (f.2.2.trans g.2.1.symm)
  ⟨c.choose, (h.ends _ _ _ c.choose_spec).2.1.trans f.2.1,
    (h.ends _ _ _ c.choose_spec).2.2.trans g.2.2⟩

theorem Axioms.afterComp {S : Structure.{u, v}} (h : Axioms S) {A B D : S.Obj}
    (f : Between S A B) (g : Between S B D) : S.Comp f.1 g.1 (h.after f g).1 :=
  (h.exist f.1 g.1 (f.2.2.trans g.2.1.symm)).choose_spec

/-- The category that the axioms give, step 2. -/
@[reducible] noncomputable def Axioms.cat {S : Structure.{u, v}} (h : Axioms S) :
    Category.{v} S.Obj where
  Hom := Between S
  id A := ⟨(h.hasId A).choose, h.idEnds _ _ (h.hasId A).choose_spec⟩
  comp := h.after
  id_comp {A _} f := Subtype.ext (h.single _ _ _ _ ⟨h.afterComp _ f,
    h.idFirst _ _ (f.2.1.symm ▸ (h.hasId A).choose_spec)⟩)
  comp_id {_ B} f := Subtype.ext (h.single _ _ _ _ ⟨h.afterComp f _,
    h.idLast _ _ (f.2.2.symm ▸ (h.hasId B).choose_spec)⟩)
  assoc f g k := Subtype.ext (by
    -- `m = k ∘ (g ∘ f)`, and axiom 4 gives `Comp f (k ∘ g) m`.
    have moved : S.Comp f.1 (h.after g k).1 (h.after (h.after f g) k).1 :=
      (h.assoc _ _ _ _ _ _ ⟨h.afterComp f g, h.afterComp g k⟩).1 (h.afterComp (h.after f g) k)
    exact h.single _ _ _ _ ⟨moved, h.afterComp f (h.after g k)⟩)

/-- The arrows of this category are those of `S`. -/
noncomputable def Axioms.arrows {S : Structure.{u, v}} (h : Axioms S) :
    @Arr S.Obj h.cat ≃ S.Arrow :=
  letI : Category.{v} S.Obj := h.cat
  { toFun := fun f => (show Between S f.src f.tar from f.hom).1
    invFun := fun f => ⟨S.src f, S.tar f, (show Between S _ _ from ⟨f, rfl, rfl⟩)⟩
    left_inv := by
      rintro ⟨A, B, f⟩
      obtain ⟨f, rfl, rfl⟩ := (show Between S A B from f)
      rfl
    right_inv := fun _ => rfl }

/-- cat.duality.axioms.proof, step 2 (structure). -/
theorem axiomsDescribe {S : Structure.{u, v}} (h : Axioms S) : Describes S h.cat := by
  let _ : Category.{v} S.Obj := h.cat
  have ends : ∀ f : Arr S.Obj, S.src (h.arrows f) = f.src ∧ S.tar (h.arrows f) = f.tar :=
    fun f => (show Between S _ _ from f.hom).2
  have composes : ∀ {f g k : Arr S.Obj}, IsComp f g k →
      S.Comp (h.arrows f) (h.arrows g) (h.arrows k) := by
    intro f g k c
    cases c with
    | mk f g => exact h.afterComp f g
  refine ⟨h.arrows, ends, fun i A => ⟨fun hi => ?_, ?_⟩, fun f g k => ⟨fun c => ?_, composes⟩⟩
  · exact h.oneId hi (h.hasId A).choose_spec
  · rintro rfl
    exact (h.hasId A).choose_spec
  · have meet : f.tar = g.src := by
      rw [← (ends f).2, ← (ends g).1]
      exact (h.ends _ _ _ c).1
    obtain ⟨k', d⟩ := IsComp.exists meet
    have same : k' = k := h.arrows.injective (h.single _ _ _ _ ⟨composes d, c⟩)
    exact same ▸ d

/-! ### The duals of the axioms -/

/-- Rename the arrow variables. Only quantifier-free parts and one `∃` occur in the axioms. -/
def liftVar {m m' : ℕ} (ρ : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  Fin.cons 0 (fun i => (ρ i).succ)

/-- Put variables for variables, of both sorts. -/
def ObjTerm.ren {n m n' m' : ℕ} (τ : Fin n → Fin n') (ρ : Fin m → Fin m') :
    ObjTerm n m → ObjTerm n' m'
  | .var i => .var (τ i)
  | .src f => .src (ρ f)
  | .tar f => .tar (ρ f)

/-- Rename the free variables of a formula. -/
def Formula.ren : {n m n' m' : ℕ} → (Fin n → Fin n') → (Fin m → Fin m') →
    Formula n m → Formula n' m'
  | _, _, _, _, τ, ρ, .eqObj a b => .eqObj (a.ren τ ρ) (b.ren τ ρ)
  | _, _, _, _, _, ρ, .eqArr f g => .eqArr (ρ f) (ρ g)
  | _, _, _, _, τ, ρ, .ident f a => .ident (ρ f) (a.ren τ ρ)
  | _, _, _, _, _, ρ, .comp f g h => .comp (ρ f) (ρ g) (ρ h)
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, τ, ρ, .and φ ψ => .and (φ.ren τ ρ) (ψ.ren τ ρ)
  | _, _, _, _, τ, ρ, .or φ ψ => .or (φ.ren τ ρ) (ψ.ren τ ρ)
  | _, _, _, _, τ, ρ, .imp φ ψ => .imp (φ.ren τ ρ) (ψ.ren τ ρ)
  | _, _, _, _, τ, ρ, .allObj φ => .allObj (φ.ren (liftVar τ) ρ)
  | _, _, _, _, τ, ρ, .allArr φ => .allArr (φ.ren τ (liftVar ρ))
  | _, _, _, _, τ, ρ, .exObj φ => .exObj (φ.ren (liftVar τ) ρ)
  | _, _, _, _, τ, ρ, .exArr φ => .exArr (φ.ren τ (liftVar ρ))

/-- The harmless changes: turn an equation round and reorder a conjunction, anywhere below the
connectives. Exchanging the two sides of `↔` is a reordering, since `↔` abbreviates a conjunction
of two implications. -/
inductive Harmless : {n m : ℕ} → Formula n m → Formula n m → Prop
  | refl {n m : ℕ} (φ : Formula n m) : Harmless φ φ
  | turn {n m : ℕ} (a b : ObjTerm n m) : Harmless (.eqObj a b) (.eqObj b a)
  | turnArr {n m : ℕ} (f g : Fin m) : Harmless (.eqArr f g : Formula n m) (.eqArr g f)
  | swap {n m : ℕ} {φ φ' ψ ψ' : Formula n m} : Harmless φ φ' → Harmless ψ ψ' →
      Harmless (.and φ ψ) (.and ψ' φ')
  | and {n m : ℕ} {φ φ' ψ ψ' : Formula n m} : Harmless φ φ' → Harmless ψ ψ' →
      Harmless (.and φ ψ) (.and φ' ψ')
  | imp {n m : ℕ} {φ φ' ψ ψ' : Formula n m} : Harmless φ φ' → Harmless ψ ψ' →
      Harmless (.imp φ ψ) (.imp φ' ψ')

/-- Axioms 2 and 3: the names f and g are exchanged. -/
def swapLast : Fin 2 → Fin 2 := ![1, 0]
/-- In axiom 1 the names f and g are exchanged, and h stays. -/
def swapEnds1 : Fin 3 → Fin 3 := ![0, 2, 1]
/-- In axiom 3 the names f and g are exchanged, and h and h' stay. -/
def swapEnds3 : Fin 4 → Fin 4 := ![0, 1, 3, 2]
/-- In axiom 4 f is exchanged with k and h with l, and g and m stay. -/
def swapEnds4 : Fin 6 → Fin 6 := ![0, 2, 1, 5, 4, 3]

/-- cat.duality.axioms.proof, step 3 (duals). After renaming, the dual of each axiom is an axiom up
to harmless changes, and axioms 7 and 8 change places. -/
theorem dualAxioms :
    Harmless (ax1.op.ren id swapEnds1) ax1 ∧ Harmless (ax2.op.ren id swapLast) ax2 ∧
    ax3.op.ren id swapEnds3 = ax3 ∧ Harmless (ax4.op.ren id swapEnds4) ax4 ∧
    ax5.op = ax5 ∧ Harmless ax6.op ax6 ∧ ax7.op = ax8 ∧ ax8.op = ax7 :=
  ⟨.imp (.refl _) (.and (.turn _ _) (.swap (.refl _) (.refl _))),
    .imp (.turn _ _) (.refl _), rfl, .imp (.swap (.refl _) (.refl _)) (.swap (.refl _) (.refl _)),
    rfl, .imp (.refl _) (.swap (.refl _) (.refl _)), rfl, rfl⟩

/-- The renamings are permutations of the names. -/
theorem renamings : Function.Bijective swapLast ∧ Function.Bijective swapEnds1 ∧
    Function.Bijective swapEnds3 ∧ Function.Bijective swapEnds4 := by
  unfold swapLast swapEnds1 swapEnds3 swapEnds4
  decide

/-- cat.duality.axioms, both parts. -/
theorem axiomsTheorem :
    (∀ S : Structure.{u, v}, Models S CT ↔ ∃ c : Category.{v} S.Obj, Describes S c) ∧
    (∀ (C : Type u) [c : Category.{v} C], Describes (ofCategory C) c ∧ Models (ofCategory C) CT) ∧
    (Harmless (ax1.op.ren id swapEnds1) ax1 ∧ Harmless (ax2.op.ren id swapLast) ax2 ∧
      ax3.op.ren id swapEnds3 = ax3 ∧ Harmless (ax4.op.ren id swapEnds4) ax4 ∧
      ax5.op = ax5 ∧ Harmless ax6.op ax6 ∧ ax7.op = ax8 ∧ ax8.op = ax7) ∧
    (Function.Bijective swapLast ∧ Function.Bijective swapEnds1 ∧
      Function.Bijective swapEnds3 ∧ Function.Bijective swapEnds4) :=
  ⟨fun S => (models_iff S).trans ⟨fun h => ⟨h.cat, axiomsDescribe h⟩,
      fun ⟨c, d⟩ => describedAxioms S c d⟩,
    fun C _ => ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩,
      (models_iff _).mpr (categoryAxioms C)⟩, dualAxioms, renamings⟩

/-! ### The opposite category -/

section Opposite
variable (C : Type u) [Category.{v} C]

/-- The arrow `f★` of the opposite category. -/
def star {C : Type u} [Category.{v} C] (f : Arr C) : Arr Cᵒᵖ := ⟨.op f.tar, .op f.src, f.hom.op⟩

theorem star_surjective : Function.Surjective (star (C := C)) :=
  fun ⟨⟨B⟩, ⟨A⟩, f⟩ => ⟨⟨A, B, f.unop⟩, rfl⟩

theorem star_injective : Function.Injective (star (C := C)) := by
  rintro ⟨A, B, f⟩ ⟨A', B', f'⟩ h
  obtain ⟨hB, hA, hf⟩ := Arr.mk.inj h
  cases hB
  cases hA
  cases Quiver.Hom.op_inj (eq_of_heq hf)
  rfl

/-- cat.duality.opposite-reading.proof, step 1 (terms). -/
theorem termReading {n m : ℕ} (t : ObjTerm n m) (o : Fin n → C) (a : Fin m → Arr C) :
    t.eval (ofCategory Cᵒᵖ) (fun i => .op (o i)) (fun f => star (a f)) =
      Opposite.op (t.op.eval (ofCategory C) o a) := by
  cases t <;> rfl

/-- The decisive atomic formula of step 2: in the opposite, `g★ ∘ f★ = (f ∘ g)★`. -/
theorem compReading (f g h : Arr C) : IsComp (star f) (star g) (star h) ↔ IsComp g f h := by
  constructor
  · intro c
    obtain ⟨A, B, f⟩ := f
    obtain ⟨B', D, g⟩ := g
    obtain rfl : A = D := Opposite.op_injective c.ends.1
    have d : IsComp (star ⟨A, B, f⟩) (star ⟨B', A, g⟩) (star ⟨B', B, g ≫ f⟩) :=
      IsComp.mk f.op g.op
    rw [star_injective C (c.single d)]
    exact .mk g f
  · intro c
    cases c with
    | mk g f => exact IsComp.mk f.op g.op

theorem identReading (f : Arr C) (A : C) : star f = Arr.one (Opposite.op A) ↔ f = Arr.one A :=
  ⟨fun h => star_injective C h, fun h => h ▸ rfl⟩

/-- cat.duality.opposite-reading, first form. The induction is steps 2 and 3. -/
theorem reading {n m : ℕ} (φ : Formula n m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn Cᵒᵖ φ (fun i => .op (o i)) (fun f => star (a f)) ↔ TrueIn C φ.op o a := by
  have obj {n : ℕ} (x : C) (o : Fin n → C) : (Fin.cons (Opposite.op x) fun i => Opposite.op (o i) :
      Fin (n + 1) → Cᵒᵖ) = fun i => Opposite.op ((Fin.cons x o : Fin (n + 1) → C) i) := by
    funext i
    cases i using Fin.cases <;> rfl
  have arrow {m : ℕ} (x : Arr C) (a : Fin m → Arr C) : (Fin.cons (star x) fun f => star (a f) :
      Fin (m + 1) → Arr Cᵒᵖ) = fun f => star ((Fin.cons x a : Fin (m + 1) → Arr C) f) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction φ with
  -- Step 2 (atomic).
  | eqObj s t =>
    change _ = _ ↔ _ = _
    rw [termReading, termReading]
    exact ⟨fun h => Opposite.op_injective h, fun h => congrArg _ h⟩
  | eqArr f g => exact ⟨fun h => star_injective C h, fun h => congrArg star h⟩
  | ident f t =>
    change star (a f) = Arr.one _ ↔ a f = Arr.one _
    rw [termReading]
    exact identReading C _ _
  | comp f g h => exact compReading C _ _ _
  -- Step 3 (induction).
  | bot => exact Iff.rfl
  | and φ ψ hφ hψ => exact and_congr (hφ o a) (hψ o a)
  | or φ ψ hφ hψ => exact or_congr (hφ o a) (hψ o a)
  | imp φ ψ hφ hψ => exact imp_congr (hφ o a) (hψ o a)
  | allObj φ ih =>
    constructor
    · intro h x
      exact (ih _ a).mp (obj x o ▸ h (.op x))
    · rintro h ⟨x⟩
      exact (obj x o).symm ▸ (ih _ a).mpr (h x)
  | allArr φ ih =>
    constructor
    · intro h x
      exact (ih o _).mp (arrow x a ▸ h (star x))
    · intro h y
      obtain ⟨x, rfl⟩ := star_surjective C y
      exact (arrow x a).symm ▸ (ih o _).mpr (h x)
  | exObj φ ih =>
    constructor
    · rintro ⟨⟨x⟩, h⟩
      exact ⟨x, (ih _ a).mp (obj x o ▸ h)⟩
    · rintro ⟨x, h⟩
      exact ⟨.op x, (obj x o).symm ▸ (ih _ a).mpr h⟩
  | exArr φ ih =>
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := star_surjective C y
      exact ⟨x, (ih o _).mp (arrow x a ▸ h)⟩
    · rintro ⟨x, h⟩
      exact ⟨star x, (arrow x a).symm ▸ (ih o _).mpr h⟩

/-- cat.duality.opposite-reading, both forms. Step 4 (twice) gives the second. -/
theorem oppositeReading {n m : ℕ} (φ : Formula n m) (o : Fin n → C) (a : Fin m → Arr C) :
    (TrueIn Cᵒᵖ φ (fun i => .op (o i)) (fun f => star (a f)) ↔ TrueIn C φ.op o a) ∧
    (TrueIn Cᵒᵖ φ.op (fun i => .op (o i)) (fun f => star (a f)) ↔ TrueIn C φ o a) := by
  refine ⟨reading C φ o a, ?_⟩
  have second := reading C φ.op o a
  rwa [φ.op_op] at second

end Opposite

/-! ### The duality principle -/

/-- A sentence is true in every category with objects in `Type u` and arrows in `Type v`. -/
def Valid (φ : Sentence) : Prop := ∀ (C : Type u) [Category.{v} C], Holds (ofCategory C) φ

/-- cat.duality.principle.proof-read-in-the-opposite, step 1 (opposite). -/
theorem validDual {φ : Sentence} (h : Valid.{u, v} φ) : Valid.{u, v} φ.op := by
  intro C _
  have inOpposite : Holds (ofCategory Cᵒᵖ) φ := h Cᵒᵖ
  refine (reading C φ Fin.elim0 Fin.elim0).mp ?_
  have noObj : (fun i : Fin 0 => Opposite.op (Fin.elim0 i : C)) = Fin.elim0 :=
    funext fun i => i.elim0
  have noArr : (fun i : Fin 0 => star (Fin.elim0 i : Arr C)) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [noObj, noArr]
  exact inOpposite

/-- "There is an initial object": ∃ I ∀ X ∃! f (src f = I ∧ tar f = X). -/
def hasInitial : Sentence :=
  .exObj (.allObj (.exArr (.and (.and (.eqObj (.src 0) (.var 1)) (.eqObj (.tar 0) (.var 0)))
    (.allArr (.imp (.and (.eqObj (.src 0) (.var 1)) (.eqObj (.tar 0) (.var 0))) (.eqArr 0 1))))))

/-- The sentence says what it should, and its dual speaks of terminal objects. -/
theorem hasInitial_iff (C : Type u) [Category.{v} C] :
    (Holds (ofCategory C) hasInitial ↔ ∃ I : C, Universal.Initial I) ∧
    (Holds (ofCategory C) hasInitial.op ↔ ∃ T : C, Universal.Terminal T) := by
  constructor
  · change (∃ I : C, ∀ X : C, ∃ f : Arr C, (f.src = I ∧ f.tar = X) ∧
      ∀ g : Arr C, g.src = I ∧ g.tar = X → g = f) ↔ _
    refine exists_congr fun I => forall_congr' fun X => ?_
    constructor
    · rintro ⟨⟨A, B, f⟩, ⟨rfl, rfl⟩, only⟩
      refine ⟨f, fun g => ?_⟩
      have same : (⟨_, _, g⟩ : Arr C) = ⟨_, _, f⟩ := only ⟨_, _, g⟩ ⟨rfl, rfl⟩
      exact eq_of_heq (Arr.mk.inj same).2.2
    · rintro ⟨f, only⟩
      refine ⟨⟨I, X, f⟩, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨A, B, g⟩ ⟨rfl, rfl⟩
      exact congrArg (Arr.mk _ _) (only g)
  · change (∃ T : C, ∀ X : C, ∃ f : Arr C, (f.tar = T ∧ f.src = X) ∧
      ∀ g : Arr C, g.tar = T ∧ g.src = X → g = f) ↔ _
    refine exists_congr fun T => forall_congr' fun X => ?_
    constructor
    · rintro ⟨⟨A, B, f⟩, ⟨rfl, rfl⟩, only⟩
      refine ⟨f, fun g => ?_⟩
      have same : (⟨_, _, g⟩ : Arr C) = ⟨_, _, f⟩ := only ⟨_, _, g⟩ ⟨rfl, rfl⟩
      exact eq_of_heq (Arr.mk.inj same).2.2
    · rintro ⟨f, only⟩
      refine ⟨⟨X, T, f⟩, ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨A, B, g⟩ ⟨rfl, rfl⟩
      exact congrArg (Arr.mk _ _) (only g)

/-- Step 3 (single). The natural numbers with their order have 0 as initial object, and a terminal
object t would satisfy t + 1 ≤ t. -/
theorem naturalNumbers :
    Universal.Initial (0 : ℕ) ∧ ¬ ∃ T : ℕ, Universal.Terminal T := by
  constructor
  · exact fun n => ⟨homOfLE (Nat.zero_le n), fun _ => Subsingleton.elim _ _⟩
  · rintro ⟨t, h⟩
    obtain ⟨f, _⟩ := h (t + 1)
    exact Nat.not_succ_le_self t (leOfHom f)

/-- cat.duality.principle, both clauses. -/
theorem principle :
    (∀ φ : Sentence, Valid.{u, v} φ ↔ Valid.{u, v} φ.op) ∧
    (Universal.Initial (0 : ℕ) ∧ Holds (ofCategory ℕ) hasInitial ∧
      ¬ Holds (ofCategory ℕ) hasInitial.op) := by
  refine ⟨fun φ => ⟨validDual, fun h => ?_⟩, naturalNumbers.1, ?_, ?_⟩
  · -- Step 2 (converse). The dual of the dual is the sentence.
    have twice := validDual h
    rwa [φ.op_op] at twice
  · exact (hasInitial_iff ℕ).1.mpr ⟨0, naturalNumbers.1⟩
  · exact fun h => naturalNumbers.2 ((hasInitial_iff ℕ).2.mp h)

/-! ### The rules for epic arrows by duality -/

/-- `Mono(f)` of cat.duality.language: ∀ u v k, Comp(u, f, k) ∧ Comp(v, f, k) → u = v. -/
def mono {n m : ℕ} (f : Fin m) : Formula n m := .allArr (.allArr (.allArr
  (.imp (.and (.comp 2 f.succ.succ.succ 0) (.comp 1 f.succ.succ.succ 0)) (.eqArr 2 1))))

/-- `Epi(f)` of cat.duality.dual-formula: ∀ u v k, Comp(f, u, k) ∧ Comp(f, v, k) → u = v. -/
def epi {n m : ℕ} (f : Fin m) : Formula n m := .allArr (.allArr (.allArr
  (.imp (.and (.comp f.succ.succ.succ 2 0) (.comp f.succ.succ.succ 1 0)) (.eqArr 2 1))))

/-- cat.duality.dual-formula, the example. -/
theorem mono_op {n m : ℕ} (f : Fin m) : (mono f : Formula n m).op = epi f := rfl

section Reading
variable {C : Type u} [Category.{v} C]

theorem sat_mono {n m : ℕ} (f : Fin m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn C (mono f) o a ↔ Mono (a f).hom := by
  change (∀ u v k : Arr C, IsComp u (a f) k ∧ IsComp v (a f) k → u = v) ↔ _
  generalize a f = F
  obtain ⟨A, B, f⟩ := F
  constructor
  · refine fun h => ⟨fun {X} u v same => ?_⟩
    have eq := h ⟨X, A, u⟩ ⟨X, A, v⟩ ⟨X, B, u ≫ f⟩ ⟨.mk u f, same ▸ .mk v f⟩
    exact eq_of_heq (Arr.mk.inj eq).2.2
  · rintro h ⟨X, A', u⟩ ⟨X', A'', v⟩ ⟨Y, B', k⟩ ⟨c, d⟩
    obtain rfl : A' = A := c.ends.1
    obtain rfl : A'' = A' := d.ends.1
    obtain rfl : X = X' := c.ends.2.1.symm.trans d.ends.2.1
    have same : u ≫ f = v ≫ f := by
      have e : (⟨X, B, u ≫ f⟩ : Arr C) = ⟨X, B, v ≫ f⟩ :=
        ((IsComp.mk u f).single c).trans (d.single (.mk v f))
      exact eq_of_heq (Arr.mk.inj e).2.2
    exact congrArg (Arr.mk _ _) (h.right_cancellation u v same)

theorem sat_epi {n m : ℕ} (f : Fin m) (o : Fin n → C) (a : Fin m → Arr C) :
    TrueIn C (epi f) o a ↔ Epi (a f).hom := by
  change (∀ u v k : Arr C, IsComp (a f) u k ∧ IsComp (a f) v k → u = v) ↔ _
  generalize a f = F
  obtain ⟨A, B, f⟩ := F
  constructor
  · refine fun h => ⟨fun {Y} u v same => ?_⟩
    have eq := h ⟨B, Y, u⟩ ⟨B, Y, v⟩ ⟨A, Y, f ≫ u⟩ ⟨.mk f u, same ▸ .mk f v⟩
    exact eq_of_heq (Arr.mk.inj eq).2.2
  · rintro h ⟨B', Y, u⟩ ⟨B'', Y', v⟩ ⟨X, Z, k⟩ ⟨c, d⟩
    obtain rfl : B = B' := c.ends.1
    obtain rfl : B = B'' := d.ends.1
    obtain rfl : Y = Y' := c.ends.2.2.symm.trans d.ends.2.2
    have same : f ≫ u = f ≫ v := by
      have e : (⟨A, Y, f ≫ u⟩ : Arr C) = ⟨A, Y, f ≫ v⟩ :=
        ((IsComp.mk f u).single c).trans (d.single (.mk f v))
      exact eq_of_heq (Arr.mk.inj e).2.2
    exact congrArg (Arr.mk _ _) (h.left_cancellation u v same)

end Reading

/-- cat.duality.dual-formula: dualising twice, and the example with its reading. -/
theorem dualFormula :
    (∀ {n m : ℕ} (φ : Formula n m), φ.op.op = φ) ∧
    (∀ {n m : ℕ} (f : Fin m), (mono f : Formula n m).op = epi f) ∧
    (∀ (C : Type u) [Category.{v} C] (f : Arr C),
      (TrueIn C (epi 0 : Formula 0 1) Fin.elim0 ![f] ↔ Epi f.hom)) :=
  ⟨fun φ => φ.op_op, fun f => mono_op f, fun _ _ f => sat_epi 0 Fin.elim0 ![f]⟩

/-- Id(i, A) → Mono(i). -/
def ruleId : Sentence := close (n := 1) (m := 1) (.imp (.ident 0 (.var 0)) (mono 0))

/-- Comp(f, g, h) ∧ Mono(f) ∧ Mono(g) → Mono(h), with f, g, h numbered 2, 1, 0. -/
def ruleComp : Sentence :=
  close (n := 0) (m := 3) (.imp (.and (.comp 2 1 0) (.and (mono 2) (mono 1))) (mono 0))

/-- Comp(f, g, h) ∧ Mono(h) → Mono(f). -/
def ruleFactor : Sentence :=
  close (n := 0) (m := 3) (.imp (.and (.comp 2 1 0) (mono 0)) (mono 2))

/-- The three duals, written out as in cat.cancel.epic-rules.proof-by-duality. -/
theorem dualRules :
    ruleId.op = close (n := 1) (m := 1) (.imp (.ident 0 (.var 0)) (epi 0)) ∧
    ruleComp.op =
      close (n := 0) (m := 3) (.imp (.and (.comp 1 2 0) (.and (epi 2) (epi 1))) (epi 0)) ∧
    ruleFactor.op = close (n := 0) (m := 3) (.imp (.and (.comp 1 2 0) (epi 0)) (epi 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- The rules for monic arrows, as sentences true in every category. -/
theorem validMonic : Valid.{u, v} ruleId ∧ Valid.{u, v} ruleComp ∧ Valid.{u, v} ruleFactor := by
  refine ⟨fun C _ => ?_, fun C _ => ?_, fun C _ => ?_⟩
  · refine (holds_close _ _).mpr fun o a h => (sat_mono _ _ _).mpr ?_
    have h : a 0 = Arr.one (C := C) (o 0) := h
    rw [h]
    exact Retractions.identityMonic (show C from o 0)
  · refine (holds_close _ _).mpr fun o a ⟨c, hf, hg⟩ => (sat_mono _ _ _).mpr ?_
    have hf := (sat_mono _ _ _).mp hf
    have hg := (sat_mono _ _ _).mp hg
    have c : IsComp (a 2) (a 1) (a 0) := c
    generalize a 2 = f, a 1 = g, a 0 = h at c hf hg
    cases c with
    | mk f g => exact (CancelRules.monicRules f g).2.1 hf hg
  · refine (holds_close _ _).mpr fun o a ⟨c, hh⟩ => (sat_mono _ _ _).mpr ?_
    have hh := (sat_mono _ _ _).mp hh
    have c : IsComp (a 2) (a 1) (a 0) := c
    generalize a 2 = f, a 1 = g, a 0 = h at c hh
    cases c with
    | mk f g => exact (CancelRules.monicRules f g).2.2 hh

/-- The duals are true in every category, by the duality principle. -/
theorem validEpic :
    Valid.{u, v} ruleId.op ∧ Valid.{u, v} ruleComp.op ∧ Valid.{u, v} ruleFactor.op :=
  ⟨(principle.1 _).mp validMonic.1, (principle.1 _).mp validMonic.2.1,
    (principle.1 _).mp validMonic.2.2⟩

/-- cat.cancel.epic-rules.proof-by-duality. Read the three duals, after exchanging f and g. -/
theorem epicRulesByDuality {C : Type u} [Category.{v} C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    Epi (𝟙 A) ∧ (Epi f → Epi g → Epi (f ≫ g)) ∧ (Epi (f ≫ g) → Epi g) := by
  refine ⟨?_, fun hf hg => ?_, fun h => ?_⟩
  · have h := validEpic.1 C
    rw [dualRules.1] at h
    have rule := (holds_close _ _).mp h ![A] ![Arr.one A] rfl
    exact (sat_epi _ _ _).mp rule
  · have h := validEpic.2.1 C
    rw [dualRules.2.1] at h
    have rule := (holds_close _ _).mp h Fin.elim0
      ![⟨A, D, f ≫ g⟩, ⟨A, B, f⟩, ⟨B, D, g⟩]
      ⟨IsComp.mk f g, (sat_epi _ _ _).mpr hg, (sat_epi _ _ _).mpr hf⟩
    exact (sat_epi _ _ _).mp rule
  · have s := validEpic.2.2 C
    rw [dualRules.2.2] at s
    have rule := (holds_close _ _).mp s Fin.elim0
      ![⟨A, D, f ≫ g⟩, ⟨A, B, f⟩, ⟨B, D, g⟩] ⟨IsComp.mk f g, (sat_epi _ _ _).mpr h⟩
    exact (sat_epi _ _ _).mp rule

/-- x.cat.duality.epic-rules.solution, parts (a) to (d). -/
theorem epicRulesExercise :
    -- (a) The two sentences say the two facts in each category.
    (∀ (C : Type u) [Category.{v} C],
      (Holds (ofCategory C) ruleComp ↔ ∀ f g h : Arr C, IsComp f g h →
        Mono f.hom → Mono g.hom → Mono h.hom) ∧
      (Holds (ofCategory C) ruleFactor ↔ ∀ f g h : Arr C, IsComp f g h →
        Mono h.hom → Mono f.hom)) ∧
    -- (b) The duals.
    (ruleComp.op =
      close (n := 0) (m := 3) (.imp (.and (.comp 1 2 0) (.and (epi 2) (epi 1))) (epi 0)) ∧
      ruleFactor.op = close (n := 0) (m := 3) (.imp (.and (.comp 1 2 0) (epi 0)) (epi 2))) ∧
    -- (c) What they say: h is f ∘ g, and f is applied last.
    (∀ (C : Type u) [Category.{v} C],
      (Holds (ofCategory C) ruleComp.op ↔ ∀ f g h : Arr C, IsComp g f h →
        Epi f.hom → Epi g.hom → Epi h.hom) ∧
      (Holds (ofCategory C) ruleFactor.op ↔ ∀ f g h : Arr C, IsComp g f h →
        Epi h.hom → Epi f.hom)) ∧
    -- (d) They are true in every category.
    Valid.{u, v} ruleComp.op ∧ Valid.{u, v} ruleFactor.op := by
  refine ⟨fun C _ => ⟨?_, ?_⟩, dualRules.2, fun C _ => ⟨?_, ?_⟩, validEpic.2⟩
  · refine (holds_close _ _).trans ⟨fun h f g k c hf hg => ?_, fun h o a ⟨c, hf, hg⟩ => ?_⟩
    · exact (sat_mono 0 _ _).mp (h Fin.elim0 ![k, g, f]
        ⟨c, (sat_mono 2 _ _).mpr hf, (sat_mono 1 _ _).mpr hg⟩)
    · exact (sat_mono 0 _ _).mpr
        (h _ _ _ c ((sat_mono 2 _ _).mp hf) ((sat_mono 1 _ _).mp hg))
  · refine (holds_close _ _).trans ⟨fun h f g k c hk => ?_, fun h o a ⟨c, hk⟩ => ?_⟩
    · exact (sat_mono 2 _ _).mp (h Fin.elim0 ![k, g, f] ⟨c, (sat_mono 0 _ _).mpr hk⟩)
    · exact (sat_mono 2 _ _).mpr (h _ _ _ c ((sat_mono 0 _ _).mp hk))
  · rw [dualRules.2.1]
    refine (holds_close _ _).trans ⟨fun h f g k c hf hg => ?_, fun h o a ⟨c, hf, hg⟩ => ?_⟩
    · exact (sat_epi 0 _ _).mp (h Fin.elim0 ![k, g, f]
        ⟨c, (sat_epi 2 _ _).mpr hf, (sat_epi 1 _ _).mpr hg⟩)
    · exact (sat_epi 0 _ _).mpr
        (h _ _ _ c ((sat_epi 2 _ _).mp hf) ((sat_epi 1 _ _).mp hg))
  · rw [dualRules.2.2]
    refine (holds_close _ _).trans ⟨fun h f g k c hk => ?_, fun h o a ⟨c, hk⟩ => ?_⟩
    · exact (sat_epi 2 _ _).mp (h Fin.elim0 ![k, g, f] ⟨c, (sat_epi 0 _ _).mpr hk⟩)
    · exact (sat_epi 2 _ _).mpr (h _ _ _ c ((sat_epi 0 _ _).mp hk))

/-! ### Dual notions -/

section Notions
variable {C : Type u} [Category.{v} C]

/-- cat.duality.notions.proof, step 1 (cancel). Take off the stars. -/
theorem cancelNotions {A B : C} (f : A ⟶ B) : (Mono f ↔ Epi f.op) ∧ (Epi f ↔ Mono f.op) := by
  constructor
  · constructor
    · refine fun h => ⟨fun {X} u v same => ?_⟩
      have plain : u.unop ≫ f = v.unop ≫ f := Quiver.Hom.op_inj same
      exact Quiver.Hom.unop_inj (h.right_cancellation _ _ plain)
    · refine fun h => ⟨fun {X} u v same => ?_⟩
      have starred : f.op ≫ u.op = f.op ≫ v.op := congrArg Quiver.Hom.op same
      exact Quiver.Hom.op_inj (h.left_cancellation _ _ starred)
  · constructor
    · refine fun h => ⟨fun {X} u v same => ?_⟩
      have plain : f ≫ u.unop = f ≫ v.unop := Quiver.Hom.op_inj same
      exact Quiver.Hom.unop_inj (h.left_cancellation _ _ plain)
    · refine fun h => ⟨fun {X} u v same => ?_⟩
      have starred : u.op ≫ f.op = v.op ≫ f.op := congrArg Quiver.Hom.op same
      exact Quiver.Hom.op_inj (h.right_cancellation _ _ starred)

/-- cat.duality.notions.proof, step 2 (one-sided). Here `f★ ∘ g★ = (g ∘ f)★`. -/
theorem oneSidedNotions {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    (f ≫ g = 𝟙 A ↔ g.op ≫ f.op = 𝟙 (Opposite.op A)) ∧
    (g ≫ f = 𝟙 B ↔ f.op ≫ g.op = 𝟙 (Opposite.op B)) :=
  ⟨⟨fun h => congrArg Quiver.Hom.op h, fun h => Quiver.Hom.op_inj h⟩,
    ⟨fun h => congrArg Quiver.Hom.op h, fun h => Quiver.Hom.op_inj h⟩⟩

/-- cat.duality.notions.proof, step 3 (iso). -/
theorem isoNotions {A B : C} (f : A ⟶ B) : (∀ g : B ⟶ A, Inverse f g ↔ Inverse f.op g.op) ∧
    (IsIso f ↔ IsIso f.op) := by
  have two (g : B ⟶ A) : Inverse f g ↔ Inverse f.op g.op :=
    ⟨fun h => ⟨(oneSidedNotions f g).2.mp h.2, (oneSidedNotions f g).1.mp h.1⟩,
      fun h => ⟨(oneSidedNotions f g).1.mpr h.2, (oneSidedNotions f g).2.mpr h.1⟩⟩
  refine ⟨two, ?_⟩
  rw [isIso_iff, isIso_iff]
  exact ⟨fun ⟨g, h⟩ => ⟨g.op, (two g).mp h⟩, fun ⟨g, h⟩ => ⟨g.unop, (two g.unop).mpr h⟩⟩

/-- cat.duality.notions.proof, step 4 (ends). -/
theorem endNotions (I : C) :
    (Universal.Initial I ↔ Universal.Terminal (Opposite.op I)) ∧
    (Universal.Terminal I ↔ Universal.Initial (Opposite.op I)) := by
  constructor
  · constructor
    · rintro h ⟨X⟩
      obtain ⟨f, only⟩ := h X
      exact ⟨f.op, fun g => Quiver.Hom.unop_inj (only g.unop)⟩
    · intro h X
      obtain ⟨f, only⟩ := h (.op X)
      exact ⟨f.unop, fun g => Quiver.Hom.op_inj (only g.op)⟩
  · constructor
    · rintro h ⟨X⟩
      obtain ⟨f, only⟩ := h X
      exact ⟨f.op, fun g => Quiver.Hom.unop_inj (only g.unop)⟩
    · intro h X
      obtain ⟨f, only⟩ := h (.op X)
      exact ⟨f.unop, fun g => Quiver.Hom.op_inj (only g.op)⟩

/-- cat.duality.notions, clauses 1–4. -/
theorem notions {A B : C} (f : A ⟶ B) :
    ((Mono f ↔ Epi f.op) ∧ (Epi f ↔ Mono f.op)) ∧
    (∀ g : B ⟶ A, (f ≫ g = 𝟙 A ↔ g.op ≫ f.op = 𝟙 (Opposite.op A)) ∧
      (g ≫ f = 𝟙 B ↔ f.op ≫ g.op = 𝟙 (Opposite.op B))) ∧
    ((IsIso f ↔ IsIso f.op) ∧ ∀ g : B ⟶ A, Inverse f g → Inverse f.op g.op) ∧
    (∀ I : C, (Universal.Initial I ↔ Universal.Terminal (Opposite.op I)) ∧
      (Universal.Terminal I ↔ Universal.Initial (Opposite.op I))) :=
  ⟨cancelNotions f, oneSidedNotions f,
    ⟨(isoNotions f).2, fun g => ((isoNotions f).1 g).mp⟩, endNotions⟩

/-- cat.duality.co-notions, the example. A coproduct of X and Y in C is a product of X and Y in the
opposite category. -/
theorem coproductIsCoProduct {X Y P : C} (i₁ : X ⟶ P) (i₂ : Y ⟶ P) :
    Universal.Coproduct i₁ i₂ ↔ Universal.Product i₁.op i₂.op := by
  constructor
  · rintro h ⟨S⟩ a b
    obtain ⟨u, ⟨ha, hb⟩, only⟩ := h S a.unop b.unop
    exact ⟨u.op, ⟨Quiver.Hom.unop_inj ha, Quiver.Hom.unop_inj hb⟩, fun w hw =>
      Quiver.Hom.unop_inj (only w.unop ⟨Quiver.Hom.op_inj hw.1, Quiver.Hom.op_inj hw.2⟩)⟩
  · intro h S a b
    obtain ⟨u, ⟨ha, hb⟩, only⟩ := h (.op S) a.op b.op
    exact ⟨u.unop, ⟨Quiver.Hom.op_inj ha, Quiver.Hom.op_inj hb⟩, fun w hw =>
      Quiver.Hom.op_inj (only w.op ⟨Quiver.Hom.unop_inj hw.1, Quiver.Hom.unop_inj hw.2⟩)⟩

end Notions

end Arche.Lessons.Category.FormalDuality
