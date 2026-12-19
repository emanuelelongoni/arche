import Arche.Lessons.Category.FormalDuality

/-!
Certificates for the atoms of ticket 478 about proofs: the rules of cat.duality.derivation, and the
duality principle for derivations from the axioms. Truth in categories is used only in the last
section, which checks the rules and is not needed for the principle.

A line `Γ ⊢_X φ` is a list `Γ : List (Formula n m)` with `φ : Formula n m`. The list X of variables
is given by its length in each sort, n for objects and m for arrows. So the type of a line says that
all its free variables occur in X.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FormalDerivations

open CategoryTheory FormalDuality

universe u v

/-! ### Substitution -/

/-- Put object terms for object variables and arrow variables for arrow variables. -/
def ObjTerm.sub {n m n' m' : ℕ} (σ : Fin n → ObjTerm n' m') (ρ : Fin m → Fin m') :
    ObjTerm n m → ObjTerm n' m'
  | .var i => σ i
  | .src f => .src (ρ f)
  | .tar f => .tar (ρ f)

/-- Under a quantifier over objects the bound variable stays, and the terms put in are renamed, so
that none of their variables is captured. -/
def liftObj {n n' m' : ℕ} (σ : Fin n → ObjTerm n' m') : Fin (n + 1) → ObjTerm (n' + 1) m' :=
  Fin.cons (.var 0) (fun i => (σ i).ren Fin.succ id)

/-- The same under a quantifier over arrows. -/
def liftArr {n n' m' : ℕ} (σ : Fin n → ObjTerm n' m') : Fin n → ObjTerm n' (m' + 1) :=
  fun i => (σ i).ren id Fin.succ

/-- Simultaneous substitution for the free variables. -/
def sub : {n m n' m' : ℕ} → (Fin n → ObjTerm n' m') → (Fin m → Fin m') →
    Formula n m → Formula n' m'
  | _, _, _, _, σ, ρ, .eqObj a b => .eqObj (ObjTerm.sub σ ρ a) (ObjTerm.sub σ ρ b)
  | _, _, _, _, _, ρ, .eqArr f g => .eqArr (ρ f) (ρ g)
  | _, _, _, _, σ, ρ, .ident f a => .ident (ρ f) (ObjTerm.sub σ ρ a)
  | _, _, _, _, _, ρ, .comp f g h => .comp (ρ f) (ρ g) (ρ h)
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, σ, ρ, .and φ ψ => .and (sub σ ρ φ) (sub σ ρ ψ)
  | _, _, _, _, σ, ρ, .or φ ψ => .or (sub σ ρ φ) (sub σ ρ ψ)
  | _, _, _, _, σ, ρ, .imp φ ψ => .imp (sub σ ρ φ) (sub σ ρ ψ)
  | _, _, _, _, σ, ρ, .allObj φ => .allObj (sub (liftObj σ) ρ φ)
  | _, _, _, _, σ, ρ, .allArr φ => .allArr (sub (liftArr σ) (liftVar ρ) φ)
  | _, _, _, _, σ, ρ, .exObj φ => .exObj (sub (liftObj σ) ρ φ)
  | _, _, _, _, σ, ρ, .exArr φ => .exArr (sub (liftArr σ) (liftVar ρ) φ)

variable {n m n' m' n'' m'' : ℕ}

/-- φ[t/x] for the last object variable x. -/
def putObj (t : ObjTerm n m) (φ : Formula (n + 1) m) : Formula n m := sub (Fin.cons t .var) id φ

/-- φ[t/x] for the last arrow variable x. -/
def putArr (f : Fin m) (φ : Formula n (m + 1)) : Formula n m := sub .var (Fin.cons f id) φ

/-- φ read with one more object variable in the list X. -/
def weakObj (φ : Formula n m) : Formula (n + 1) m := φ.ren Fin.succ id

/-- φ read with one more arrow variable in the list X. -/
def weakArr (φ : Formula n m) : Formula n (m + 1) := φ.ren id Fin.succ

/-! ### The rules of proof -/

/-- cat.duality.derivation: the derivations of the line `Γ ⊢_X φ`. -/
inductive Derivation : {n m : ℕ} → List (Formula n m) → Formula n m → Type
  | assumption {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n m} : φ ∈ Γ → Derivation Γ φ
  | andIntro {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ φ → Derivation Γ ψ → Derivation Γ (.and φ ψ)
  | andLeft {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ (.and φ ψ) → Derivation Γ φ
  | andRight {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ (.and φ ψ) → Derivation Γ ψ
  | orLeft {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ φ → Derivation Γ (.or φ ψ)
  | orRight {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ ψ → Derivation Γ (.or φ ψ)
  | orElim {n m : ℕ} {Γ : List (Formula n m)} {φ ψ χ : Formula n m} :
      Derivation Γ (.or φ ψ) → Derivation (φ :: Γ) χ → Derivation (ψ :: Γ) χ → Derivation Γ χ
  | impIntro {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation (φ :: Γ) ψ → Derivation Γ (.imp φ ψ)
  | impElim {n m : ℕ} {Γ : List (Formula n m)} {φ ψ : Formula n m} :
      Derivation Γ (.imp φ ψ) → Derivation Γ φ → Derivation Γ ψ
  | contradiction {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n m} :
      Derivation (.imp φ .bot :: Γ) .bot → Derivation Γ φ
  | allObjIntro {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula (n + 1) m} :
      Derivation (Γ.map weakObj) φ → Derivation Γ (.allObj φ)
  | allObjElim {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula (n + 1) m} (t : ObjTerm n m) :
      Derivation Γ (.allObj φ) → Derivation Γ (putObj t φ)
  | allArrIntro {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n (m + 1)} :
      Derivation (Γ.map weakArr) φ → Derivation Γ (.allArr φ)
  | allArrElim {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n (m + 1)} (f : Fin m) :
      Derivation Γ (.allArr φ) → Derivation Γ (putArr f φ)
  | exObjIntro {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula (n + 1) m} (t : ObjTerm n m) :
      Derivation Γ (putObj t φ) → Derivation Γ (.exObj φ)
  | exObjElim {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula (n + 1) m} {χ : Formula n m} :
      Derivation Γ (.exObj φ) → Derivation (φ :: Γ.map weakObj) (weakObj χ) → Derivation Γ χ
  | exArrIntro {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n (m + 1)} (f : Fin m) :
      Derivation Γ (putArr f φ) → Derivation Γ (.exArr φ)
  | exArrElim {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n (m + 1)} {χ : Formula n m} :
      Derivation Γ (.exArr φ) → Derivation (φ :: Γ.map weakArr) (weakArr χ) → Derivation Γ χ
  | reflObj {n m : ℕ} {Γ : List (Formula n m)} (t : ObjTerm n m) : Derivation Γ (.eqObj t t)
  | reflArr {n m : ℕ} {Γ : List (Formula n m)} (f : Fin m) : Derivation Γ (.eqArr f f)
  | replaceObj {n m : ℕ} {Γ : List (Formula n m)} {s t : ObjTerm n m} (φ : Formula (n + 1) m) :
      Derivation Γ (.eqObj s t) → Derivation Γ (putObj s φ) → Derivation Γ (putObj t φ)
  | replaceArr {n m : ℕ} {Γ : List (Formula n m)} {f g : Fin m} (φ : Formula n (m + 1)) :
      Derivation Γ (.eqArr f g) → Derivation Γ (putArr f φ) → Derivation Γ (putArr g φ)

/-- `Γ ⊢_X φ`: there is a derivation. -/
def Proves (Γ : List (Formula n m)) (φ : Formula n m) : Prop := Nonempty (Derivation Γ φ)

/-! ### Step 1: substitution and duals -/

theorem term_op_ren (τ : Fin n → Fin n') (ρ : Fin m → Fin m') (t : ObjTerm n m) :
    (t.ren τ ρ).op = t.op.ren τ ρ := by
  cases t <;> rfl

theorem term_op_sub (σ : Fin n → ObjTerm n' m') (ρ : Fin m → Fin m') (t : ObjTerm n m) :
    (ObjTerm.sub σ ρ t).op = ObjTerm.sub (fun i => (σ i).op) ρ t.op := by
  cases t <;> rfl

theorem liftObj_op (σ : Fin n → ObjTerm n' m') :
    (fun i => (liftObj σ i).op) = liftObj (fun i => (σ i).op) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact term_op_ren _ _ _

theorem liftArr_op (σ : Fin n → ObjTerm n' m') :
    (fun i => (liftArr σ i).op) = liftArr (fun i => (σ i).op) :=
  funext fun _ => term_op_ren _ _ _

/-- Dualising commutes with renaming. -/
theorem op_ren (φ : Formula n m) : ∀ {n' m' : ℕ} (τ : Fin n → Fin n') (ρ : Fin m → Fin m'),
    (φ.ren τ ρ).op = φ.op.ren τ ρ := by
  induction φ <;> intros <;> simp_all only [Formula.ren, Formula.op, term_op_ren]

/-- Dualising a substitution puts the dual terms into the dual formula. -/
theorem op_sub (φ : Formula n m) : ∀ {n' m' : ℕ} (σ : Fin n → ObjTerm n' m') (ρ : Fin m → Fin m'),
    (sub σ ρ φ).op = sub (fun i => (σ i).op) ρ φ.op := by
  induction φ <;> intros <;>
    simp_all only [sub, Formula.op, term_op_sub, liftObj_op, liftArr_op]

/-- (φ[t/x])^op = φ^op[t^op/x] for an object variable x. -/
theorem op_putObj (t : ObjTerm n m) (φ : Formula (n + 1) m) :
    (putObj t φ).op = putObj t.op φ.op := by
  unfold putObj
  rw [op_sub]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

/-- The same for an arrow variable, where t^op = t. -/
theorem op_putArr (f : Fin m) (φ : Formula n (m + 1)) : (putArr f φ).op = putArr f φ.op :=
  op_sub φ _ _

/-! ### Step 2: the dual of a rule is the same rule -/

/-- The list of the duals. -/
abbrev opList (Γ : List (Formula n m)) : List (Formula n m) := Γ.map Formula.op

theorem opList_weakObj (Γ : List (Formula n m)) :
    (opList Γ).map weakObj = opList (Γ.map weakObj) := by
  simp only [opList, List.map_map]
  exact List.map_congr_left fun φ _ => (op_ren φ _ _).symm

theorem opList_weakArr (Γ : List (Formula n m)) :
    (opList Γ).map weakArr = opList (Γ.map weakArr) := by
  simp only [opList, List.map_map]
  exact List.map_congr_left fun φ _ => (op_ren φ _ _).symm

/-- Read a derivation as one of an equal line. -/
def Derivation.cast {Γ Δ : List (Formula n m)} {φ ψ : Formula n m} (hΓ : Γ = Δ) (hφ : φ = ψ)
    (d : Derivation Γ φ) : Derivation Δ ψ := hΓ ▸ hφ ▸ d

/-- cat.duality.derivations.proof-dualise-every-line, step 2 (rules). Each rule goes to itself, and a
term t that is put in goes to its dual. -/
def Derivation.op : {n m : ℕ} → {Γ : List (Formula n m)} → {φ : Formula n m} →
    Derivation Γ φ → Derivation (opList Γ) φ.op
  | _, _, _, _, .assumption h => .assumption (List.mem_map_of_mem h)
  | _, _, _, _, .andIntro d e => .andIntro d.op e.op
  | _, _, _, _, .andLeft d => .andLeft d.op
  | _, _, _, _, .andRight d => .andRight d.op
  | _, _, _, _, .orLeft d => .orLeft d.op
  | _, _, _, _, .orRight d => .orRight d.op
  | _, _, _, _, .orElim d e f => .orElim d.op e.op f.op
  | _, _, _, _, .impIntro d => .impIntro d.op
  | _, _, _, _, .impElim d e => .impElim d.op e.op
  | _, _, _, _, .contradiction d => .contradiction d.op
  | _, _, Γ, _, .allObjIntro d => .allObjIntro (d.op.cast (opList_weakObj Γ).symm rfl)
  | _, _, _, _, .allObjElim (φ := φ) t d => (d.op.allObjElim t.op).cast rfl (op_putObj t φ).symm
  | _, _, Γ, _, .allArrIntro d => .allArrIntro (d.op.cast (opList_weakArr Γ).symm rfl)
  | _, _, _, _, .allArrElim (φ := φ) f d => (d.op.allArrElim f).cast rfl (op_putArr f φ).symm
  | _, _, _, _, .exObjIntro (φ := φ) t d => .exObjIntro t.op (d.op.cast rfl (op_putObj t φ))
  | _, _, Γ, _, .exObjElim (φ := φ) (χ := χ) d e => .exObjElim d.op
      (e.op.cast (congrArg (φ.op :: ·) (opList_weakObj Γ).symm) (op_ren χ _ _))
  | _, _, _, _, .exArrIntro (φ := φ) f d => .exArrIntro f (d.op.cast rfl (op_putArr f φ))
  | _, _, Γ, _, .exArrElim (φ := φ) (χ := χ) d e => .exArrElim d.op
      (e.op.cast (congrArg (φ.op :: ·) (opList_weakArr Γ).symm) (op_ren χ _ _))
  | _, _, _, _, .reflObj t => .reflObj t.op
  | _, _, _, _, .reflArr f => .reflArr f
  | _, _, _, _, .replaceObj (s := s) (t := t) φ d e =>
      (Derivation.replaceObj φ.op d.op (e.op.cast rfl (op_putObj s φ))).cast rfl
        (op_putObj t φ).symm
  | _, _, _, _, .replaceArr (f := f) (g := g) φ d e =>
      (Derivation.replaceArr φ.op d.op (e.op.cast rfl (op_putArr f φ))).cast rfl
        (op_putArr g φ).symm

/-- A line: the list X, the assumptions and the formula. -/
structure Line where
  n : ℕ
  m : ℕ
  assumptions : List (Formula n m)
  formula : Formula n m

/-- Dualise every formula of a line. -/
def Line.op (l : Line) : Line := ⟨l.n, l.m, opList l.assumptions, l.formula.op⟩

/-- The finite list of the lines of a derivation, the last one first. -/
def Derivation.lines : {n m : ℕ} → {Γ : List (Formula n m)} → {φ : Formula n m} →
    Derivation Γ φ → List Line
  | _, _, _, _, .assumption (Γ := Γ) (φ := φ) _ =>
      [⟨_, _, Γ, φ⟩]
  | _, _, _, _, .andIntro (Γ := Γ) (φ := φ) (ψ := ψ) d e =>
      ⟨_, _, Γ, .and φ ψ⟩ :: (d.lines ++ e.lines)
  | _, _, _, _, .andLeft (Γ := Γ) (φ := φ) d =>
      ⟨_, _, Γ, φ⟩ :: d.lines
  | _, _, _, _, .andRight (Γ := Γ) (ψ := ψ) d =>
      ⟨_, _, Γ, ψ⟩ :: d.lines
  | _, _, _, _, .orLeft (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      ⟨_, _, Γ, .or φ ψ⟩ :: d.lines
  | _, _, _, _, .orRight (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      ⟨_, _, Γ, .or φ ψ⟩ :: d.lines
  | _, _, _, _, .orElim (Γ := Γ) (χ := χ) d e f =>
      ⟨_, _, Γ, χ⟩ :: (d.lines ++ (e.lines ++ f.lines))
  | _, _, _, _, .impIntro (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      ⟨_, _, Γ, .imp φ ψ⟩ :: d.lines
  | _, _, _, _, .impElim (Γ := Γ) (ψ := ψ) d e =>
      ⟨_, _, Γ, ψ⟩ :: (d.lines ++ e.lines)
  | _, _, _, _, .contradiction (Γ := Γ) (φ := φ) d =>
      ⟨_, _, Γ, φ⟩ :: d.lines
  | _, _, _, _, .allObjIntro (Γ := Γ) (φ := φ) d =>
      ⟨_, _, Γ, .allObj φ⟩ :: d.lines
  | _, _, _, _, .allObjElim (Γ := Γ) (φ := φ) t d =>
      ⟨_, _, Γ, putObj t φ⟩ :: d.lines
  | _, _, _, _, .allArrIntro (Γ := Γ) (φ := φ) d =>
      ⟨_, _, Γ, .allArr φ⟩ :: d.lines
  | _, _, _, _, .allArrElim (Γ := Γ) (φ := φ) t d =>
      ⟨_, _, Γ, putArr t φ⟩ :: d.lines
  | _, _, _, _, .exObjIntro (Γ := Γ) (φ := φ) _ d =>
      ⟨_, _, Γ, .exObj φ⟩ :: d.lines
  | _, _, _, _, .exObjElim (Γ := Γ) (χ := χ) d e =>
      ⟨_, _, Γ, χ⟩ :: (d.lines ++ e.lines)
  | _, _, _, _, .exArrIntro (Γ := Γ) (φ := φ) _ d =>
      ⟨_, _, Γ, .exArr φ⟩ :: d.lines
  | _, _, _, _, .exArrElim (Γ := Γ) (χ := χ) d e =>
      ⟨_, _, Γ, χ⟩ :: (d.lines ++ e.lines)
  | _, _, _, _, .reflObj (Γ := Γ) t =>
      [⟨_, _, Γ, .eqObj t t⟩]
  | _, _, _, _, .reflArr (Γ := Γ) t =>
      [⟨_, _, Γ, .eqArr t t⟩]
  | _, _, _, _, .replaceObj (Γ := Γ) (t := t) φ d e =>
      ⟨_, _, Γ, putObj t φ⟩ :: (d.lines ++ e.lines)
  | _, _, _, _, .replaceArr (Γ := Γ) (g := g) φ d e =>
      ⟨_, _, Γ, putArr g φ⟩ :: (d.lines ++ e.lines)

theorem lines_cast {Γ Δ : List (Formula n m)} {φ ψ : Formula n m} (hΓ : Γ = Δ) (hφ : φ = ψ)
    (d : Derivation Γ φ) : (d.cast hΓ hφ).lines = d.lines := by
  subst hΓ
  subst hφ
  rfl

theorem first {l l' : Line} {A A' : List Line} (e : l = l'.op) (h : A = A'.map Line.op) :
    l :: A = (l' :: A').map Line.op := by
  rw [e, h, List.map_cons]

theorem both {A A' B B' : List Line} (h : A = A'.map Line.op) (k : B = B'.map Line.op) :
    A ++ B = (A' ++ B').map Line.op := by
  rw [h, k, List.map_append]

/-- The lines of the dual derivation are the duals of the lines. -/
theorem lines_op {Γ : List (Formula n m)} {φ : Formula n m} (d : Derivation Γ φ) :
    d.op.lines = d.lines.map Line.op := by
  induction d with
  | assumption | reflObj | reflArr => rfl
  | andIntro _ _ h k | impElim _ _ h k => exact first rfl (both h k)
  | orElim _ _ _ h k l => exact first rfl (both h (both k l))
  | andLeft _ h | andRight _ h | orLeft _ h | orRight _ h | impIntro _ h | contradiction _ h =>
    exact first rfl h
  | allObjIntro _ h | allArrIntro _ h | exObjIntro _ _ h | exArrIntro _ _ h =>
    exact first rfl ((lines_cast _ _ _).trans h)
  | allObjElim t d h =>
    exact (lines_cast _ _ _).trans (first (congrArg (Line.mk _ _ _) (op_putObj t _).symm) h)
  | allArrElim t d h =>
    exact (lines_cast _ _ _).trans (first (congrArg (Line.mk _ _ _) (op_putArr t _).symm) h)
  | exObjElim _ _ h k | exArrElim _ _ h k =>
    exact first rfl (both h ((lines_cast _ _ _).trans k))
  | replaceObj φ _ _ h k =>
    exact (lines_cast _ _ _).trans (first (congrArg (Line.mk _ _ _) (op_putObj _ _).symm)
      (both h ((lines_cast _ _ _).trans k)))
  | replaceArr φ _ _ h k =>
    exact (lines_cast _ _ _).trans (first (congrArg (Line.mk _ _ _) (op_putArr _ _).symm)
      (both h ((lines_cast _ _ _).trans k)))

/-! ### Extra assumptions do no harm -/

theorem weaken {Γ : List (Formula n m)} {φ : Formula n m} (d : Derivation Γ φ) :
    ∀ {Δ : List (Formula n m)}, Γ ⊆ Δ → Proves Δ φ := by
  have cons {n m : ℕ} {Γ Δ : List (Formula n m)} (φ : Formula n m) (h : Γ ⊆ Δ) :
      φ :: Γ ⊆ φ :: Δ := List.cons_subset_cons φ h
  induction d with
  | assumption h => exact fun s => ⟨.assumption (s h)⟩
  | andIntro _ _ h k => exact fun s => ⟨.andIntro (h s).some (k s).some⟩
  | andLeft _ h => exact fun s => ⟨.andLeft (h s).some⟩
  | andRight _ h => exact fun s => ⟨.andRight (h s).some⟩
  | orLeft _ h => exact fun s => ⟨.orLeft (h s).some⟩
  | orRight _ h => exact fun s => ⟨.orRight (h s).some⟩
  | orElim _ _ _ h k l =>
    exact fun s => ⟨.orElim (h s).some (k (cons _ s)).some (l (cons _ s)).some⟩
  | impIntro _ h => exact fun s => ⟨.impIntro (h (cons _ s)).some⟩
  | impElim _ _ h k => exact fun s => ⟨.impElim (h s).some (k s).some⟩
  | contradiction _ h => exact fun s => ⟨.contradiction (h (cons _ s)).some⟩
  | allObjIntro _ h => exact fun s => ⟨.allObjIntro (h (List.map_subset _ s)).some⟩
  | allObjElim t _ h => exact fun s => ⟨.allObjElim t (h s).some⟩
  | allArrIntro _ h => exact fun s => ⟨.allArrIntro (h (List.map_subset _ s)).some⟩
  | allArrElim t _ h => exact fun s => ⟨.allArrElim t (h s).some⟩
  | exObjIntro t _ h => exact fun s => ⟨.exObjIntro t (h s).some⟩
  | exObjElim _ _ h k =>
    exact fun s => ⟨.exObjElim (h s).some (k (cons _ (List.map_subset _ s))).some⟩
  | exArrIntro t _ h => exact fun s => ⟨.exArrIntro t (h s).some⟩
  | exArrElim _ _ h k =>
    exact fun s => ⟨.exArrElim (h s).some (k (cons _ (List.map_subset _ s))).some⟩
  | reflObj t => exact fun _ => ⟨.reflObj t⟩
  | reflArr t => exact fun _ => ⟨.reflArr t⟩
  | replaceObj φ _ _ h k => exact fun s => ⟨.replaceObj φ (h s).some (k s).some⟩
  | replaceArr φ _ _ h k => exact fun s => ⟨.replaceArr φ (h s).some (k s).some⟩

theorem Proves.weaken {Γ Δ : List (Formula n m)} {φ : Formula n m} (h : Proves Γ φ)
    (s : Γ ⊆ Δ) : Proves Δ φ := FormalDerivations.weaken h.some s

/-! ### Step 3: the dual axioms are provable -/

/-- Equations can be turned round, from t = t by the rule of replacement. -/
theorem turn {Γ : List (Formula n m)} {s t : ObjTerm n m} (h : Proves Γ (.eqObj s t)) :
    Proves Γ (.eqObj t s) := by
  have put (r : ObjTerm n m) :
      putObj r (.eqObj (.var 0) (s.ren Fin.succ id)) = .eqObj r s := by
    cases s <;> rfl
  exact ⟨((Derivation.replaceObj (.eqObj (.var 0) (s.ren Fin.succ id)) h.some
    ((Derivation.reflObj s).cast rfl (put s).symm)).cast rfl (put t))⟩

theorem turnArr {Γ : List (Formula n m)} {f g : Fin m} (h : Proves Γ (.eqArr f g)) :
    Proves Γ (.eqArr g f) :=
  ⟨Derivation.replaceArr (f := f) (g := g) (.eqArr 0 f.succ) h.some (.reflArr f)⟩

/-- The rules of proof allow each harmless change, in both directions. -/
theorem harmless {φ ψ : Formula n m} (h : Harmless φ ψ) :
    ∀ Γ, Proves Γ φ ↔ Proves Γ ψ := by
  induction h with
  | refl => exact fun _ => Iff.rfl
  | turn => exact fun _ => ⟨turn, turn⟩
  | turnArr => exact fun _ => ⟨turnArr, turnArr⟩
  | swap _ _ h k =>
    exact fun Γ => ⟨
      fun ⟨d⟩ => ⟨.andIntro ((k Γ).mp ⟨.andRight d⟩).some ((h Γ).mp ⟨.andLeft d⟩).some⟩,
      fun ⟨d⟩ => ⟨.andIntro ((h Γ).mpr ⟨.andRight d⟩).some ((k Γ).mpr ⟨.andLeft d⟩).some⟩⟩
  | and _ _ h k =>
    exact fun Γ => ⟨
      fun ⟨d⟩ => ⟨.andIntro ((h Γ).mp ⟨.andLeft d⟩).some ((k Γ).mp ⟨.andRight d⟩).some⟩,
      fun ⟨d⟩ => ⟨.andIntro ((h Γ).mpr ⟨.andLeft d⟩).some ((k Γ).mpr ⟨.andRight d⟩).some⟩⟩
  | @imp φ φ' ψ ψ' _ _ h k =>
    intro Γ
    have shift (α) : Γ ⊆ α :: Γ := List.subset_cons_self α Γ
    have top (α) : Proves (α :: Γ) α := ⟨.assumption List.mem_cons_self⟩
    constructor
    · intro d
      have e := Derivation.impElim (d.weaken (shift φ')).some ((h _).mpr (top φ')).some
      exact ⟨.impIntro ((k _).mp ⟨e⟩).some⟩
    · intro d
      have e := Derivation.impElim (d.weaken (shift φ)).some ((h _).mp (top φ)).some
      exact ⟨.impIntro ((k _).mpr ⟨e⟩).some⟩

/-! Rename the variables bound in front of an axiom: take the quantifiers off, with the new names,
and put them on again. This needs how two changes of variables combine. -/

theorem liftVar_id {m : ℕ} : liftVar (id : Fin m → Fin m) = id := by
  funext i
  cases i using Fin.cases <;> rfl

theorem liftVar_comp (ρ : Fin m → Fin m') (ρ' : Fin m' → Fin m'') :
    liftVar ρ' ∘ liftVar ρ = liftVar (ρ' ∘ ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem term_ren_id (t : ObjTerm n m) : t.ren id id = t := by
  cases t <;> rfl

theorem ren_id (φ : Formula n m) : φ.ren id id = φ := by
  induction φ <;> simp_all only [Formula.ren, term_ren_id, liftVar_id, id]

theorem term_ren_ren (τ : Fin n → Fin n') (ρ : Fin m → Fin m') (τ' : Fin n' → Fin n'')
    (ρ' : Fin m' → Fin m'') (t : ObjTerm n m) : (t.ren τ ρ).ren τ' ρ' = t.ren (τ' ∘ τ) (ρ' ∘ ρ) := by
  cases t <;> rfl

theorem ren_ren (φ : Formula n m) : ∀ {n' m' n'' m'' : ℕ} (τ : Fin n → Fin n') (ρ : Fin m → Fin m')
    (τ' : Fin n' → Fin n'') (ρ' : Fin m' → Fin m''),
    (φ.ren τ ρ).ren τ' ρ' = φ.ren (τ' ∘ τ) (ρ' ∘ ρ) := by
  induction φ <;> intros <;>
    simp_all only [Formula.ren, term_ren_ren, liftVar_comp, Function.comp_apply]

theorem term_sub_ren (τ : Fin n → Fin n') (ρ : Fin m → Fin m') (σ : Fin n' → ObjTerm n'' m'')
    (ρ' : Fin m' → Fin m'') (t : ObjTerm n m) :
    ObjTerm.sub σ ρ' (t.ren τ ρ) = ObjTerm.sub (σ ∘ τ) (ρ' ∘ ρ) t := by
  cases t <;> rfl

theorem liftObj_comp (τ : Fin n → Fin n') (σ : Fin n' → ObjTerm n'' m'') :
    liftObj σ ∘ liftVar τ = liftObj (σ ∘ τ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem liftArr_comp (τ : Fin n → Fin n') (σ : Fin n' → ObjTerm n'' m'') :
    liftArr σ ∘ τ = liftArr (σ ∘ τ) := rfl

theorem sub_ren (φ : Formula n m) : ∀ {n' m' n'' m'' : ℕ} (τ : Fin n → Fin n') (ρ : Fin m → Fin m')
    (σ : Fin n' → ObjTerm n'' m'') (ρ' : Fin m' → Fin m''),
    sub σ ρ' (φ.ren τ ρ) = sub (σ ∘ τ) (ρ' ∘ ρ) φ := by
  induction φ <;> intros <;>
    simp_all only [Formula.ren, sub, term_sub_ren, liftVar_comp, liftObj_comp, liftArr_comp,
      Function.comp_apply]

theorem term_sub_var (τ : Fin n → Fin n') (ρ : Fin m → Fin m') (t : ObjTerm n m) :
    ObjTerm.sub (fun i => .var (τ i)) ρ t = t.ren τ ρ := by
  cases t <;> rfl

theorem liftObj_var (τ : Fin n → Fin n') :
    liftObj (fun i => (.var (τ i) : ObjTerm n' m')) = fun i => .var (liftVar τ i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem liftArr_var (τ : Fin n → Fin n') :
    liftArr (fun i => (.var (τ i) : ObjTerm n' m')) = fun i => .var (τ i) := rfl

theorem sub_var (φ : Formula n m) : ∀ {n' m' : ℕ} (τ : Fin n → Fin n') (ρ : Fin m → Fin m'),
    sub (fun i => .var (τ i)) ρ φ = φ.ren τ ρ := by
  induction φ <;> intros <;>
    simp_all only [Formula.ren, sub, term_sub_var, liftObj_var, liftArr_var]

/-- Take off the quantifiers over arrows, and use any names. -/
theorem openArr {N M : ℕ} {Δ : List (Formula N M)} {n : ℕ} (τ : Fin n → Fin N) :
    ∀ {m : ℕ} (φ : Formula n m), Proves Δ ((closeArr m φ).ren τ Fin.elim0) →
      ∀ ρ : Fin m → Fin M, Proves Δ (φ.ren τ ρ) := by
  intro m
  induction m with
  | zero => exact fun φ h ρ => (Subsingleton.elim Fin.elim0 ρ) ▸ h
  | succ m ih =>
    intro φ h ρ
    have all : Proves Δ (.allArr (φ.ren τ (liftVar (Fin.tail ρ)))) := ih (.allArr φ) h (Fin.tail ρ)
    have put : putArr (ρ 0) (φ.ren τ (liftVar (Fin.tail ρ))) = φ.ren τ ρ := by
      unfold putArr
      rw [sub_ren]
      have names : (Fin.cons (ρ 0) id : Fin (M + 1) → Fin M) ∘ liftVar (Fin.tail ρ) = ρ := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [names]
      exact sub_var φ τ ρ
    exact put ▸ ⟨all.some.allArrElim (ρ 0)⟩

/-- Take off the quantifiers over objects, and use any names. -/
theorem openObj {N M : ℕ} {Δ : List (Formula N M)} :
    ∀ {n : ℕ} (φ : Formula n 0), Proves Δ ((closeObj n φ).ren Fin.elim0 Fin.elim0) →
      ∀ τ : Fin n → Fin N, Proves Δ (φ.ren τ Fin.elim0) := by
  intro n
  induction n with
  | zero => exact fun φ h τ => (Subsingleton.elim Fin.elim0 τ) ▸ h
  | succ n ih =>
    intro φ h τ
    have all : Proves Δ (.allObj (φ.ren (liftVar (Fin.tail τ)) Fin.elim0)) :=
      ih (.allObj φ) h (Fin.tail τ)
    have put : putObj (.var (τ 0)) (φ.ren (liftVar (Fin.tail τ)) (Fin.elim0 : Fin 0 → Fin M)) =
        φ.ren τ Fin.elim0 := by
      unfold putObj
      rw [sub_ren]
      have names : (Fin.cons (.var (τ 0)) .var : Fin (N + 1) → ObjTerm N M) ∘ liftVar (Fin.tail τ) =
          fun i => .var (τ i) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [names]
      exact sub_var φ τ _
    exact put ▸ ⟨all.some.allObjElim (.var (τ 0))⟩

/-- Put the quantifiers over arrows on again. -/
theorem shutArr {n : ℕ} {Γ : List (Formula n 0)} : ∀ {m : ℕ} (φ : Formula n m),
    Proves (Γ.map (Formula.ren id Fin.elim0)) φ → Proves Γ (closeArr m φ) := by
  intro m
  induction m with
  | zero =>
    intro φ h
    have same : Γ.map (Formula.ren id (Fin.elim0 : Fin 0 → Fin 0)) = Γ := by
      rw [Subsingleton.elim (Fin.elim0 : Fin 0 → Fin 0) id]
      exact (List.map_congr_left fun φ _ => ren_id φ).trans (List.map_id Γ)
    exact same ▸ h
  | succ m ih =>
    intro φ h
    refine ih (.allArr φ) ⟨.allArrIntro (h.some.cast ?_ rfl)⟩
    rw [List.map_map]
    refine List.map_congr_left fun ψ _ => ?_
    refine Eq.trans ?_ (ren_ren ψ _ _ _ _).symm
    rw [Subsingleton.elim (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (m + 1)) Fin.elim0]
    rfl

/-- Put the quantifiers over objects on again. -/
theorem shutObj {Γ : List Sentence} : ∀ {n : ℕ} (φ : Formula n 0),
    Proves (Γ.map (Formula.ren Fin.elim0 id)) φ → Proves Γ (closeObj n φ) := by
  intro n
  induction n with
  | zero =>
    intro φ h
    have same : Γ.map (Formula.ren (Fin.elim0 : Fin 0 → Fin 0) id) = Γ := by
      rw [Subsingleton.elim (Fin.elim0 : Fin 0 → Fin 0) id]
      exact (List.map_congr_left fun φ _ => ren_id φ).trans (List.map_id Γ)
    exact same ▸ h
  | succ n ih =>
    intro φ h
    refine ih (.allObj φ) ⟨.allObjIntro (h.some.cast ?_ rfl)⟩
    rw [List.map_map]
    refine List.map_congr_left fun ψ _ => ?_
    refine Eq.trans ?_ (ren_ren ψ _ _ _ _).symm
    rw [Subsingleton.elim (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (n + 1)) Fin.elim0]
    rfl

/-- The assumptions of a list of sentences, read with any list X of variables. -/
def inScope (n m : ℕ) (Γ : List Sentence) : List (Formula n m) :=
  Γ.map (Formula.ren Fin.elim0 Fin.elim0)

theorem shut {Γ : List Sentence} (φ : Formula n m) (h : Proves (inScope n m Γ) φ) :
    Proves Γ (close φ) := by
  refine shutObj _ (shutArr φ (h.some.cast ?_ rfl |> Nonempty.intro))
  rw [List.map_map]
  refine List.map_congr_left fun ψ _ => ?_
  refine Eq.trans ?_ (ren_ren ψ _ _ _ _).symm
  congr 1

theorem unshut {Γ : List Sentence} (φ : Formula n m) (h : close φ ∈ Γ) {N M : ℕ}
    (τ : Fin n → Fin N) (ρ : Fin m → Fin M) : Proves (inScope N M Γ) (φ.ren τ ρ) :=
  openArr τ φ (openObj _ ⟨.assumption (List.mem_map_of_mem h)⟩ τ) ρ

theorem closeArr_op {n : ℕ} : ∀ {m : ℕ} (φ : Formula n m), (closeArr m φ).op = closeArr m φ.op := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih => exact fun φ => ih (.allArr φ)

theorem closeObj_op : ∀ {n : ℕ} (φ : Formula n 0), (closeObj n φ).op = closeObj n φ.op := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun φ => ih (.allObj φ)

/-- The dual of a universal closure is the closure of the dual. -/
theorem close_op (φ : Formula n m) : (close φ).op = close φ.op :=
  (closeObj_op _).trans (congrArg _ (closeArr_op φ))

/-- If the dual of an axiom is, after renaming, an axiom of the list up to harmless changes, then the
list proves the dual. -/
theorem dualProved {Γ : List Sentence} (θ θ' : Formula n m) (ρ ρ' : Fin m → Fin m)
    (inverse : ρ' ∘ ρ = id) (h : Harmless (θ.op.ren id ρ) θ') (listed : close θ' ∈ Γ) :
    Proves Γ (close θ).op := by
  -- Undo the changes of order.
  have renamed : Proves Γ (close (θ.op.ren id ρ)) := by
    refine shut _ ((harmless h _).mpr ?_)
    have open' := unshut θ' listed id id
    rwa [ren_id] at open'
  -- Undo the renaming.
  have back : Proves (close (θ.op.ren id ρ) :: Γ) (close θ.op) := by
    refine shut _ ?_
    have open' := unshut (Γ := close (θ.op.ren id ρ) :: Γ) (θ.op.ren id ρ) List.mem_cons_self
      id ρ'
    rwa [ren_ren, inverse, Function.comp_id, ren_id] at open'
  rw [close_op]
  exact ⟨.impElim (.impIntro back.some) renamed.some⟩

/-- cat.duality.derivations.proof-dualise-every-line, step 3 (axioms). -/
theorem dualAxiomsProved : ∀ δ ∈ opList CT, Proves CT δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := dualAxioms
  have same {n m : ℕ} {θ θ' : Formula n m} (e : θ.op = θ') : Harmless (θ.op.ren id id) θ' := by
    rw [ren_id, e]
    exact .refl _
  have twice {m : ℕ} {ρ : Fin m → Fin m} (h : ∀ i, ρ (ρ i) = i) : ρ ∘ ρ = id := funext h
  have p1 := dualProved (Γ := CT) ax1 ax1 _ swapEnds1 (twice (by unfold swapEnds1; decide)) h1
    (by simp [CT])
  have p2 := dualProved (Γ := CT) ax2 ax2 _ swapLast (twice (by unfold swapLast; decide)) h2
    (by simp [CT])
  have p3 := dualProved (Γ := CT) ax3 ax3 _ swapEnds3 (twice (by unfold swapEnds3; decide))
    (h3 ▸ .refl _) (by simp [CT])
  have p4 := dualProved (Γ := CT) ax4 ax4 _ swapEnds4 (twice (by unfold swapEnds4; decide)) h4
    (by simp [CT])
  have p5 := dualProved (Γ := CT) ax5 ax5 id id rfl (same h5) (by simp [CT])
  have p6 := dualProved (Γ := CT) ax6 ax6 id id rfl ((ren_id ax6.op).symm ▸ h6) (by simp [CT])
  have p7 := dualProved (Γ := CT) ax7 ax8 id id rfl (same h7) (by simp [CT])
  have p8 := dualProved (Γ := CT) ax8 ax7 id id rfl (same h8) (by simp [CT])
  change ∀ δ ∈ [(close ax1).op, (close ax2).op, (close ax3).op, (close ax4).op, (close ax5).op,
    (close ax6).op, (close ax7).op, (close ax8).op], Proves CT δ
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩

/-! ### Step 4: put the two together -/

/-- Make implications of the assumptions in `Δ`, and remove them one after another. -/
theorem splice {Γ : List (Formula n m)} : ∀ (Δ : List (Formula n m)) (φ : Formula n m),
    (∀ δ ∈ Δ, Proves Γ δ) → Proves (Δ ++ Γ) φ → Proves Γ φ := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ h => h
  | cons δ Δ ih =>
    intro φ proved h
    have implication : Proves Γ (.imp δ φ) :=
      ih (.imp δ φ) (fun ε hε => proved ε (List.mem_cons_of_mem δ hε)) ⟨.impIntro h.some⟩
    exact ⟨.impElim implication.some (proved δ List.mem_cons_self).some⟩

/-- cat.duality.derivations, both parts. Part 1 gives the derivation and its lines. -/
theorem derivations :
    (∀ {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n m} (d : Derivation Γ φ),
      ∃ e : Derivation (Γ.map Formula.op) φ.op, e.lines = d.lines.map Line.op) ∧
    (∀ φ : Sentence, Proves CT φ → Proves CT φ.op) := by
  refine ⟨fun d => ⟨d.op, lines_op d⟩, fun φ ⟨d⟩ => ?_⟩
  have fromDuals : Proves (opList CT) φ.op := ⟨d.op⟩
  have fromBoth : Proves (opList CT ++ CT) φ.op := fromDuals.weaken (List.subset_append_left _ _)
  exact splice _ _ dualAxiomsProved fromBoth

/-! ### A check of the rules

What the rules prove is true in every structure, also in one without objects or arrows. So the list
X does what cat.duality.derivation says. -/

theorem eval_ren (S : Structure.{u, v}) (τ : Fin n → Fin n') (ρ : Fin m → Fin m')
    (t : ObjTerm n m) (o : Fin n' → S.Obj) (a : Fin m' → S.Arrow) :
    (t.ren τ ρ).eval S o a = t.eval S (o ∘ τ) (a ∘ ρ) := by
  cases t <;> rfl

theorem eval_sub (S : Structure.{u, v}) (σ : Fin n → ObjTerm n' m') (ρ : Fin m → Fin m')
    (t : ObjTerm n m) (o : Fin n' → S.Obj) (a : Fin m' → S.Arrow) :
    (ObjTerm.sub σ ρ t).eval S o a = t.eval S (fun i => (σ i).eval S o a) (a ∘ ρ) := by
  cases t <;> rfl

theorem cons_comp {α : Type u} (x : α) (a : Fin m' → α) (ρ : Fin m → Fin m') :
    (Fin.cons x a : Fin (m' + 1) → α) ∘ liftVar ρ = Fin.cons x (a ∘ ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Substitution first or evaluation first gives the same truth value. -/
theorem sat_sub (S : Structure.{u, v}) (φ : Formula n m) : ∀ {n' m' : ℕ}
    (σ : Fin n → ObjTerm n' m') (ρ : Fin m → Fin m') (o : Fin n' → S.Obj) (a : Fin m' → S.Arrow),
    Sat S (sub σ ρ φ) o a ↔ Sat S φ (fun i => (σ i).eval S o a) (a ∘ ρ) := by
  have objs {n n' m' : ℕ} (σ : Fin n → ObjTerm n' m') (x : S.Obj) (o : Fin n' → S.Obj)
      (a : Fin m' → S.Arrow) : (fun i => (liftObj σ i).eval S (Fin.cons x o) a) =
        Fin.cons x (fun i => (σ i).eval S o a) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact eval_ren S _ _ _ _ _
  have arrs {n n' m' : ℕ} (σ : Fin n → ObjTerm n' m') (x : S.Arrow) (o : Fin n' → S.Obj)
      (a : Fin m' → S.Arrow) : (fun i => (liftArr σ i).eval S o (Fin.cons x a)) =
        fun i => (σ i).eval S o a :=
    funext fun i => eval_ren S _ _ _ _ _
  induction φ <;> intros <;>
    simp_all only [sub, Sat, eval_sub, cons_comp, Function.comp_apply]

theorem sat_ren (S : Structure.{u, v}) (φ : Formula n m) (τ : Fin n → Fin n')
    (ρ : Fin m → Fin m') (o : Fin n' → S.Obj) (a : Fin m' → S.Arrow) :
    Sat S (φ.ren τ ρ) o a ↔ Sat S φ (o ∘ τ) (a ∘ ρ) := by
  rw [← sub_var]
  exact sat_sub S φ _ _ _ _

theorem sat_putObj (S : Structure.{u, v}) (t : ObjTerm n m) (φ : Formula (n + 1) m)
    (o : Fin n → S.Obj) (a : Fin m → S.Arrow) :
    Sat S (putObj t φ) o a ↔ Sat S φ (Fin.cons (t.eval S o a) o) a := by
  refine (sat_sub S φ _ _ _ _).trans (iff_of_eq (congrArg (fun p => Sat S φ p a) ?_))
  funext i
  cases i using Fin.cases <;> rfl

theorem sat_putArr (S : Structure.{u, v}) (f : Fin m) (φ : Formula n (m + 1))
    (o : Fin n → S.Obj) (a : Fin m → S.Arrow) :
    Sat S (putArr f φ) o a ↔ Sat S φ o (Fin.cons (a f) a) := by
  refine (sat_sub S φ _ _ _ _).trans (iff_of_eq (congrArg (fun p => Sat S φ o p) ?_))
  funext i
  cases i using Fin.cases <;> rfl

/-- Every line of a derivation is true in every structure, for all values of the variables in X. -/
theorem sound (S : Structure.{u, v}) {Γ : List (Formula n m)} {φ : Formula n m}
    (d : Derivation Γ φ) : ∀ o a, (∀ ψ ∈ Γ, Sat S ψ o a) → Sat S φ o a := by
  have more {n m : ℕ} {Γ : List (Formula n m)} {φ : Formula n m} {o a} (x : Sat S φ o a)
      (h : ∀ ψ ∈ Γ, Sat S ψ o a) : ∀ ψ ∈ φ :: Γ, Sat S ψ o a :=
    List.forall_mem_cons.mpr ⟨x, h⟩
  have wObj {n m : ℕ} {Γ : List (Formula n m)} {o a} (x : S.Obj)
      (h : ∀ ψ ∈ Γ, Sat S ψ o a) : ∀ ψ ∈ Γ.map weakObj, Sat S ψ (Fin.cons x o) a :=
    List.forall_mem_map.mpr fun ψ hψ => (sat_ren S ψ _ _ _ _).mpr (h ψ hψ)
  have wArr {n m : ℕ} {Γ : List (Formula n m)} {o a} (x : S.Arrow)
      (h : ∀ ψ ∈ Γ, Sat S ψ o a) : ∀ ψ ∈ Γ.map weakArr, Sat S ψ o (Fin.cons x a) :=
    List.forall_mem_map.mpr fun ψ hψ => (sat_ren S ψ _ _ _ _).mpr (h ψ hψ)
  induction d with
  | assumption h => exact fun _ _ g => g _ h
  | andIntro _ _ h k => exact fun o a g => ⟨h o a g, k o a g⟩
  | andLeft _ h => exact fun o a g => (h o a g).1
  | andRight _ h => exact fun o a g => (h o a g).2
  | orLeft _ h => exact fun o a g => .inl (h o a g)
  | orRight _ h => exact fun o a g => .inr (h o a g)
  | orElim _ _ _ h k l =>
    exact fun o a g => (h o a g).elim (fun x => k o a (more x g)) (fun x => l o a (more x g))
  | impIntro _ h => exact fun o a g x => h o a (more x g)
  | impElim _ _ h k => exact fun o a g => h o a g (k o a g)
  | contradiction _ h => exact fun o a g => by_contra fun x => h o a (more x g)
  | allObjIntro _ h => exact fun o a g x => h _ a (wObj x g)
  | allObjElim t _ h => exact fun o a g => (sat_putObj S t _ o a).mpr (h o a g _)
  | allArrIntro _ h => exact fun o a g x => h o _ (wArr x g)
  | allArrElim f _ h => exact fun o a g => (sat_putArr S f _ o a).mpr (h o a g _)
  | exObjIntro t _ h => exact fun o a g => ⟨_, (sat_putObj S t _ o a).mp (h o a g)⟩
  | exObjElim _ _ h k =>
    intro o a g
    obtain ⟨x, hx⟩ := h o a g
    exact (sat_ren S _ Fin.succ id (Fin.cons x o) a).mp (k _ a (more hx (wObj x g)))
  | exArrIntro f _ h => exact fun o a g => ⟨_, (sat_putArr S f _ o a).mp (h o a g)⟩
  | exArrElim _ _ h k =>
    intro o a g
    obtain ⟨x, hx⟩ := h o a g
    exact (sat_ren S _ id Fin.succ o (Fin.cons x a)).mp (k o _ (more hx (wArr x g)))
  | reflObj | reflArr => exact fun _ _ _ => rfl
  | replaceObj φ _ _ h k =>
    intro o a g
    have e := h o a g
    have e' : ObjTerm.eval S o a _ = ObjTerm.eval S o a _ := e
    exact (sat_putObj S _ φ o a).mpr (e' ▸ (sat_putObj S _ φ o a).mp (k o a g))
  | replaceArr φ _ _ h k =>
    intro o a g
    have e' : a _ = a _ := h o a g
    exact (sat_putArr S _ φ o a).mpr (e' ▸ (sat_putArr S _ φ o a).mp (k o a g))

/-- ∃ A (A = A). -/
def someObject : Formula n m := .exObj (.eqObj (.var 0) (.var 0))

/-- cat.duality.derivation, the closing paragraph. The sentence is false in the category without
objects. With one object variable in X it can be derived from no assumptions, and with X empty not
even from the axioms. For X empty there is no term. -/
theorem whyVariables :
    ¬ Holds (ofCategory.{0, 0} (Discrete PEmpty.{1})) someObject ∧
    Proves ([] : List (Formula 1 0)) someObject ∧ ¬ Proves CT someObject ∧
    IsEmpty (ObjTerm 0 0) := by
  have isFalse : ¬ Holds (ofCategory.{0, 0} (Discrete PEmpty.{1})) someObject :=
    fun ⟨x, _⟩ => x.as.elim
  refine ⟨isFalse, ⟨.exObjIntro (.var 0) (.reflObj (.var 0))⟩, fun ⟨d⟩ => isFalse ?_, ⟨fun t => ?_⟩⟩
  · exact sound _ d _ _ ((models_iff _).mpr (categoryAxioms _))
  · cases t with
    | var i | src i | tar i => exact i.elim0

end Arche.Lessons.Category.FormalDerivations
