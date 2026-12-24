import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # The free algebra of a class

Signatures, algebras, terms and congruences as in `alg.universal.variety`, and the two properties
of the algebra `F_K(X)` of `alg.universal.free`. Operations of `n` places take a family
indexed by `Fin n`. The class `K`, the set `X` and the signature lie in arbitrary universes. -/

namespace Arche.Lessons.UniversalAlgebra.Free
universe s v w x

/-! ## Algebras -/

/-- Symbols, each with a number of places. -/
structure Signature where
  Sym : Type s
  places : Sym → ℕ

/-- An algebra: a set, possibly empty, with an operation for each symbol. -/
structure Alg (σ : Signature.{s}) where
  carrier : Type v
  op : ∀ c : σ.Sym, (Fin (σ.places c) → carrier) → carrier

variable {σ : Signature.{s}}

instance : CoeSort (Alg.{s,v} σ) (Type v) := ⟨Alg.carrier⟩

/-- A homomorphism respects all operations. -/
@[ext] structure Hom (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) where
  toFun : A → B
  map_op : ∀ c a, toFun (A.op c a) = B.op c (fun i => toFun (a i))

instance (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : CoeFun (Hom A B) (fun _ => A → B) := ⟨Hom.toFun⟩

def Hom.comp {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} {C : Alg.{s,x} σ} (g : Hom B C) (f : Hom A B) :
    Hom A C where
  toFun a := g (f a)
  map_op c a := by rw [f.map_op, g.map_op]

/-- Two algebras are isomorphic if there is a bijective homomorphism. -/
def Isomorphic (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : Prop :=
  ∃ f : Hom A B, Function.Bijective f

/-- A subalgebra is a subset closed under all operations. -/
structure Subalg (A : Alg.{s,v} σ) where
  set : Set A
  closed : ∀ c a, (∀ i, a i ∈ set) → A.op c a ∈ set

def Subalg.alg {A : Alg.{s,v} σ} (S : Subalg A) : Alg.{s,v} σ where
  carrier := S.set
  op c a := ⟨A.op c (fun i => (a i).1), S.closed c _ fun i => (a i).2⟩

/-- The product has the operations in each component. -/
def prod {I : Type w} (A : I → Alg.{s,v} σ) : Alg.{s, max w v} σ where
  carrier := ∀ i, A i
  op c a := fun i => (A i).op c (fun j => a j i)

/-- The image of a homomorphism. -/
def Hom.range {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} (f : Hom A B) : Subalg B where
  set := Set.range f
  closed c a h := by
    choose b hb using h
    exact ⟨A.op c b, by rw [f.map_op]; simp only [hb]⟩

/-! ## Terms -/

/-- Terms over a set `X` of variables. -/
inductive Term (σ : Signature.{s}) (X : Type x) : Type (max s x)
  | var : X → Term σ X
  | app (c : σ.Sym) : (Fin (σ.places c) → Term σ X) → Term σ X

/-- The algebra `T(X)`. -/
def T (σ : Signature.{s}) (X : Type x) : Alg.{s, max s x} σ := ⟨Term σ X, Term.app⟩

/-- The value `t(a)`. -/
def value {X : Type x} {A : Alg.{s,v} σ} (a : X → A) : Term σ X → A
  | .var y => a y
  | .app c t => A.op c (fun i => value a (t i))

/-- Evaluation is a homomorphism. -/
def evaluation {X : Type x} {A : Alg.{s,v} σ} (a : X → A) : Hom (T σ X) A := ⟨value a, fun _ _ => rfl⟩

/-- Homomorphisms respect terms. -/
lemma Hom.map_value {X : Type x} {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} (f : Hom A B) (a : X → A)
    (t : Term σ X) : f (value a t) = value (fun y => f (a y)) t := by
  induction t with
  | var y => rfl
  | app c t ih => simp only [value, f.map_op, ih]

/-- Evaluation is the only homomorphism on `T(X)` with the given values at the variables. -/
lemma evaluation_unique {X : Type x} {A : Alg.{s,v} σ} (g : Hom (T σ X) A) (t : Term σ X) :
    g t = value (fun y => g (Term.var y)) t := by
  induction t with
  | var y => rfl
  | app c t ih => exact (g.map_op c t).trans (congrArg (A.op c) (funext ih))

/-- The identity `t ≈ t'` holds in `A`. -/
def Holds {X : Type x} (A : Alg.{s,v} σ) (t t' : Term σ X) : Prop := ∀ a : X → A, value a t = value a t'

/-! ## Congruences -/

/-- An equivalence relation that respects the operations. -/
structure Cong (A : Alg.{s,v} σ) where
  rel : A → A → Prop
  equiv : Equivalence rel
  respects : ∀ c a b, (∀ i, rel (a i) (b i)) → rel (A.op c a) (A.op c b)

/-- The kernel of a homomorphism. -/
def ker {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} (f : Hom A B) : Cong A where
  rel a b := f a = f b
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  respects c a b h := by rw [f.map_op, f.map_op]; exact congrArg _ (funext h)

/-- An intersection of congruences is a congruence. -/
def inter {A : Alg.{s,v} σ} (S : Set (Cong A)) : Cong A where
  rel a b := ∀ α ∈ S, α.rel a b
  equiv := ⟨fun _ α _ => α.equiv.refl _, fun h α m => α.equiv.symm (h α m),
    fun h k α m => α.equiv.trans (h α m) (k α m)⟩
  respects c a b h α m := α.respects c a b fun i => h i α m

def Cong.setoid {A : Alg.{s,v} σ} (α : Cong A) : Setoid A := ⟨α.rel, α.equiv⟩

/-- The algebra `A/α` of the classes. -/
noncomputable def Cong.quotient {A : Alg.{s,v} σ} (α : Cong A) : Alg.{s,v} σ where
  carrier := Quotient α.setoid
  op c a := Quotient.mk α.setoid (A.op c (fun i => (a i).out))

/-- The homomorphism `A → A/α`. -/
noncomputable def Cong.proj {A : Alg.{s,v} σ} (α : Cong A) : Hom A α.quotient where
  toFun := Quotient.mk α.setoid
  map_op c a := Quotient.sound (α.respects c _ _ fun i =>
    α.equiv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk α.setoid (a i)))))

lemma Cong.proj_eq {A : Alg.{s,v} σ} (α : Cong A) (a b : A) : α.proj a = α.proj b ↔ α.rel a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma Cong.proj_surjective {A : Alg.{s,v} σ} (α : Cong A) : Function.Surjective α.proj :=
  Quotient.mk_surjective

/-- A homomorphism that identifies related elements factors through the quotient. -/
noncomputable def Cong.factor {A : Alg.{s,v} σ} (α : Cong A) {B : Alg.{s,w} σ} (f : Hom A B)
    (h : ∀ a b, α.rel a b → f a = f b) : Hom α.quotient B where
  toFun := Quotient.lift f h
  map_op c a := by
    change f (A.op c _) = _
    rw [f.map_op]
    congr 1
    funext i
    conv_rhs => rw [← Quotient.out_eq (a i)]
    rfl

/-! ## The free algebra -/
section
variable (K : Alg.{s,v} σ → Prop) (X : Type x)

/-- The relation `∼`: the intersection of the kernels of all evaluations in members of `K`. -/
def sim : Cong (T σ X) := inter {α | ∃ A : Alg.{s,v} σ, K A ∧ ∃ a : X → A, α = ker (evaluation a)}

/-- `F_K(X) = T(X)/∼`. -/
noncomputable def F : Alg.{s, max s x} σ := (sim K X).quotient

variable {X}

/-- The class of a term. -/
noncomputable def cls (t : Term σ X) : F K X := (sim K X).proj t

/-- Step 1. `t ∼ t'` means that `t ≈ t'` holds in all members of `K`. -/
lemma sim_iff (t t' : Term σ X) : (sim K X).rel t t' ↔ ∀ A, K A → Holds A t t' := by
  constructor
  · exact fun h A hA a => h _ ⟨A, hA, a, rfl⟩
  · rintro h _ ⟨A, hA, a, rfl⟩
    exact h A hA a

lemma cls_eq (t t' : Term σ X) : cls K t = cls K t' ↔ ∀ A, K A → Holds A t t' :=
  ((sim K X).proj_eq t t').trans (sim_iff K t t')

/-- All identities of `K` over `X` hold in `A`. -/
def Models (X : Type x) (A : Alg.{s,w} σ) : Prop :=
  ∀ t t' : Term σ X, (∀ B, K B → Holds B t t') → Holds A t t'

variable {K}

lemma Models.of_mem {A : Alg.{s,v} σ} (h : K A) : Models K X A := fun _ _ i => i A h

/-- Step 1. The evaluation factors through `F`. -/
noncomputable def lift {A : Alg.{s,w} σ} (h : Models K X A) (a : X → A) : Hom (F K X) A :=
  (sim K X).factor (evaluation a) fun t t' r => h t t' ((sim_iff K t t').mp r) a

lemma lift_cls {A : Alg.{s,w} σ} (h : Models K X A) (a : X → A) (t : Term σ X) :
    lift h a (cls K t) = value a t := rfl

/-- Step 1. The classes of the variables generate `F`, so the homomorphism is unique. -/
lemma lift_unique {A : Alg.{s,w} σ} (h : Models K X A) (a : X → A) (g : Hom (F K X) A)
    (hg : ∀ y, g (cls K (.var y)) = a y) : g = lift h a := by
  ext z
  obtain ⟨t, rfl⟩ := (sim K X).proj_surjective z
  rw [show lift h a ((sim K X).proj t) = value a t from rfl]
  refine (evaluation_unique (g.comp (sim K X).proj) t).trans ?_
  exact congrArg (fun b => value b t) (funext hg)

/-- Step 1, part (a). -/
lemma universal {A : Alg.{s,w} σ} (h : Models K X A) (a : X → A) :
    ∃ f : Hom (F K X) A, (∀ y, f (cls K (.var y)) = a y) ∧ (∀ t, f (cls K t) = value a t) ∧
      ∀ g : Hom (F K X) A, (∀ y, g (cls K (.var y)) = a y) → g = f :=
  ⟨lift h a, fun _ => rfl, lift_cls h a, lift_unique h a⟩

variable (K X)

/-- Step 2, part (b). For each pair of terms that can be told apart one algebra with one
evaluation is put into the product. -/
lemma embeds : ∃ (I : Type (max s x)) (A : I → Alg.{s,v} σ), (∀ i, K (A i)) ∧
    ∃ S : Subalg (prod A), Isomorphic (F K X) S.alg := by
  let I := {p : Term σ X × Term σ X // ¬ (sim K X).rel p.1 p.2}
  have sep (i : I) : ∃ A, K A ∧ ∃ a : X → A, value a i.1.1 ≠ value a i.1.2 := by
    have h := i.2
    rw [sim_iff] at h
    unfold Holds at h
    push Not at h
    obtain ⟨A, hA, a, ne⟩ := h
    exact ⟨A, hA, a, ne⟩
  choose A hA a ne using sep
  let f (i : I) : Hom (F K X) (A i) := lift (Models.of_mem (hA i)) (a i)
  let g : Hom (F K X) (prod A) := ⟨fun z i => f i z, fun c z => funext fun i => (f i).map_op c z⟩
  have inj : Function.Injective g := by
    intro z z' h
    obtain ⟨t, rfl⟩ := (sim K X).proj_surjective z
    obtain ⟨t', rfl⟩ := (sim K X).proj_surjective z'
    by_contra d
    have r : ¬ (sim K X).rel t t' := fun r => d (((sim K X).proj_eq t t').mpr r)
    exact ne ⟨(t, t'), r⟩ (congrFun h ⟨(t, t'), r⟩)
  refine ⟨I, A, hA, g.range, ⟨fun z => ⟨g z, z, rfl⟩, fun c z => Subtype.ext (g.map_op c z)⟩, ?_, ?_⟩
  · exact fun z z' h => inj (congrArg Subtype.val h)
  · rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩

/-- `alg.universal.free.proof`. The relation `t ∼ t'` that `t ≈ t'` holds in `K` is the congruence
`sim K X`; the quotient `F` has the universal property (a) for the members of `K` and for all
algebras in which the identities of `K` hold, and (b) it is isomorphic to a subalgebra of a product
of members of `K`. -/
theorem free :
    (∀ t t' : Term σ X, (sim K X).rel t t' ↔ ∀ A, K A → Holds A t t') ∧
    (∀ A : Alg.{s,v} σ, K A → ∀ a : X → A,
      ∃ f : Hom (F K X) A, (∀ y, f (cls K (.var y)) = a y) ∧ (∀ t, f (cls K t) = value a t) ∧
        ∀ g : Hom (F K X) A, (∀ y, g (cls K (.var y)) = a y) → g = f) ∧
    (∀ A : Alg.{s,w} σ, Models K X A → ∀ a : X → A,
      ∃ f : Hom (F K X) A, (∀ y, f (cls K (.var y)) = a y) ∧ (∀ t, f (cls K t) = value a t) ∧
        ∀ g : Hom (F K X) A, (∀ y, g (cls K (.var y)) = a y) → g = f) ∧
    ∃ (I : Type (max s x)) (A : I → Alg.{s,v} σ), (∀ i, K (A i)) ∧
      ∃ S : Subalg (prod A), Isomorphic (F K X) S.alg :=
  ⟨sim_iff K, fun _ h => universal (Models.of_mem h), fun _ h => universal h, embeds K X⟩
end
end Arche.Lessons.UniversalAlgebra.Free
