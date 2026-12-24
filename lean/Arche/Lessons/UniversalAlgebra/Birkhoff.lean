import Mathlib.Data.Set.Countable
import Arche.Lessons.UniversalAlgebra.Free

/-! # Birkhoff's theorem on varieties

All sets of the theorem (the signature, the algebras, the index sets of products) lie in one
universe `u`. -/

namespace Arche.Lessons.UniversalAlgebra.Birkhoff
open Free
universe u x
variable {σ : Signature.{u}}

/-- `K` consists of all algebras in which the identities of the set `E` hold. -/
def DefinedBy {X : Type x} (K : Alg.{u,u} σ → Prop) (E : Set (Term σ X × Term σ X)) : Prop :=
  ∀ A, K A ↔ ∀ p ∈ E, Holds A p.1 p.2

/-- A variety: the class of a set of identities in the variables `x₀, x₁, …`. -/
def IsVariety (K : Alg.{u,u} σ → Prop) : Prop :=
  ∃ E : Set (Term σ ℕ × Term σ ℕ), DefinedBy K E

/-- Closed under homomorphic images, subalgebras and products. The index set may be empty. -/
structure Closed (K : Alg.{u,u} σ → Prop) : Prop where
  image : ∀ A B (f : Hom A B), Function.Surjective f → K A → K B
  sub : ∀ A (S : Subalg A), K A → K S.alg
  prod : ∀ (I : Type u) (A : I → Alg σ), (∀ i, K (A i)) → K (prod A)

/-! ## Step 1 -/

lemma holds_image {X : Type x} {A B : Alg.{u,u} σ} (f : Hom A B) (hf : Function.Surjective f)
    {t t' : Term σ X} (h : Holds A t t') : Holds B t t' := by
  intro b
  choose g hg using hf
  have e : b = fun y => f (g (b y)) := funext fun y => (hg (b y)).symm
  rw [e, ← f.map_value (fun y => g (b y)), ← f.map_value (fun y => g (b y)), h]

lemma holds_sub {X : Type x} {A : Alg.{u,u} σ} (S : Subalg A) {t t' : Term σ X} (h : Holds A t t') :
    Holds S.alg t t' := by
  intro a
  let j : Hom S.alg A := ⟨Subtype.val, fun _ _ => rfl⟩
  apply Subtype.val_injective
  change j (value a t) = j (value a t')
  rw [j.map_value, j.map_value, h]

lemma holds_prod {X : Type x} {I : Type u} (A : I → Alg.{u,u} σ) {t t' : Term σ X}
    (h : ∀ i, Holds (A i) t t') : Holds (prod A) t t' := by
  intro a
  funext i
  let p : Hom (prod A) (A i) := ⟨fun z => z i, fun _ _ => rfl⟩
  change p (value a t) = p (value a t')
  rw [p.map_value, p.map_value, h i]

/-- Step 1. A variety is closed under the three constructions; the variables may form any set. -/
lemma closed_of_defined {X : Type x} {K : Alg.{u,u} σ → Prop} {E : Set (Term σ X × Term σ X)}
    (h : DefinedBy K E) : Closed K where
  image A B f hf m := (h B).mpr fun p hp => holds_image f hf ((h A).mp m p hp)
  sub A S m := (h S.alg).mpr fun p hp => holds_sub S ((h A).mp m p hp)
  prod _ A m := (h _).mpr fun p hp => holds_prod A fun i => (h (A i)).mp (m i) p hp

/-! ## Step 2 -/

/-- A closed class contains the isomorphic copies of its members. -/
lemma Closed.iso {K : Alg.{u,u} σ → Prop} (c : Closed K) {A B : Alg.{u,u} σ} (h : Isomorphic A B)
    (m : K B) : K A := by
  obtain ⟨f, inj, sur⟩ := h
  choose g hg using sur
  refine c.image B A ⟨g, fun s b => inj ?_⟩ (fun a => ⟨f a, inj (hg _)⟩) m
  rw [hg, f.map_op]
  simp only [hg]

/-- Step 2. A closed class contains its free algebras. -/
lemma Closed.free {K : Alg.{u,u} σ → Prop} (c : Closed K) (X : Type u) : K (F K X) := by
  obtain ⟨I, A, hA, S, iso⟩ := embeds K X
  exact c.iso iso (c.sub _ S (c.prod I A hA))

/-! ## Step 3 -/

/-- The variables of a term. -/
def vars {X : Type x} : Term σ X → Set X
  | .var y => {y}
  | .app _ t => ⋃ i, vars (t i)

/-- A term contains only finitely many variables. -/
lemma vars_finite {X : Type x} (t : Term σ X) : (vars t).Finite := by
  induction t with
  | var y => exact Set.finite_singleton y
  | app c t ih => exact Set.finite_iUnion ih

lemma value_congr {X : Type x} {A : Alg.{u,u} σ} {a b : X → A} (t : Term σ X)
    (h : ∀ y ∈ vars t, a y = b y) : value a t = value b t := by
  induction t with
  | var y => exact h y rfl
  | app c t ih =>
    exact congrArg (A.op c) (funext fun i => ih i fun y hy => h y (Set.mem_iUnion.mpr ⟨i, hy⟩))

/-- Rename the variables. -/
def rename {X : Type x} (r : X → ℕ) (t : Term σ X) : Term σ ℕ := value (A := T σ ℕ) (fun y => .var (r y)) t

lemma value_rename {X : Type x} {A : Alg.{u,u} σ} (r : X → ℕ) (b : ℕ → A) (t : Term σ X) :
    value b (rename r t) = value (fun y => b (r y)) t :=
  (evaluation b).map_value (fun y => Term.var (r y)) t

/-- If the identities of `K` in countably many variables hold in `A`, all identities of `K` do. -/
lemma models_all {K : Alg.{u,u} σ → Prop} {A : Alg.{u,u} σ} (h : Models K ℕ A) (X : Type x) :
    Models K X A := by
  intro t t' i a
  -- rename the finitely many variables of the two terms
  obtain ⟨r, inj⟩ := Set.countable_iff_exists_injOn.mp
    ((vars_finite t).union (vars_finite t')).countable
  classical
  let b : ℕ → A := fun n =>
    if e : ∃ y ∈ vars t ∪ vars t', r y = n then a e.choose else value a t
  have hb : ∀ y ∈ vars t ∪ vars t', b (r y) = a y := by
    intro y hy
    have e : ∃ z ∈ vars t ∪ vars t', r z = r y := ⟨y, hy, rfl⟩
    simp only [b, dite_eq_left e]
    exact congrArg a (inj e.choose_spec.1 hy e.choose_spec.2)
  have k : Holds A (rename r t) (rename r t') := by
    apply h
    intro B hB c
    rw [value_rename, value_rename, i B hB]
  have := k b
  rwa [value_rename, value_rename, value_congr t fun y hy => hb y (.inl hy),
    value_congr t' fun y hy => hb y (.inr hy)] at this

/-- Step 3. A closed class is defined by the set of its identities in countably many variables:
an algebra in which they hold is an image of the free algebra on its own elements. -/
lemma Closed.defined {K : Alg.{u,u} σ → Prop} (c : Closed K) :
    DefinedBy K {p : Term σ ℕ × Term σ ℕ | ∀ B, K B → Holds B p.1 p.2} := by
  intro A
  constructor
  · exact fun m p hp => hp A m
  · intro h
    have m : Models K A A := models_all (fun t t' i => h (t, t') i) A
    exact c.image _ A (lift m id) (fun y => ⟨cls K (.var y), rfl⟩) (c.free A)

/-- `alg.universal.birkhoff.proof`. A class of algebras is a variety if and only if it is closed
under images, subalgebras and products. The last part shows that identities over any set of
variables in place of `x₀, x₁, …` give no further classes. -/
theorem birkhoff (K : Alg.{u,u} σ → Prop) :
    (IsVariety K ↔ Closed K) ∧
    ∀ (X : Type x) (E : Set (Term σ X × Term σ X)), DefinedBy K E → IsVariety K :=
  ⟨⟨fun ⟨_, h⟩ => closed_of_defined h, fun c => ⟨_, c.defined⟩⟩,
    fun _ _ h => ⟨_, (closed_of_defined h).defined⟩⟩

end Arche.Lessons.UniversalAlgebra.Birkhoff
