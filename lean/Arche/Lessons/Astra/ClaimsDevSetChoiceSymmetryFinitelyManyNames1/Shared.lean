import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic

/-!
The hierarchy over triples of atoms for `logic.symmetric.things`, with r = 3.
As in Mathlib's `PSet` construction the branches at a set may be indexed by
any small type. Here leaves labelled by atoms are distinct from all sets,
including a node with no children. Membership is well-founded on the quotient.
-/

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Shared

universe u

/-- All simultaneous turns, including ones moving infinitely many triples. -/
abbrev Turn := Multiplicative (ℕ → ZMod 3)

private inductive Tree : Type (u + 1) where
  | leaf (n : ℕ) (i : ZMod 3)
  | node (I : Type u) (f : I → Tree)

/-- At a node each child must be matched in both directions. Repetitions
and changes of index do not alter the resulting set. -/
private def Same : Tree → Tree → Prop
  | .leaf n i, .leaf m j => n = m ∧ i = j
  | .node _ f, .node _ g =>
      (∀ i, ∃ j, Same (f i) (g j)) ∧ ∀ j, ∃ i, Same (f i) (g j)
  | _, _ => False

private lemma same_refl (a : Tree) : Same a a := by
  induction a with
  | leaf => exact ⟨rfl, rfl⟩
  | node _ _ ih => exact ⟨fun i => ⟨i, ih i⟩, fun i => ⟨i, ih i⟩⟩

private lemma same_common (a b c : Tree) (p : Same a b) (q : Same c b) : Same a c := by
  induction a generalizing b c with
  | leaf =>
    cases b with
    | node => exact False.elim p
    | leaf =>
      cases c with
      | node => exact False.elim q
      | leaf => exact ⟨p.1.trans q.1.symm, p.2.trans q.2.symm⟩
  | node _ _ ih =>
    cases b with
    | leaf => exact False.elim p
    | node =>
      cases c with
      | leaf => exact False.elim q
      | node =>
        constructor
        · intro i
          obtain ⟨j, h⟩ := p.1 i
          obtain ⟨k, l⟩ := q.2 j
          exact ⟨k, ih i _ _ h l⟩
        · intro k
          obtain ⟨j, l⟩ := q.1 k
          obtain ⟨i, h⟩ := p.2 j
          exact ⟨i, ih i _ _ h l⟩

private lemma same_symm {a b : Tree} (p : Same a b) : Same b a :=
  same_common b b a (same_refl b) p

private def treeSetoid : Setoid Tree where
  r := Same
  iseqv := ⟨same_refl, same_symm, fun p q => same_common _ _ _ p (same_symm q)⟩

/-- The extensional universe of sets over the given atoms. -/
def V : Type (u + 1) := Quotient treeSetoid.{u}

private def pack : Tree → V := Quotient.mk treeSetoid

private theorem pack_eq {a b : Tree} : pack a = pack b ↔ Same a b :=
  Quotient.eq

private def rep (x : V) : Tree := Quotient.out x

private theorem pack_rep (x : V) : pack (rep x) = x := Quotient.out_eq x

private lemma node_eq {I J : Type u} (f : I → Tree.{u}) (g : J → Tree.{u}) :
    pack (.node I f) = pack (.node J g) ↔
      Set.range (fun i => pack (f i)) = Set.range (fun j => pack (g j)) := by
  rw [pack_eq, Same, Set.Subset.antisymm_iff, Set.range_subset_iff, Set.range_subset_iff]
  simp only [Set.mem_range, ← pack_eq]
  exact and_congr (forall_congr' fun _ => exists_congr fun _ => eq_comm) Iff.rfl

private def children : Tree → Set V
  | .leaf _ _ => ∅
  | .node _ f => Set.range fun i => pack (f i)

/-- The elements of an object. -/
def members : V → Set V :=
  Quotient.lift (s := treeSetoid) children (by
    intro a b h
    change Same a b at h
    cases a <;> cases b
    · rfl
    · exact False.elim h
    · exact False.elim h
    · exact (node_eq _ _).mp (pack_eq.mpr h))

/-- The ith atom of triple n. -/
def atom (n : ℕ) (i : ZMod 3) : V := pack (.leaf n i)

/-- Form the set of all values of any small family. -/
def mk {I : Type u} (f : I → V.{u}) : V.{u} :=
  pack (.node I fun i => rep (f i))

/-- A set is an object built by the node constructor. -/
def IsSet (x : V.{u}) : Prop := ∃ (I : Type u) (f : I → V.{u}), x = mk f

theorem present {x : V.{u}} (hx : IsSet x) : ∃ (I : Type u) (f : I → V.{u}), x = mk f :=
  hx

@[simp] theorem members_mk {I : Type u} (f : I → V.{u}) :
    members (mk f) = Set.range f := by
  change Set.range (fun i => pack (rep (f i))) = _
  simp only [pack_rep]

@[simp] theorem isSet_mk {I : Type u} (f : I → V.{u}) : IsSet (mk f) := ⟨I, f, rfl⟩

@[simp] theorem members_atom (n : ℕ) (i : ZMod 3) : members (atom.{u} n i) = ∅ := rfl

@[simp] theorem not_isSet_atom (n : ℕ) (i : ZMod 3) : ¬ IsSet (atom.{u} n i) := by
  rintro ⟨I, f, h⟩
  unfold atom mk at h
  exact pack_eq.mp h

@[simp] theorem atom_inj {n m : ℕ} {i j : ZMod 3} :
    atom.{u} n i = atom m j ↔ n = m ∧ i = j :=
  pack_eq

theorem set_ext {x y : V} (hx : IsSet x) (hy : IsSet y) (he : members x = members y) :
    x = y := by
  obtain ⟨I, f, rfl⟩ := hx
  obtain ⟨J, g, rfl⟩ := hy
  rw [members_mk, members_mk] at he
  unfold mk
  rw [node_eq]
  simpa only [pack_rep] using he

private theorem node_mk {I : Type u} (f : I → Tree.{u}) :
    pack (.node I f) = mk (fun i => pack (f i)) := by
  unfold mk
  rw [node_eq]
  simp only [pack_rep]

theorem atom_or_set (x : V) : (∃ n i, x = atom n i) ∨ IsSet x := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep x
  cases t with
  | leaf n i => exact .inl ⟨n, i, rfl⟩
  | node I f => exact .inr ⟨I, _, node_mk f⟩

theorem mem_wf : WellFounded (fun x y : V.{u} => x ∈ members y) := by
  constructor
  intro x
  obtain ⟨t, rfl⟩ := Quotient.exists_rep x
  change Acc (fun a b : V.{u} => a ∈ members b) (pack t)
  induction t with
  | leaf => exact .intro _ fun _ h => False.elim h
  | node I f ih =>
    constructor
    intro y hy
    obtain ⟨i, rfl⟩ := show y ∈ Set.range (fun i => pack (f i)) from hy
    exact ih i

/-! A turn moves the labels and acts recursively on each member of a set. -/

private def move (z : Turn) : Tree → Tree
  | .leaf n i => .leaf n (i + z.toAdd n)
  | .node I f => .node I (fun i => move z (f i))

private theorem move_same (z : Turn) (a b : Tree) (h : Same a b) :
    Same (move z a) (move z b) := by
  induction a generalizing b with
  | leaf =>
    cases b with
    | node => exact False.elim h
    | leaf => exact ⟨h.1, by rw [h.1, h.2]⟩
  | node _ _ ih =>
    cases b with
    | leaf => exact False.elim h
    | node =>
      constructor
      · intro i
        obtain ⟨j, p⟩ := h.1 i
        exact ⟨j, ih i _ p⟩
      · intro j
        obtain ⟨i, p⟩ := h.2 j
        exact ⟨i, ih i _ p⟩

private theorem move_one (t : Tree) : move 1 t = t := by
  induction t with
  | leaf => simp [move]
  | node I f ih => exact congrArg (Tree.node I) (funext ih)

private theorem move_mul (z w : Turn) (t : Tree) : move (z * w) t = move z (move w t) := by
  induction t with
  | leaf n i => simp [move, add_assoc, add_comm (z.toAdd n)]
  | node I f ih => exact congrArg (Tree.node I) (funext ih)

instance : MulAction Turn V where
  smul z := Quotient.lift (s := treeSetoid) (fun a => pack (move z a))
    (fun a b h => pack_eq.mpr (move_same z a b h))
  one_smul x := Quotient.inductionOn x fun t => congrArg pack (move_one t)
  mul_smul z w x := Quotient.inductionOn x fun t => congrArg pack (move_mul z w t)

@[simp] theorem smul_atom (z : Turn) (n : ℕ) (i : ZMod 3) :
    z • atom.{u} n i = atom n (i + z.toAdd n) := rfl

@[simp] theorem smul_mk (z : Turn) {I : Type u} (f : I → V.{u}) :
    z • mk f = mk (fun i => z • f i) := by
  change pack (.node I (fun i => move z (rep (f i)))) = _
  rw [node_mk]
  apply congrArg mk
  funext i
  change z • pack (rep (f i)) = _
  rw [pack_rep]

@[simp] theorem smul_mem (z : Turn) (x y : V) :
    z • x ∈ members (z • y) ↔ x ∈ members y := by
  rcases atom_or_set y with ⟨n, i, rfl⟩ | ⟨I, f, rfl⟩
  · simp
  rw [smul_mk, members_mk, members_mk]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, MulAction.injective z h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The same constructor for ordinary families such as a sequence or a pair. -/
def small {I : Type} (f : I → V.{u}) : V.{u} := mk (fun i : ULift.{u} I => f i.down)

@[simp] theorem members_small {I : Type} (f : I → V.{u}) :
    members (small f) = Set.range f := by
  rw [small, members_mk]
  ext x
  exact ⟨fun ⟨i, h⟩ => ⟨i.down, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩

@[simp] theorem isSet_small {I : Type} (f : I → V.{u}) : IsSet (small f) :=
  isSet_mk _

@[simp] theorem smul_small (z : Turn) {I : Type} (f : I → V.{u}) :
    z • small f = small (fun i => z • f i) :=
  smul_mk z _

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Shared
