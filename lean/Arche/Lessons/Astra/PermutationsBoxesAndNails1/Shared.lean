import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Shared
noncomputable section

open Equiv Finset
variable {X : Type*} [LinearOrder X]

/-- At the start of a turn, the least unseen slip. Default unused at game end. -/
def first (T : Finset X) (p : X) := if h : T.Nonempty then T.min' h else p

lemma first_mem {T : Finset X} (h : T.Nonempty) (p : X) : first T p ∈ T := by
  simpa only [first, dite_eq_left h] using T.min'_mem h

/-- s is the placement, B the still closed boxes, p the current person,
b the last slip (initially p), k the number newly opened this turn. -/
structure Pick (X : Type*) [LinearOrder X] where
  next : Perm X → Finset X → X → X → ℕ → X
  fresh : ∀ s B p b k, B.Nonempty → next s B p b k ∈ B
  known : ∀ s r B p b k, (∀ a, a ∉ B → s a = r a) → next s B p b k = next r B p b k

/-- Each tick opens exactly one new box. -/
def trace (P : Pick X) (s : Perm X) : ℕ → Finset X → X → X → ℕ → List X
  | 0, _, _, _, _ => []
  | n+1, B, p, b, k =>
    let a := P.next s B p b k
    let t := s a
    let D := B.erase a
    let q := first (D.image s) p
    t :: (if t = p then trace P s n D q q 0 else trace P s n D p t (k+1))

/-- The order alone determines the turn lengths. T is the set of unseen slips. -/
def Good (m : ℕ) : Finset X → X → ℕ → List X → Prop
  | _, _, _, [] => True
  | T, p, k, t :: ts =>
    k < m ∧ (if t = p then Good m (T.erase t) (first (T.erase t) p) 0 ts
      else Good m (T.erase t) p (k+1) ts)

variable [Fintype X]

def order (P : Pick X) (u : X) (s : Perm X) : List X :=
  trace P s (Fintype.card X) univ (first univ u) (first univ u) 0

def Short (m : ℕ) (u : X) (ts : List X) := Good m univ (first univ u) 0 ts

omit [Fintype X] in
lemma image_erase (s : Perm X) (B : Finset X) (a : X) :
    (B.erase a).image s = (B.image s).erase (s a) := by
  ext x
  obtain ⟨y,rfl⟩ := s.surjective x
  simp [Finset.mem_image, s.injective.eq_iff]

lemma image_all (s : Perm X) : univ.image s = univ :=
  Finset.eq_univ_of_forall fun x => by
    obtain ⟨y,rfl⟩ := s.surjective x
    exact mem_image_of_mem _ (mem_univ _)


end
end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Shared
