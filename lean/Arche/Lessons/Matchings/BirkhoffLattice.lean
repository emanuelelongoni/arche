import Mathlib

namespace Arche.Lessons.Matchings.BirkhoffLattice
open Finset
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

def Irr (p : L) := p ≠ ⊥ ∧ ∀ x y, p = x ⊔ y → p = x ∨ p = y

def D (x : L) : Set {p : L // Irr p} := {p | p.val ≤ x}

-- Step 1, expressed by the universal property of a join.
lemma generated (x b : L) (h : ∀ p : {p : L // Irr p}, p ∈ D x → p.val ≤ b) :
    x ≤ b := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hz : x = ⊥
    · exact hz ▸ bot_le
    by_cases hi : Irr x
    · exact h ⟨x,hi⟩ le_rfl
    unfold Irr at hi
    push Not at hi
    obtain ⟨y,z,e,hy,hz'⟩ := hi hz
    have yl : y < x := lt_of_le_of_ne (by rw [e]; exact le_sup_left : y ≤ x) (Ne.symm hy)
    have zl : z < x := lt_of_le_of_ne (by rw [e]; exact le_sup_right : z ≤ x) (Ne.symm hz')
    have by' := ih y yl (fun p hp => h p (le_trans hp yl.le))
    have bz := ih z zl (fun p hp => h p (le_trans hp zl.le))
    exact e.symm ▸ sup_le by' bz

omit [Fintype L] in
lemma prime {p x y : L} (hp : Irr p) (h : p ≤ x ⊔ y) : p ≤ x ∨ p ≤ y := by
  have e : p = p ⊓ x ⊔ p ⊓ y := by rw [← inf_sup_left, inf_eq_left.mpr h]
  exact (hp.2 _ _ e).imp (fun a => inf_eq_left.mp a.symm) (fun a => inf_eq_left.mp a.symm)

omit [Fintype L] in
lemma belowJoin (p : {p : L // Irr p}) (s : Finset {p : L // Irr p})
    (h : p.val ≤ s.sup Subtype.val) : ∃ q ∈ s, p ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (p.property.1 (le_bot_iff.mp (by simpa using h))).elim
  | @insert a s ha ih =>
    rw [sup_insert] at h
    rcases prime p.property h with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨q,hq,l⟩ := ih h
    exact ⟨q,mem_insert_of_mem hq,l⟩

def lower (x : L) : {s : Set {p : L // Irr p} // IsLowerSet s} :=
  ⟨D x, fun _ _ h h' => le_trans h h'⟩

/-- comb.order.birkhoff.proof. Representation by lower sets of irreducibles. -/
theorem representation :
    Function.Bijective (lower (L := L)) ∧
    ∀ x y : L, D (x ⊓ y) = D x ∩ D y ∧ D (x ⊔ y) = D x ∪ D y := by
  classical
  have ops : ∀ x y : L, D (x ⊓ y) = D x ∩ D y ∧ D (x ⊔ y) = D x ∪ D y := by
    intro x y
    constructor
    · ext p
      exact le_inf_iff
    · ext p
      exact ⟨prime p.property, fun h => Or.elim h
        (fun a => le_sup_of_le_left a) (fun a => le_sup_of_le_right a)⟩
  refine ⟨⟨?_,?_⟩,ops⟩
  · intro x y e
    have he : D x = D y := congrArg Subtype.val e
    exact le_antisymm (generated x y (fun p hp => (show p ∈ D y from he ▸ hp) : ∀ p, p ∈ D x → p.val ≤ y))
      (generated y x (fun p hp => (show p ∈ D x from he.symm ▸ hp) : ∀ p, p ∈ D y → p.val ≤ x))
  · rintro ⟨s,hs⟩
    refine ⟨s.toFinset.sup Subtype.val, Subtype.ext ?_⟩
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,l⟩ := belowJoin p s.toFinset h
      exact hs l (Set.mem_toFinset.mp hq)
    · intro h
      exact le_sup (f := Subtype.val) (Set.mem_toFinset.mpr h)


end Arche.Lessons.Matchings.BirkhoffLattice
