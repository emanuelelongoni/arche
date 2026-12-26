import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic

/-! `x.set.order.two-rules.solution`: order-preserving maps of a complete lattice that commute have
a common fixed point. -/

namespace Arche.Lessons.Next.N8Order.TwoRules

variable {L : Type*} [CompleteLattice L]

/-- Step 1. If `f` raises or keeps all elements of `A`, then it raises or keeps the supremum. -/
lemma raises_sup {f : L → L} (hf : Monotone f) {A : Set L} (hA : ∀ x ∈ A, x ≤ f x) :
    sSup A ≤ f (sSup A) :=
  sSup_le fun x hx => (hA x hx).trans (hf (le_sSup hx))

/-- Steps 1 and 2, part (a): the supremum `z` of all `x` with `x ≤ f x` and `x ≤ g x` is a common
fixed point. -/
theorem part_a {f g : L → L} (hf : Monotone f) (hg : Monotone g) (hfg : ∀ x, f (g x) = g (f x)) :
    f (sSup {x | x ≤ f x ∧ x ≤ g x}) = sSup {x | x ≤ f x ∧ x ≤ g x} ∧
    g (sSup {x | x ≤ f x ∧ x ≤ g x}) = sSup {x | x ≤ f x ∧ x ≤ g x} := by
  set A : Set L := {x | x ≤ f x ∧ x ≤ g x} with hA
  set z := sSup A with hz
  -- Step 1
  have zf : z ≤ f z := raises_sup hf fun x hx => hx.1
  have zg : z ≤ g z := raises_sup hg fun x hx => hx.2
  -- Step 2
  have fA : f z ∈ A := ⟨hf zf, (hf zg).trans_eq (hfg z)⟩
  have gA : g z ∈ A := ⟨(hg zf).trans_eq (hfg z).symm, hg zg⟩
  exact ⟨(le_sSup fA).antisymm zf, (le_sSup gA).antisymm zg⟩

/-- Step 3, part (b): the constant maps with the values `0` and `1` on the lattice `{0, 1}`. -/
theorem part_b : ∃ f g : Bool → Bool, Monotone f ∧ Monotone g ∧ ¬ (∀ x, f (g x) = g (f x)) ∧
    ¬ ∃ x, f x = x ∧ g x = x := by
  refine ⟨fun _ => false, fun _ => true, monotone_const, monotone_const, by simp, ?_⟩
  rintro ⟨x, h0, h1⟩
  exact Bool.false_ne_true (h0.trans h1.symm)

/-- Step 4, part (c): the supremum of all elements that every map of the set `F` raises or keeps
is a fixed point of every map of `F`. -/
theorem part_c {F : Set (L → L)} (mono : ∀ f ∈ F, Monotone f)
    (comm : ∀ f ∈ F, ∀ g ∈ F, ∀ x, f (g x) = g (f x)) :
    ∀ f ∈ F, f (sSup {x | ∀ g ∈ F, x ≤ g x}) = sSup {x | ∀ g ∈ F, x ≤ g x} := by
  intro f hf
  set A : Set L := {x | ∀ g ∈ F, x ≤ g x} with hA
  set z := sSup A with hz
  have raised : ∀ g ∈ F, z ≤ g z := fun g hg => raises_sup (mono g hg) fun x hx => hx g hg
  have fA : f z ∈ A := fun g hg => (mono f hf (raised g hg)).trans_eq (comm f hf g hg z)
  exact (le_sSup fA).antisymm (raised f hf)

/-- `x.set.order.two-rules.solution`. (a) Two commuting order-preserving maps of a complete lattice
have a common fixed point, namely the supremum of all elements that both raise or keep. (b) Without
commutation this can fail. (c) The same holds for every set of maps, each two of which commute. -/
theorem two_rules :
    (∀ (L : Type*) [CompleteLattice L] (f g : L → L), Monotone f → Monotone g →
      (∀ x, f (g x) = g (f x)) →
      ∃ x, x = sSup {x | x ≤ f x ∧ x ≤ g x} ∧ f x = x ∧ g x = x) ∧
    (∃ f g : Bool → Bool, Monotone f ∧ Monotone g ∧ ¬ (∀ x, f (g x) = g (f x)) ∧
      ¬ ∃ x, f x = x ∧ g x = x) ∧
    (∀ (L : Type*) [CompleteLattice L] (F : Set (L → L)), (∀ f ∈ F, Monotone f) →
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ x, f (g x) = g (f x)) → ∃ x, ∀ f ∈ F, f x = x) := by
  refine ⟨fun L _ f g hf hg hfg => ⟨_, rfl, part_a hf hg hfg⟩, part_b, fun L _ F mono comm =>
    ⟨_, part_c mono fun f hf g hg x => ?_⟩⟩
  by_cases h : f = g
  · rw [h]
  · exact comm f hf g hg h x

end Arche.Lessons.Next.N8Order.TwoRules
