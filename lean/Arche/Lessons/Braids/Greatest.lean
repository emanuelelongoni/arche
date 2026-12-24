import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-! # When a finite ordered set has a greatest element -/

namespace Arche.Lessons.Braids.Greatest

section
variable {A : Type*} [PartialOrder A] [Finite A]

/-- Step 1: there is only one maximal element. -/
lemma one_maximal (bot : A) (hbot : ∀ a, bot ≤ a)
    (h : ∀ u c d : A, u ⋖ c → u ⋖ d → ∃ m, c ≤ m ∧ d ≤ m)
    (y z : A) (hy : IsMax y) (hz : IsMax z) : y = z := by
  by_contra ne
  let S : Set A := {u | ∃ y z, IsMax y ∧ IsMax z ∧ y ≠ z ∧ u ≤ y ∧ u ≤ z}
  have hS : S.Nonempty := ⟨bot, y, z, hy, hz, ne, hbot y, hbot z⟩
  obtain ⟨u, ⟨y, z, hy, hz, ne, uy, uz⟩, top⟩ := (Set.toFinite S).exists_maximal hS
  have uny : u ≠ y := by rintro rfl; exact ne (hy.eq_of_le uz)
  have unz : u ≠ z := by rintro rfl; exact ne (hz.eq_of_le uy).symm
  obtain ⟨c, uc, cy⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne uy uny)
  obtain ⟨d, ud, dz⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne uz unz)
  obtain ⟨m', cm', dm'⟩ := h u c d uc ud
  obtain ⟨m, mm', hm⟩ := (Set.toFinite (Set.univ : Set A)).exists_le_maximal (Set.mem_univ m')
  have hm : IsMax m := fun x hx => hm.2 (Set.mem_univ x) hx
  by_cases e : m = y
  · have : d ∈ S := ⟨y, z, hy, hz, ne, e ▸ dm'.trans mm', dz⟩
    exact absurd (top this ud.le) ud.lt.not_ge
  · have : c ∈ S := ⟨y, m, hy, hm, Ne.symm e, cy, cm'.trans mm'⟩
    exact absurd (top this uc.le) uc.lt.not_ge

/-- `grp.braids.greatest.proof`: a finite partially ordered set with a least element, in which any two
elements that cover the same element have a common upper bound, has a greatest element. -/
theorem greatest (bot : A) (hbot : ∀ a, bot ≤ a)
    (h : ∀ u c d : A, u ⋖ c → u ⋖ d → ∃ m, c ≤ m ∧ d ≤ m) : ∃ g : A, ∀ a, a ≤ g := by
  have up (a : A) : ∃ m, a ≤ m ∧ IsMax m := by
    obtain ⟨m, am, hm⟩ := (Set.toFinite (Set.univ : Set A)).exists_le_maximal (Set.mem_univ a)
    exact ⟨m, am, fun x hx => hm.2 (Set.mem_univ x) hx⟩
  obtain ⟨g, -, hg⟩ := up bot
  refine ⟨g, fun a => ?_⟩
  obtain ⟨m, am, hm⟩ := up a
  exact am.trans (one_maximal bot hbot h m g hm hg).le
end

/-- The same for a finite subset `A` of a type with a relation `r` that is a partial order. This is the
form in which the later proofs use it. -/
theorem greatestIn {α : Type*} (r : α → α → Prop) (refl : ∀ a, r a a)
    (trans : ∀ a b c, r a b → r b c → r a c) (anti : ∀ a b, r a b → r b a → a = b)
    (A : Set α) (fin : A.Finite) (bot : α) (hb : bot ∈ A) (hbot : ∀ a ∈ A, r bot a)
    (h : ∀ u ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      (r u c ∧ u ≠ c ∧ ∀ x ∈ A, r u x → r x c → x = u ∨ x = c) →
      (r u d ∧ u ≠ d ∧ ∀ x ∈ A, r u x → r x d → x = u ∨ x = d) →
      ∃ m ∈ A, r c m ∧ r d m) : ∃ g ∈ A, ∀ a ∈ A, r a g := by
  let _ : PartialOrder A :=
    { le := fun x y => r x y
      le_refl := fun x => refl x
      le_trans := fun x y z => trans x y z
      le_antisymm := fun x y h k => Subtype.ext (anti _ _ h k) }
  have _ : Finite A := fin
  have cov (u c : A) (hc : u ⋖ c) :
      r u c ∧ (u : α) ≠ c ∧ ∀ x ∈ A, r u x → r x c → x = u ∨ x = c := by
    refine ⟨hc.le, fun e => hc.ne (Subtype.ext e), fun x hx ux xc => ?_⟩
    have := hc.eq_or_eq (c := ⟨x, hx⟩) ux xc
    simpa [Subtype.ext_iff] using this
  obtain ⟨g, hg⟩ := greatest (A := A) ⟨bot, hb⟩ (fun a => hbot a a.2) (fun u c d uc ud => by
    obtain ⟨m, hm, a, b⟩ := h u u.2 c c.2 d d.2 (cov u c uc) (cov u d ud)
    exact ⟨⟨m, hm⟩, a, b⟩)
  exact ⟨g, g.2, fun a ha => hg ⟨a, ha⟩⟩

end Arche.Lessons.Braids.Greatest
