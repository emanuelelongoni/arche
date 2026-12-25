import Arche.Lessons.First.W1Sentences.Symmetry

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim4

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m4` of `dev.logic.sentences.symmetry.which-hand`, stated in the section
"Is it always a symmetry?".
-/

/-- The formulas whose only free variable is `x` (or that have none) can be written in a list. -/
theorem exists_list (x : ℕ) : ∃ φ : ℕ → Formula Ord,
    (∀ n, (φ n).free ⊆ {x}) ∧ ∀ ψ : Formula Ord, ψ.free ⊆ {x} → ∃ k, φ k = ψ := by
  have := formulas_countable
  have : Nonempty {ψ : Formula Ord // ψ.free ⊆ {x}} := ⟨⟨.bot, Set.empty_subset _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {ψ : Formula Ord // ψ.free ⊆ {x}}
  refine ⟨fun n => f n, fun n => (f n).2, fun ψ hψ => ?_⟩
  obtain ⟨k, hk⟩ := hf ⟨ψ, hψ⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- The diagonal argument: no formula with the free variable `x` defines `D = {n : φ_n is false for n}`,
if every such formula stands somewhere in the list `φ`. -/
theorem diagonal (x : ℕ) (φ : ℕ → Formula Ord)
    (hφ : ∀ ψ : Formula Ord, ψ.free ⊆ {x} → ∃ k, φ k = ψ) :
    ¬ ∃ ψ : Formula Ord, ψ.free ⊆ {x} ∧ ∀ a : ℕ → ℕ,
      a x ∈ {n | ¬ (φ n).Holds (ordStr ℕ) fun _ => n} ↔ ψ.Holds (ordStr ℕ) a := by
  rintro ⟨ψ, h, H⟩
  obtain ⟨k, rfl⟩ := hφ ψ h
  exact iff_not_self (H fun _ => k).symm

/-- The claim `m4`. A formula with no other free variable than `x` is true for `n` exactly if it is true
for the assignment that gives every variable the number `n`. -/
theorem certificate :
    -- the only automorphism of `(ℕ, <)` is the identity, and so no set of numbers is moved
    (∀ h : ℕ → ℕ, IsIso (ordStr ℕ) (ordStr ℕ) h ↔ h = id) ∧
    (∀ (D : Set ℕ) (h : ℕ → ℕ), IsIso (ordStr ℕ) (ordStr ℕ) h → h '' D = D) ∧
    -- the formulas with the free variable `x` can be written in a list, and for every such list the set
    -- `D = {n : φ_n is false for n}` is defined by none of them
    (∀ x : ℕ, (∃ φ : ℕ → Formula Ord,
        (∀ n, (φ n).free ⊆ {x}) ∧ ∀ ψ : Formula Ord, ψ.free ⊆ {x} → ∃ k, φ k = ψ) ∧
      ∀ φ : ℕ → Formula Ord, (∀ ψ : Formula Ord, ψ.free ⊆ {x} → ∃ k, φ k = ψ) →
        ¬ ∃ ψ : Formula Ord, ψ.free ⊆ {x} ∧ ∀ a : ℕ → ℕ,
          a x ∈ {n | ¬ (φ n).Holds (ordStr ℕ) fun _ => n} ↔ ψ.Holds (ordStr ℕ) a) ∧
    -- so there is a set of natural numbers that is not definable in `(ℕ, <)`, whatever the variable is
    ∃ D : Set ℕ, ¬ DefinableSet (ordStr ℕ) D := by
  obtain ⟨h1, ⟨φ, -, h2⟩, -⟩ := false_invariant
  refine ⟨h1, fun D h hh => ?_, fun x => ⟨exists_list x, diagonal x⟩, _, h2⟩
  rw [(h1 h).1 hh, Set.image_id]

end Arche.Developments.WhichHand.Claim4
