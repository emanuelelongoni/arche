import Arche.Lessons.First.W2Sequences.Sections

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.sequences.sections.two-small-clocks`, stated in the section
"Clocks in general". The proof is the one of the atom `mod.sequences.coprime`: a section exists
exactly if some `b` over `1` is a multiple of `m`, and this is a question of Euclid's algorithm.
-/

open Arche.Lessons.First.W2Sequences.Coprime (coprime)
open Arche.Lessons.First.W2Sequences.Sections (ShortExact)

/-- The claim `m3`. The maps are the only ones with the two rules, since each class is the class of an
integer. -/
theorem certificate (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ (f : ZMod m →ₗ[ℤ] ZMod (m * n)) (g : ZMod (m * n) →ₗ[ℤ] ZMod n),
      -- `f` is `a ↦ na`, and `g` is the remainder modulo `n`
      (∀ a : ℤ, f (a : ZMod m) = ((n * a : ℤ) : ZMod (m * n))) ∧
      (∀ b : ℤ, g (b : ZMod (m * n)) = (b : ZMod n)) ∧
      -- the sequence is exact, and it splits if and only if `gcd(m, n) = 1`
      ShortExact f g ∧
      ((∃ s : ZMod n →ₗ[ℤ] ZMod (m * n), ∀ c, g (s c) = c) ↔ Nat.gcd m n = 1) := by
  obtain ⟨⟨hf, hg⟩, e, h⟩ := coprime m n hm hn
  exact ⟨_, _, hf, hg, e, Iff.trans
    ⟨fun ⟨s, hs⟩ => ⟨s, LinearMap.ext hs⟩, fun ⟨s, hs⟩ => ⟨s, LinearMap.congr_fun hs⟩⟩ h⟩

end Arche.Developments.TwoSmallClocks.Claim3
