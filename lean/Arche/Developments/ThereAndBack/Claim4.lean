import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.iso.concrete.there-and-back`, the answer to "A finite order
cannot surprise us".
-/

/-- The argument of the answer. The map `(a, b) ↦ (f(a), f(b))` sends the set `R` of the pairs with
`a ≤ b` to itself, and it is one-to-one. Since `R` is finite, it reaches every element of `R`. -/
theorem reflects {P : Type*} [PartialOrder P] [Finite P] {f : P → P} (hf : Function.Injective f)
    (mono : ∀ a b, a ≤ b → f a ≤ f b) {a b : P} (h : f a ≤ f b) : a ≤ b := by
  let F : {p : P × P // p.1 ≤ p.2} → {p : P × P // p.1 ≤ p.2} :=
    fun p => ⟨(f p.1.1, f p.1.2), mono _ _ p.2⟩
  have hF : Function.Injective F := fun p q e => by
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (hf (congrArg Prod.fst e')) (hf (congrArg Prod.snd e')))
  obtain ⟨⟨⟨a', b'⟩, h'⟩, e⟩ := Finite.surjective_of_injective hF ⟨(f a, f b), h⟩
  have e' := congrArg Subtype.val e
  have ha : a' = a := hf (congrArg Prod.fst e')
  have hb : b' = b := hf (congrArg Prod.snd e')
  exact ha ▸ hb ▸ h'

/-- The pairs `(n, i)` with an integer `n` and `i` in `{0, 1}`: `uₙ` is `(n, 0)` and `vₙ` is `(n, 1)`. -/
@[ext] structure Pieces where
  n : ℤ
  i : Fin 2

/-- `(n, i) ≤ (m, j)` if they are equal, or if `n = m ≥ 0`, `i = 0` and `j = 1`. This is a partial
order. -/
instance : PartialOrder Pieces where
  le p q := p = q ∨ (p.n = q.n ∧ 0 ≤ q.n ∧ p.i = 0 ∧ q.i = 1)
  le_refl p := Or.inl rfl
  le_trans p q r h k := by
    rcases h with rfl | h
    · exact k
    · rcases k with rfl | k
      · exact Or.inr h
      · exact absurd (h.2.2.2.symm.trans k.2.2.1) (by decide)
  le_antisymm p q h k := by
    rcases h with h | h
    · exact h
    · rcases k with k | k
      · exact k.symm
      · exact absurd (h.2.2.2.symm.trans k.2.2.1) (by decide)

/-- The order, spelled out. -/
theorem pieces_le (p q : Pieces) :
    p ≤ q ↔ p = q ∨ (p.n = q.n ∧ 0 ≤ q.n ∧ p.i = 0 ∧ q.i = 1) := Iff.rfl

/-- Each piece goes to the next. -/
def shift (p : Pieces) : Pieces := ⟨p.n + 1, p.i⟩

/-- The way back. -/
def unshift (p : Pieces) : Pieces := ⟨p.n - 1, p.i⟩

/-- The claim `m4`. -/
theorem certificate :
    -- a finite order
    (∀ (P : Type*) [PartialOrder P] [Finite P] (f : P → P), Function.Bijective f →
      (∀ a b, a ≤ b → f a ≤ f b) →
      (∀ a b, a ≤ b ↔ f a ≤ f b) ∧
      ∃ g : P → P, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        ∀ a b, a ≤ b → g a ≤ g b) ∧
    -- an infinite one
    (Infinite Pieces ∧
      (∀ p q : Pieces, p ≤ q ↔ p = q ∨ (p.n = q.n ∧ 0 ≤ q.n ∧ p.i = 0 ∧ q.i = 1)) ∧
      Function.LeftInverse unshift shift ∧ Function.RightInverse unshift shift ∧
      (∀ p q, p ≤ q → shift p ≤ shift q) ∧
      ((⟨0, 0⟩ : Pieces) ≤ ⟨0, 1⟩ ∧ ¬ unshift ⟨0, 0⟩ ≤ unshift ⟨0, 1⟩) ∧
      ¬ ∀ p q, p ≤ q → unshift p ≤ unshift q) := by
  have bad : (⟨0, 0⟩ : Pieces) ≤ ⟨0, 1⟩ ∧ ¬ unshift ⟨0, 0⟩ ≤ unshift ⟨0, 1⟩ := by
    constructor
    · exact Or.inr ⟨rfl, le_rfl, rfl, rfl⟩
    · rintro (h | h)
      · exact absurd (congrArg Pieces.i h) (by decide)
      · exact absurd h.2.1 (by decide)
  refine ⟨fun P _ _ f hf mono => ?_, ?_, pieces_le, ?_, ?_, ?_, bad, fun h => bad.2 (h _ _ bad.1)⟩
  · have iff : ∀ a b, a ≤ b ↔ f a ≤ f b := fun a b => ⟨mono a b, reflects hf.1 mono⟩
    obtain ⟨g, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hf
    exact ⟨iff, g, h1, h2, fun a b h => (iff _ _).2 (by rwa [h2, h2])⟩
  · exact Infinite.of_injective (fun n : ℤ => (⟨n, 0⟩ : Pieces)) fun _ _ h => congrArg Pieces.n h
  · intro p; ext <;> simp [shift, unshift]
  · intro p; ext <;> simp [shift, unshift]
  · rintro p q (rfl | ⟨h1, h2, h3, h4⟩)
    · exact le_refl _
    · refine Or.inr ⟨congrArg (· + 1) h1, ?_, h3, h4⟩
      change 0 ≤ q.n + 1
      linarith

end Arche.Developments.ThereAndBack.Claim4
