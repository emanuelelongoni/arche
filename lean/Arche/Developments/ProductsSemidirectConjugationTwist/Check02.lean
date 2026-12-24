import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Fintype.Fin

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check02

open SemidirectProduct

def twist (h : Fin 2) (x : Fin 3) : Fin 3 := if h = 0 then x else -x

-- A bijective assignment of the two automorphisms in the wrong order.
def bad (h : Fin 2) (x : Fin 3) := twist (h+1) x

-- An action by permutations which need not preserve zero.
def flip (h : Fin 2) (x : Fin 3) : Fin 3 :=
  if h = 0 then x else 1 - x

def trivialTwist (_ : Fin 2) (x : Fin 3) := x

-- A zero-fixing injection of three residues is determined by its value at one.
private theorem exhaust (f : Fin 3 → Fin 3) (hz : f 0 = 0) (hi : Function.Injective f) :
    ∃ h, ∀ x, bad h x = f x := by
  have classify : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b →
      ∃ h, bad h 0 = 0 ∧ bad h 1 = a ∧ bad h 2 = b := by decide
  obtain ⟨h,h0,h1,h2⟩ := classify (f 1) (f 2)
    (fun e => (by decide : (1 : Fin 3) ≠ 0) (hi (e.trans hz.symm)))
    (fun e => (by decide : (2 : Fin 3) ≠ 0) (hi (e.trans hz.symm)))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hi e))
  refine ⟨h, fun x => ?_⟩
  rcases (by decide : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2) x with rfl | rfl | rfl
  · exact h0.trans hz.symm
  · exact h1
  · exact h2

theorem certificate {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
    (n m : N) (h k : H) :
    (⟨n,h⟩ : N ⋊[φ] H) * ⟨m,k⟩ = ⟨n * φ h m,h*k⟩ ∧
    (φ = 1 ↔ ∀ g x, φ g x = x) ∧
    (∀ g l x, twist (g+l) x = twist g (twist l x)) ∧
    (∀ g x y, twist g (x+y) = twist g x + twist g y) ∧
    (∀ g l, twist g 1 = twist l 1 → g = l) ∧ twist 1 1 ≠ 1 ∧
    0 + twist 1 1 = 2 ∧ (0+1 : Fin 3) ≠ 2 ∧
    0 + twist 0 1 ≠ 2 ∧ twist 1 0 + 1 ≠ 2 ∧
    (∀ g l, bad g 1 = bad l 1 → g = l) ∧ bad 0 1 ≠ bad 0 (bad 0 1) ∧
    (∀ g x y, bad g (x+y) = bad g x + bad g y) ∧ (∀ g x, bad g (bad g x) = x) ∧
    (∀ f : Fin 3 → Fin 3, f 0 = 0 → Function.Injective f → ∃ g, ∀ x, bad g x = f x) ∧
    (∀ g l x, flip (g+l) x = flip g (flip l x)) ∧ flip 0 1 = 1 ∧ flip 1 0 ≠ 0 ∧
    (∀ x y : Fin 3, x+y = y+x) ∧ (0 : Fin 3) ≠ 1 ∧
    (∀ g l x, trivialTwist (g+l) x = trivialTwist g (trivialTwist l x)) ∧
    (∀ x, trivialTwist 0 x = trivialTwist 1 x) ∧ (0 : Fin 2) ≠ 1 ∧
    (∀ x, flip 0 x = x) ∧
    (∀ f : Fin 2 → Fin 2, f 0 = 0 → Function.Injective f → ∀ x, f x = x) := by
  have aut : ∀ f : Fin 2 → Fin 2, f 0 = 0 → Function.Injective f → ∀ x, f x = x := by
    intro f hz hinj x
    have h1 : f 1 ≠ 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (hinj (he.trans hz.symm))
    have aux : ∀ y : Fin 2, y ≠ 0 → y = 1 := by decide
    rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) x with rfl | rfl
    · exact hz
    · exact aux _ h1
  refine ⟨rfl, ?_, ?_⟩
  constructor
  · rintro rfl g x
    rfl
  · intro ht
    ext g x
    exact ht g x
  · repeat' first | exact aut | exact exhaust | constructor | decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check02
