import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim2

open Pointwise

/-!
Certificate for the claim `m2` of `dev.grp.cosets.lagrange.equal-cosets`, stated in the opening and in
the note on right cosets.

`S₃` is `Equiv.Perm (Fin 3)`, with the letters 1, 2, 3 written `0, 1, 2` and products taken from
right to left. So `(1 2)`, `(1 3)`, `(2 3)` are `swap 0 1`, `swap 0 2`, `swap 1 2`, the cycle
`(1 2 3)` is `finRotate 3` and `(1 3 2)` is its inverse. The left coset `gH` is `g • H`, and the right
coset `Hg` is the image of `H` under `h ↦ hg`. The right coset `H(1 3) = {(1 3), (1 3 2)}` is not a
left coset.
-/

/-- The symmetric group on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The set `H = {e, (1 2)}`. -/
abbrev H : Set S3 := {1, Equiv.swap 0 1}

/-- `H` is a subgroup. -/
theorem isSubgroup : ∃ L : Subgroup S3, (L : Set S3) = H :=
  ⟨{ carrier := H
     one_mem' := Or.inl rfl
     mul_mem' := by
       rintro x y (rfl | rfl) (rfl | rfl)
       exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (by decide)]
     inv_mem' := by
       rintro x (rfl | rfl)
       exacts [Or.inl rfl, Or.inr rfl] }, rfl⟩

/-- `gH` has the two elements `g` and `g(1 2)`. -/
theorem left (g : S3) : g • H = {g, g * Equiv.swap 0 1} := by
  show (fun h => g * h) '' H = _
  rw [Set.image_pair, mul_one]

/-- `Hg` has the two elements `g` and `(1 2)g`. -/
theorem right (g : S3) : (fun h => h * g) '' H = {g, Equiv.swap 0 1 * g} := by
  rw [Set.image_pair, one_mul]

/-- The claim `m2`. -/
theorem certificate :
    -- `finRotate 3` is the cycle `(1 2 3)`, and it is `(1 3)(1 2)`
    (finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 ∧
      Equiv.swap 0 2 * Equiv.swap 0 1 = finRotate 3) ∧
    (∃ L : Subgroup S3, (L : Set S3) = {1, Equiv.swap 0 1}) ∧
    -- the left cosets of `H = {e, (1 2)}`
    ((1 : S3) • H = {1, Equiv.swap 0 1} ∧ (Equiv.swap 0 1 : S3) • H = {1, Equiv.swap 0 1}) ∧
    ((Equiv.swap 0 2 : S3) • H = {Equiv.swap 0 2, finRotate 3} ∧
      finRotate 3 • H = {Equiv.swap 0 2, finRotate 3}) ∧
    ((Equiv.swap 1 2 : S3) • H = {Equiv.swap 1 2, (finRotate 3)⁻¹} ∧
      (finRotate 3)⁻¹ • H = {Equiv.swap 1 2, (finRotate 3)⁻¹}) ∧
    -- the set of the right cosets `Hg` is not the set of the left cosets `gH`
    Set.range (fun g : S3 => (fun h => h * g) '' H) ≠ Set.range (fun g : S3 => g • H) := by
  have pair {g a b : S3} (h : g = a ∧ g * Equiv.swap 0 1 = b) : g • H = {a, b} := by
    rw [left, h.1, ← h.2, h.1]
  have pair' {g a b : S3} (h : g = b ∧ g * Equiv.swap 0 1 = a) : g • H = {a, b} := by
    rw [Set.pair_comm]
    exact pair h
  refine ⟨by decide, isSubgroup, ⟨pair (by decide), pair' (by decide)⟩,
    ⟨pair (by decide), pair' (by decide)⟩, ⟨pair (by decide), pair' (by decide)⟩, fun e => ?_⟩
  -- a left coset that contains `(1 3)` does not contain `(1 2)(1 3) = (1 3 2)`
  have mem : (fun h => h * Equiv.swap 0 2) '' H ∈ Set.range (fun g : S3 => (fun h => h * g) '' H) :=
    ⟨Equiv.swap 0 2, rfl⟩
  rw [e] at mem
  obtain ⟨g, hg⟩ := mem
  have hg : ({g, g * Equiv.swap 0 1} : Set S3) =
      {Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2} := by
    rw [← left, ← right]
    exact hg
  have first : (Equiv.swap 0 2 : S3) ∈ ({g, g * Equiv.swap 0 1} : Set S3) := hg ▸ Or.inl rfl
  have second : (Equiv.swap 0 1 * Equiv.swap 0 2 : S3) ∈ ({g, g * Equiv.swap 0 1} : Set S3) :=
    hg ▸ Or.inr rfl
  have never : ∀ g : S3, ¬ ((Equiv.swap 0 2 = g ∨ Equiv.swap 0 2 = g * Equiv.swap 0 1) ∧
      (Equiv.swap 0 1 * Equiv.swap 0 2 = g ∨
        Equiv.swap 0 1 * Equiv.swap 0 2 = g * Equiv.swap 0 1)) := by decide
  exact never g ⟨first, second⟩

end Arche.Developments.LagrangeEqualCosets.Claim2
