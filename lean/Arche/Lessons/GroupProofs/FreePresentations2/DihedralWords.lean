import Arche.Lessons.GroupProofs.FreePresentations2.Shared
import Mathlib.Data.Fin.VecNotation

/-!
# The relators of the two dihedral presentations
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.DihedralWords

open Shared

variable {G : Type*} [Group G]

/-- The relators `rⁿ`, `s²`, `srsr`, where `r` is the symbol `0` and `s` the symbol `1`. -/
def turnMirror (n : ℕ) : Set (Word (Fin 2)) :=
  {List.replicate n (0, true), [(1, true), (1, true)],
    [(1, true), (0, true), (1, true), (0, true)]}

/-- The relators `u²`, `v²`, `(uv)ⁿ`, where `u` is the symbol `0` and `v` the symbol `1`. -/
def mirrors (n : ℕ) : Set (Word (Fin 2)) :=
  {[(0, true), (0, true)], [(1, true), (1, true)],
    (List.replicate n [(0, true), (1, true)]).flatten}

/-- What the relators `rⁿ`, `s²`, `srsr` say. -/
lemma relators_turnMirror {n : ℕ} (φ : Fin 2 → G) :
    (∀ w ∈ turnMirror n, val φ w = 1) ↔
      φ 0 ^ n = 1 ∧ φ 1 * φ 1 = 1 ∧ φ 1 * φ 0 * φ 1 * φ 0 = 1 := by
  simp [turnMirror, val, mul_assoc]

/-- What the relators `u²`, `v²`, `(uv)ⁿ` say. -/
lemma relators_mirrors {n : ℕ} (φ : Fin 2 → G) :
    (∀ w ∈ mirrors n, val φ w = 1) ↔
      φ 0 * φ 0 = 1 ∧ φ 1 * φ 1 = 1 ∧ (φ 0 * φ 1) ^ n = 1 := by
  have h : val φ (List.replicate n [((0 : Fin 2), true), (1, true)]).flatten = (φ 0 * φ 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, val_append, ih, pow_succ']
      simp [val]
  simp only [mirrors, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, h]
  simp [val]

end Arche.Lessons.GroupProofs.FreePresentations2.DihedralWords
