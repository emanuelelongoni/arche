import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim3

/-!
Certificate for the claim `m3` of `dev.set.maps.choice.hats-in-a-line`: every set `{0, ..., n}` is
finite, and `ℕ` is not. The set `{0, ..., n}` is `{m | m ≤ n}`.
-/

/-- One more number: `{0, ..., n + 1}` is `{0, ..., n}` with `n + 1` added. -/
theorem add_next (n : ℕ) : {m : ℕ | m ≤ n + 1} = insert (n + 1) {m | m ≤ n} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  omega

/-- The induction of the page. -/
theorem all_finite (n : ℕ) : {m : ℕ | m ≤ n}.Finite := by
  induction n with
  | zero => exact (Set.finite_singleton 0).subset fun m hm => Nat.le_zero.1 hm
  | succ n ih => exact add_next n ▸ ih.insert (n + 1)

/-- The claim `m3`. -/
theorem certificate :
    -- the first set is `{0}`, and it is finite
    ({m : ℕ | m ≤ 0} = {0} ∧ ({0} : Set ℕ).Finite) ∧
    -- a finite set of numbers stays finite if one adds one more number
    (∀ (S : Set ℕ) (a : ℕ), S.Finite → (insert a S).Finite) ∧
    -- in particular `{0, ..., n}`, which is not empty, if one adds `n + 1`
    (∀ n : ℕ, {m : ℕ | m ≤ n}.Nonempty ∧ {m : ℕ | m ≤ n + 1} = insert (n + 1) {m | m ≤ n} ∧
      ({m : ℕ | m ≤ n}.Finite → {m : ℕ | m ≤ n + 1}.Finite)) ∧
    -- so `{0, ..., n}` is finite for every `n`
    (∀ n : ℕ, {m : ℕ | m ≤ n}.Finite) ∧
    -- and the set of all natural numbers is not finite
    ¬ (Set.univ : Set ℕ).Finite :=
  ⟨⟨Set.ext fun _ => Nat.le_zero, Set.finite_singleton 0⟩, fun _ a h => h.insert a,
    fun n => ⟨⟨0, Nat.zero_le n⟩, add_next n, fun h => add_next n ▸ h.insert (n + 1)⟩,
    all_finite, Set.infinite_univ⟩

end Arche.Developments.HatsInALine.Claim3
