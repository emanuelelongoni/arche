import Arche.Developments.HatsInALine.Claim1
import Arche.Developments.HatsInALine.Claim5

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim6

/-!
Certificate for the claim `m6` of `dev.set.maps.choice.hats-in-a-line`, the second part of the
problem "If one may listen". The plan is that of claim 5, for the line `ℕ`: instead of the black
hats one counts the places at which the hats differ from the sequence of the transversal.
-/

open Claim1 Claim5

/-- The claim `m6`. -/
theorem certificate :
    -- a set `T` with exactly one sequence of each class of "different at only finitely many places"
    (∀ T : Set (ℕ → Fin 2), (∀ u : ℕ → Fin 2, ∃! t, t ∈ T ∧ {n | u n ≠ t n}.Finite) →
      -- `a u` is the announcement of person `0`; `f n c s u` is what person `n` says after the
      -- announcement `c`, if `s` are the values said and `u` are the hats
      ∃ (a : (ℕ → Fin 2) → Fin 2) (f : ℕ → Fin 2 → (ℕ → Fin 2) → (ℕ → Fin 2) → Fin 2),
        -- person `0` says whether `u` and `t` differ at an odd number of places `m ≥ 1`, for the
        -- sequence `t` of `T` in the class of `u`
        (∀ u, ∀ t ∈ T, {n | u n ≠ t n}.Finite →
          (a u = 1 ↔ Odd {m | 0 < m ∧ u m ≠ t m}.ncard)) ∧
        -- the announcement depends only on the hats `m ≥ 1`
        (∀ u v, (∀ m, 0 < m → u m = v m) → a u = a v) ∧
        -- what person `n` says depends only on the announcement, the values said by the persons `1`
        -- to `n - 1`, and the hats `m > n`
        (∀ n, 0 < n → ∀ c s s' u u', (∀ m, 0 < m → m < n → s m = s' m) →
          (∀ m, n < m → u m = u' m) → f n c s u = f n c s' u') ∧
        -- for all hats `u` the plan determines what is said
        ∀ u, (∃! s : ℕ → Fin 2, s 0 = a u ∧ ∀ n, 0 < n → s n = f n (s 0) s u) ∧
          -- all persons `n ≥ 1` are right, and so at most one person is wrong
          ∀ s : ℕ → Fin 2, (s 0 = a u ∧ ∀ n, 0 < n → s n = f n (s 0) s u) →
            (∀ n, 0 < n → s n = u n) ∧ {n | s n ≠ u n}.encard ≤ 1) ∧
    -- with the axiom of choice there is such a set `T`
    ∃ T : Set (ℕ → Fin 2), ∀ u : ℕ → Fin 2, ∃! t, t ∈ T ∧ {n | u n ≠ t n}.Finite := by
  refine ⟨fun T (hT : IsTransversal T) => ⟨announce 0 (rep hT), answer 0 (rep hT),
    fun u t ht h => ?_, plan Nat.zero_le (near_rep hT) fun _ _ => rep_eq hT⟩, exists_transversal⟩
  rw [eq_rep hT ht h, announce, parity_eq_one, places]

end Arche.Developments.HatsInALine.Claim6
