import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim5

/-!
Certificate for the claim `m5` of `dev.set.maps.by-parts.known-in-pieces`: two endless sequences of
zeros and ones, written as one. The set `{0, 1}` is `Fin 2`.
-/

open Function

/-- An endless sequence of zeros and ones. -/
abbrev Sequence : Type := ℕ → Fin 2

/-- The two sequences, written alternately: `u` at the even places, `v` at the odd ones. -/
def weave (p : Sequence × Sequence) : Sequence :=
  fun k => if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)

theorem weave_even (p : Sequence × Sequence) (n : ℕ) : weave p (2 * n) = p.1 n := by
  rw [weave, ite_eq_left (by omega), show 2 * n / 2 = n by omega]

theorem weave_odd (p : Sequence × Sequence) (n : ℕ) : weave p (2 * n + 1) = p.2 n := by
  rw [weave, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

/-- Every place is even or odd, so the conditions determine the sequence. -/
theorem eq_weave {u v w : Sequence} (h0 : ∀ n, w (2 * n) = u n) (h1 : ∀ n, w (2 * n + 1) = v n) :
    w = weave (u, v) := by
  funext k
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [h0, weave_even]
  · rw [h1, weave_odd]

/-- The claim `m5`. -/
theorem certificate :
    -- for each pair `(u, v)` the conditions determine exactly one sequence
    (∀ u v : ℕ → Fin 2, ∃! w : ℕ → Fin 2, ∀ n, w (2 * n) = u n ∧ w (2 * n + 1) = v n) ∧
    -- the map that sends `(u, v)` to this sequence is a bijection
    ∀ W : (ℕ → Fin 2) × (ℕ → Fin 2) → ℕ → Fin 2,
      (∀ u v n, W (u, v) (2 * n) = u n ∧ W (u, v) (2 * n + 1) = v n) → Bijective W := by
  refine ⟨fun u v => ⟨weave (u, v), fun n => ⟨weave_even _ n, weave_odd _ n⟩, fun w h =>
    eq_weave (fun n => (h n).1) fun n => (h n).2⟩, fun W hW => ⟨?_, fun w => ?_⟩⟩
  · -- both sequences can be found again
    rintro ⟨u, v⟩ ⟨u', v'⟩ e
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · exact (hW u v n).1.symm.trans ((congrFun e _).trans (hW u' v' n).1)
    · exact (hW u v n).2.symm.trans ((congrFun e _).trans (hW u' v' n).2)
  · refine ⟨(fun n => w (2 * n), fun n => w (2 * n + 1)), ?_⟩
    exact (eq_weave (fun n => (hW _ _ n).1) fun n => (hW _ _ n).2).trans
      (eq_weave (fun _ => rfl) fun _ => rfl).symm

end Arche.Developments.KnownInPieces.Claim5
