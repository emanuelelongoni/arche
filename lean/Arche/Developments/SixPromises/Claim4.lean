import Arche.Developments.SixPromises.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Once round": from Select to Settle with the companion.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Suppose that *Select* holds. If `1, 2, 3, …` had an upper bound, one could select a convergent
sequence from it. But any two different ones of these numbers are at least 1 apart. -/
theorem companion (h : Select K) : Companion K := by
  intro y
  by_contra! bd
  obtain ⟨i, hi, s, hs⟩ := h 0 y (fun n => ((n + 1 : ℕ) : K)) fun n => ⟨Nat.cast_nonneg _, bd _⟩
  obtain ⟨N, hN⟩ := hs (1 / 2) (by norm_num)
  have p := abs_lt.1 (hN N le_rfl)
  have q := abs_lt.1 (hN (N + 1) N.le_succ)
  have apart : ((i N + 1 : ℕ) : K) + 1 ≤ ((i (N + 1) + 1 : ℕ) : K) := by
    exact_mod_cast Nat.succ_le_succ (hi N.lt_succ_self)
  linarith

/-- A sequence that settles stays between two bounds: all but finitely many terms are closer than 1
to one of them. -/
theorem bounded {x : ℕ → K} (hx : Settles x) : ∃ B, ∀ n, x n ∈ Set.Icc (-B) B := by
  obtain ⟨N, hN⟩ := hx 1 one_pos
  obtain ⟨M, hM⟩ := ((Finset.range (N + 1)).image fun n => |x n|).exists_le
  have first (n) (hn : n ≤ N) : |x n| ≤ M :=
    hM _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  refine ⟨M + 1, fun n => abs_le.1 ?_⟩
  rcases le_total n N with l | l
  · linarith [first n l]
  · linarith [abs_sub_abs_le_abs_sub (x n) (x N), hN n l N le_rfl, first N le_rfl]

/-- If a subsequence of a sequence that settles converges to `s`, the whole sequence does. -/
theorem drawn_along {x : ℕ → K} (hx : Settles x) {i : ℕ → ℕ} (hi : StrictMono i) {s : K}
    (hs : Lim (fun k => x (i k)) s) : Lim x s := by
  intro e he
  obtain ⟨N, hN⟩ := hx _ (half_pos he)
  obtain ⟨k, hk⟩ := hs _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn (i (max k N)) ((le_max_right k N).trans hi.le_apply)
  have b := hk _ (le_max_left k N)
  linarith [abs_sub_le (x n) (x (i (max k N))) s]

/-- The claim `m4`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- from Select to Settle, and nobody is infinitely large
    (Select K → Companion K ∧ Settle K) ∧
    -- on the way, in every ordered field: a sequence that settles stays between two bounds, and if a
    -- subsequence converges, the whole sequence converges to the same limit
    (∀ x : ℕ → K, Settles x → ∃ a b, ∀ n, x n ∈ Set.Icc a b) ∧
    (∀ x : ℕ → K, Settles x → ∀ i : ℕ → ℕ, StrictMono i → ∀ s,
      Lim (fun k => x (i k)) s → Lim x s) := by
  refine ⟨fun h => ⟨companion h, fun x hx => ?_⟩, fun x hx => ?_, fun x hx i hi s =>
    drawn_along hx hi⟩
  · obtain ⟨B, hB⟩ := bounded hx
    obtain ⟨i, hi, s, hs⟩ := h _ _ x hB
    exact ⟨s, drawn_along hx hi hs⟩
  · obtain ⟨B, hB⟩ := bounded hx
    exact ⟨_, _, hB⟩

end Arche.Developments.SixPromises.Claim4
