import Arche.Lessons.Counting.Stirling

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim5

open Finset Function Arche.Lessons.Counting

/-!
Certificate for the claim `m5` of `dev.comb.tally.exactly.what-overlaps`, stated in the solution of the
problem "Zero without calculation". A word with `n` letters over the alphabet `L` is a map from the `n`
places to `L`, and every letter occurs in it exactly if the map is surjective.
-/

/-- The claim `m5`. -/
theorem certificate {L : Type*} [Fintype L] (k n : ℕ) (hL : Fintype.card L = k)
    (_hk : 1 ≤ k) (_hn : 1 ≤ n) :
    (Nat.card {w : Fin n → L // ∀ l, ∃ i, w i = l} : ℤ) =
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * k.choose i * ((k : ℤ) - i) ^ n ∧
    (n < k → Nat.card {w : Fin n → L // ∀ l, ∃ i, w i = l} = 0) ∧
    (n = k → Nat.card {w : Fin n → L // ∀ l, ∃ i, w i = l} = k.factorial) := by
  classical
  have e : L ≃ Fin k := Fintype.equivFinOfCardEq hL
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have move : Nat.card {w : Fin n → L // ∀ l, ∃ i, w i = l} =
        Nat.card (Stirling.Onto n (Fin k)) :=
      Nat.card_congr ((Equiv.arrowCongr (Equiv.refl _) e).subtypeEquiv fun w =>
        (e.comp_surjective w).symm)
    obtain ⟨a, b⟩ := Stirling.surjections n k
    rw [move, a, Nat.cast_mul, b]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_pow, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.1 hi))]
  · have : IsEmpty {w : Fin n → L // ∀ l, ∃ i, w i = l} := ⟨fun w => by
      have := Fintype.card_le_of_surjective w.1 w.2
      rw [Fintype.card_fin, hL] at this
      omega⟩
    exact Nat.card_of_isEmpty
  · subst h
    have same : {w : Fin n → L // ∀ l, ∃ i, w i = l} ≃ (Fin n ≃ L) :=
      (Equiv.subtypeEquivRight fun w => (Fintype.bijective_iff_surjective_and_card w).trans
        (and_iff_left (by rw [Fintype.card_fin, hL])) |>.symm).trans
        (Equiv.ofBijective (fun w : {w : Fin n → L // Bijective w} => Equiv.ofBijective w.1 w.2)
          ⟨fun a b h => Subtype.ext (congrArg (fun f : Fin n ≃ L => (f : Fin n → L)) h),
            fun f => ⟨⟨f, f.bijective⟩, by ext; rfl⟩⟩)
    rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_equiv e.symm, Fintype.card_fin]

end Arche.Developments.WhatOverlaps.Claim5
