import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim1

/-!
Certificate for the claim `m1` of `dev.set.numbers.unique.three-books`, stated in the section "Three
books" with its margin notes. The real numbers of the second book are the sets `Cut`, compared by
inclusion. The value of an endless row of decimal digits is Mathlib's `Real.ofDigits`, the sum of
`d i / 10 ^ (i + 1)`; the first place after the point has the index `0`.
-/

/-- A set of fractions as in the second book: not empty, not everything, with each member all smaller
fractions, and without a largest member. -/
structure IsCut (S : Set ℚ) : Prop where
  nonempty : S.Nonempty
  ne_univ : S ≠ Set.univ
  down : ∀ r ∈ S, ∀ s < r, s ∈ S
  no_largest : ∀ r ∈ S, ∃ s ∈ S, r < s

/-- The real numbers of the second book. As for all sets, `L ≤ M` means `L ⊆ M`. -/
abbrev Cut := {S : Set ℚ // IsCut S}

/-- The union of a nonempty family with an upper bound is again such a set. -/
theorem union_isCut (F : Set Cut) (hF : F.Nonempty) (hb : BddAbove F) :
    IsCut (⋃ L ∈ F, (L : Set ℚ)) := by
  obtain ⟨L, hL⟩ := hF
  obtain ⟨B, hB⟩ := hb
  have sub : (⋃ L ∈ F, (L : Set ℚ)) ⊆ B := Set.iUnion₂_subset fun M hM => hB hM
  refine ⟨?_, fun h => B.2.ne_univ (Set.univ_subset_iff.1 (h ▸ sub)), ?_, ?_⟩
  · obtain ⟨r, hr⟩ := L.2.nonempty
    exact ⟨r, Set.mem_biUnion hL hr⟩
  · intro r hr s hs
    obtain ⟨M, hM, hrM⟩ := Set.mem_iUnion₂.1 hr
    exact Set.mem_biUnion hM (M.2.down r hrM s hs)
  · intro r hr
    obtain ⟨M, hM, hrM⟩ := Set.mem_iUnion₂.1 hr
    obtain ⟨s, hs, hrs⟩ := M.2.no_largest r hrM
    exact ⟨s, Set.mem_biUnion hM hs, hrs⟩

/-- The fractions below a real number form such a set. -/
theorem below_isCut (x : ℝ) : IsCut {r : ℚ | (r : ℝ) < x} where
  nonempty := exists_rat_lt x
  ne_univ h := by
    obtain ⟨r, hr⟩ := exists_rat_gt x
    exact lt_asymm hr ((Set.ext_iff.1 h r).2 trivial)
  down r hr s hs := (Rat.cast_lt.2 hs).trans (show (r : ℝ) < x from hr)
  no_largest r hr := by
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show (r : ℝ) < x from hr)
    exact ⟨s, h2, Rat.cast_lt.1 h1⟩

theorem below_sqrt_two : {r : ℚ | r < 0 ∨ r ^ 2 < 2} = {r : ℚ | (r : ℝ) < √2} := by
  ext r
  have e : r ^ 2 < 2 ↔ (r : ℝ) ^ 2 < 2 := by exact_mod_cast Iff.rfl
  have e0 : r < 0 ↔ (r : ℝ) < 0 := by exact_mod_cast Iff.rfl
  simp only [Set.mem_ofPred_eq, e, e0]
  constructor
  · rintro (h | h)
    · exact h.trans (Real.sqrt_pos.2 two_pos)
    · exact Real.lt_sqrt_of_sq_lt h
  · intro h
    rcases lt_or_ge (r : ℝ) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ((Real.lt_sqrt h0).1 h)

open Real

/-- `0.ccc...` is `c / 9`. -/
theorem constant (c : Fin 10) : ofDigits (fun _ => c) = (c : ℕ) / 9 := by
  have h := ofDigits_eq_sum_add_ofDigits (fun _ : ℕ => c) 1
  simp only [Finset.sum_range_one, ofDigitsTerm] at h
  norm_num at h
  linarith

/-- The row that has the digit `3` in the first `n` places, then the digit `c`, and then zeros. -/
def row (n : ℕ) (c : Fin 10) : ℕ → Fin 10 := fun i => if i < n then 3 else if i = n then c else 0

theorem row_value (n : ℕ) (c : Fin 10) :
    ofDigits (row n c) = 1 / 3 + (10 ^ n)⁻¹ * ((c : ℕ) / 10 - 1 / 3) := by
  have h := ofDigits_eq_sum_add_ofDigits (row n c) n
  have h3 := ofDigits_eq_sum_add_ofDigits (fun _ : ℕ => (3 : Fin 10)) n
  have same : ∑ i ∈ Finset.range n, ofDigitsTerm (row n c) i
      = ∑ i ∈ Finset.range n, ofDigitsTerm (fun _ : ℕ => (3 : Fin 10)) i :=
    Finset.sum_congr rfl fun i hi => by simp [ofDigitsTerm, row, Finset.mem_range.1 hi]
  have tail : ofDigits (fun i => row n c (i + n)) = (c : ℕ) / 10 := by
    have t := ofDigits_eq_sum_add_ofDigits (fun i => row n c (i + n)) 1
    have z : (fun i => row n c (i + 1 + n)) = fun _ => (0 : Fin 10) := by
      funext i
      simp [row, show ¬ i + 1 + n < n by omega]
    rw [z, constant] at t
    simpa [ofDigitsTerm, row, div_eq_mul_inv] using t
  have v3 : ((3 : Fin 10) : ℕ) = 3 := rfl
  rw [constant, v3] at h3
  rw [h, same, tail]
  push_cast at h3 ⊢
  linarith

/-- The claim `m1`. -/
theorem certificate :
    -- second book: for a nonempty family with an upper bound the union is again such a set, and it
    -- is the least upper bound
    (∀ F : Set Cut, F.Nonempty → BddAbove F →
      ∃ U : Cut, (U : Set ℚ) = ⋃ L ∈ F, (L : Set ℚ) ∧ IsLUB F U) ∧
    -- the example of the page: the set for `√2` is such a set, that of all fractions below `√2`
    (IsCut {r : ℚ | r < 0 ∨ r ^ 2 < 2} ∧ {r : ℚ | r < 0 ∨ r ^ 2 < 2} = {r : ℚ | (r : ℝ) < √2}) ∧
    -- third book: `0.333... + 0.666...` is `1`
    (ofDigits (fun _ => (3 : Fin 10)) = 1 / 3 ∧ ofDigits (fun _ => (6 : Fin 10)) = 2 / 3) ∧
    -- for every `n` there are rows `d`, `d'` that agree with `0.333...` in the first `n` places, and
    -- with `0.666...` the one gives a sum below `1`, and the other one a sum that is at least `1`
    ∀ n : ℕ, ∃ d d' : ℕ → Fin 10,
      (∀ i < n, d i = 3 ∧ d' i = 3) ∧
      (0 < ofDigits d ∧ ofDigits d < 1) ∧ (0 < ofDigits d' ∧ ofDigits d' < 1) ∧
      ofDigits d + ofDigits (fun _ => (6 : Fin 10)) < 1 ∧
      1 ≤ ofDigits d' + ofDigits (fun _ => (6 : Fin 10)) ∧
      -- the sums are `0.9...` (if at least one place is seen) and `1.0...`
      (1 ≤ n → 9 / 10 ≤ ofDigits d + ofDigits (fun _ => (6 : Fin 10))) ∧
      ofDigits d' + ofDigits (fun _ => (6 : Fin 10)) < 11 / 10 := by
  have h3 : ofDigits (fun _ => (3 : Fin 10)) = 1 / 3 := by
    rw [constant, show ((3 : Fin 10) : ℕ) = 3 from rfl]; norm_num
  have h6 : ofDigits (fun _ => (6 : Fin 10)) = 2 / 3 := by
    rw [constant, show ((6 : Fin 10) : ℕ) = 6 from rfl]; norm_num
  refine ⟨fun F hF hb => ⟨⟨_, union_isCut F hF hb⟩, rfl, ?_, ?_⟩,
    ⟨below_sqrt_two ▸ below_isCut √2, below_sqrt_two⟩, ⟨h3, h6⟩, fun n => ⟨row n 2, row n 4, ?_, ?_⟩⟩
  · intro L hL
    exact Set.subset_biUnion_of_mem (u := fun L : Cut => (L : Set ℚ)) hL
  · intro M hM
    exact Set.iUnion₂_subset fun L hL => hM hL
  · intro i hi
    simp [row, hi]
  · have p : (0 : ℝ) < (10 ^ n)⁻¹ := by positivity
    have q : ((10 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [row_value, row_value, h6, show ((2 : Fin 10) : ℕ) = 2 from rfl,
      show ((4 : Fin 10) : ℕ) = 4 from rfl]
    push_cast
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith,
      fun hn => ?_, by linarith⟩
    have q' : ((10 : ℝ) ^ n)⁻¹ ≤ 10⁻¹ :=
      inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
    linarith

end Arche.Developments.ThreeBooks.Claim1
