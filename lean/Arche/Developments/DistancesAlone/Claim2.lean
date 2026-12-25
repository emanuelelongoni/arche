import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.near.limits.distances-alone`, stated in
the section "What the halving distance is like".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- Every point of a ball is its centre. -/
theorem ball_eq {p q : ℤ} {r : ℝ} (h : q ∈ ball d p r) : ball d q r = ball d p r := by
  have h' : d p q < r := by rw [d_symm]; exact h
  ext x
  exact ⟨fun hx => (d_max x q p).trans_lt (max_lt hx h),
    fun hx => (d_max x p q).trans_lt (max_lt hx h')⟩

/-- The ball around `p` with the radius `1/4`. -/
theorem quarter (p x : ℤ) : x ∈ ball d p (1 / 4) ↔ (8 : ℤ) ∣ x - p := by
  have e : (8 : ℤ) = 2 ^ 3 := by norm_num
  rw [e, ← size_le_iff]
  change size (x - p) < 1 / 4 ↔ _
  constructor
  · intro h
    by_cases h0 : x - p = 0
    · rw [h0, size_zero]; positivity
    · rw [size_le_iff, dvd_iff_le h0]
      by_contra hv
      have : (2 : ℝ) ^ padicValInt 2 (x - p) ≤ 2 ^ 2 :=
        pow_le_pow_right₀ one_le_two (by omega)
      have := inv_anti₀ (by positivity) this
      rw [size_of_ne h0] at h
      norm_num at this h
      linarith
  · intro h
    refine h.trans_lt ?_
    norm_num

/-- The claim `m2`. In Lean `ball d p r` is the set of the `x` with `d x p < r`, for any real `r`. -/
theorem certificate :
    -- `B(5, 1/4)` is `5 + 8ℤ`, and `B(0, 1/4)` is `8ℤ`
    (ball d 5 (1 / 4) = {x | ∃ k : ℤ, x = 5 + 8 * k} ∧
      ball d 0 (1 / 4) = {x | ∃ k : ℤ, x = 8 * k}) ∧
    -- every point of a ball is its centre
    (∀ (p q : ℤ) (r : ℝ), q ∈ ball d p r → ball d q r = ball d p r) ∧
    -- two balls with the same radius are equal or disjoint
    (∀ (p q : ℤ) (r : ℝ), ball d p r = ball d q r ∨ Disjoint (ball d p r) (ball d q r)) ∧
    -- `B(0, r)` is a subgroup, and `B(p, r)` is its coset `p + B(0, r)`
    (∀ r > 0, ∃ H : AddSubgroup ℤ, (H : Set ℤ) = ball d 0 r ∧
      ∀ p : ℤ, ball d p r = (fun h => p + h) '' (H : Set ℤ)) := by
  refine ⟨⟨?_, ?_⟩, fun p q r => ball_eq, fun p q r => ?_, fun r hr => ?_⟩
  · ext x
    rw [quarter]
    exact exists_congr fun k => by omega
  · ext x
    rw [quarter]
    exact exists_congr fun k => by omega
  · by_cases h : Disjoint (ball d p r) (ball d q r)
    · exact Or.inr h
    · obtain ⟨x, hp, hq⟩ := Set.not_disjoint_iff.1 h
      exact Or.inl ((ball_eq hp).symm.trans (ball_eq hq))
  · have mem (x : ℤ) : x ∈ ball d 0 r ↔ size x < r := by
      change size (x - 0) < r ↔ _
      rw [sub_zero]
    refine ⟨{ carrier := ball d 0 r
              add_mem' := fun {a b} ha hb => ?_
              zero_mem' := ?_
              neg_mem' := fun {a} ha => ?_ }, rfl, fun p => ?_⟩
    · rw [mem] at *
      exact (size_add a b).trans_lt (max_lt ha hb)
    · rw [mem, size_zero]
      exact hr
    · rw [mem] at *
      rwa [size_neg]
    · ext x
      constructor
      · intro hx
        exact ⟨x - p, (mem _).2 hx, by ring⟩
      · rintro ⟨h, hh, rfl⟩
        change size (p + h - p) < r
        rw [add_sub_cancel_left]
        exact (mem h).1 hh

end Arche.Developments.DistancesAlone.Claim2
