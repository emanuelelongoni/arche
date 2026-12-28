import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.cancel.corner.six-is-one`, stated in the problem
"What a one says about a space". `C(X, ℝ)` is the ring of the continuous real functions on `X`, with
sums and products taken value by value.
-/

open Set

/-- The interval from `0` to `1` together with the interval from `2` to `3`. -/
abbrev Two : Set ℝ := Icc 0 1 ∪ Icc 2 3

/-- A continuous function on the two intervals: it is `1` on the first and `0` on the second. -/
def first : C(Two, ℝ) := ⟨fun x => max 0 (min 1 (2 - x)), by fun_prop⟩

theorem first_one (x : Two) (h : (x : ℝ) ∈ Icc (0 : ℝ) 1) : first x = 1 := by
  change max 0 (min 1 (2 - (x : ℝ))) = 1
  rw [min_eq_left (by linarith [h.2]), max_eq_right zero_le_one]

theorem first_zero (x : Two) (h : (x : ℝ) ∈ Icc (2 : ℝ) 3) : first x = 0 := by
  change max 0 (min 1 (2 - (x : ℝ))) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith [h.1]))

/-- The square of `e` is `e` only if `e` has no values but `0` and `1`. -/
theorem values {X : Type*} [TopologicalSpace X] {e : C(X, ℝ)} (he : e ^ 2 = e) (x : X) :
    e x = 0 ∨ e x = 1 := by
  have h : e x ^ 2 = e x := by rw [← pow_apply, he]
  have h1 : e x * (e x - 1) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h1).imp id sub_eq_zero.1

/-- On the interval there are no idempotents but `0` and `1`. -/
theorem interval (e : C(Icc (0 : ℝ) 1, ℝ)) (he : e ^ 2 = e) : e = 0 ∨ e = 1 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  have a : ∃ x, e x ≤ 1 / 2 := by
    by_contra h
    push Not at h
    refine h1 (ContinuousMap.ext fun x => (values he x).resolve_left fun hx => ?_)
    have := h x
    rw [hx] at this
    norm_num at this
  have b : ∃ x, 1 / 2 ≤ e x := by
    by_contra h
    push Not at h
    refine h0 (ContinuousMap.ext fun x => (values he x).resolve_right fun hx => ?_)
    have := h x
    rw [hx] at this
    norm_num at this
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge e.continuous a b
  rcases values he x with h | h <;> rw [h] at hx <;> norm_num at hx

/-- The claim `m8`. -/
theorem certificate :
    -- on the interval from `0` to `1`
    (∀ e : C(Icc (0 : ℝ) 1, ℝ), e ^ 2 = e → e = 0 ∨ e = 1) ∧
    -- so a part with a one is `{0}` or contains the constant function `1`
    (∀ S : NonUnitalSubring C(Icc (0 : ℝ) 1, ℝ),
      (∃ e ∈ S, ∀ s ∈ S, e * s = s ∧ s * e = s) ↔
        (S : Set C(Icc (0 : ℝ) 1, ℝ)) = {0} ∨ 1 ∈ S) ∧
    -- on the two intervals
    (∃ e : C(Two, ℝ), (∀ x : Two, (x : ℝ) ∈ Icc (0 : ℝ) 1 → e x = 1) ∧
      (∀ x : Two, (x : ℝ) ∈ Icc (2 : ℝ) 3 → e x = 0) ∧ e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
      -- it is the one of the part of the functions that are `0` on the second interval
      ∃ S : NonUnitalSubring C(Two, ℝ),
        (S : Set C(Two, ℝ)) = {f | ∀ x : Two, (x : ℝ) ∈ Icc (2 : ℝ) 3 → f x = 0} ∧
        e ∈ S ∧ ∀ s ∈ S, e * s = s ∧ s * e = s) := by
  refine ⟨interval, fun S => ⟨?_, ?_⟩, first, first_one, first_zero, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, heS, h⟩
    rcases interval e (by rw [pow_two]; exact (h e heS).1) with rfl | rfl
    · refine Or.inl (Set.ext fun s => ⟨fun hs => ?_, fun hs => ?_⟩)
      · rw [mem_singleton_iff, ← (h s hs).1, zero_mul]
      · rw [mem_singleton_iff.1 hs]
        exact S.zero_mem
    · exact Or.inr heS
  · rintro (h | h)
    · refine ⟨0, S.zero_mem, fun s hs => ?_⟩
      have hs' : s ∈ (S : Set C(Icc (0 : ℝ) 1, ℝ)) := hs
      rw [h, mem_singleton_iff] at hs'
      simp [hs']
    · exact ⟨1, h, fun s _ => ⟨one_mul s, mul_one s⟩⟩
  · ext x
    rw [pow_apply]
    rcases x.2 with h | h
    · rw [first_one x h, one_pow]
    · rw [first_zero x h, zero_pow two_ne_zero]
  · intro h
    have h1 := first_one ⟨0, Or.inl (by norm_num)⟩ (by norm_num)
    rw [h] at h1
    exact zero_ne_one h1
  · intro h
    have h1 := first_zero ⟨2, Or.inr (by norm_num)⟩ (by norm_num)
    rw [h] at h1
    exact one_ne_zero h1
  · refine ⟨{ carrier := {f | ∀ x : Two, (x : ℝ) ∈ Icc (2 : ℝ) 3 → f x = 0}
              zero_mem' := fun _ _ => rfl
              add_mem' := fun {f g} hf hg x hx => by simp [hf x hx, hg x hx]
              neg_mem' := fun {f} hf x hx => by simp [hf x hx]
              mul_mem' := fun {f g} hf hg x hx => by simp [hf x hx] }, rfl, first_zero, ?_⟩
    intro s hs
    have h1 : first * s = s := by
      ext x
      rw [mul_apply]
      rcases x.2 with h | h
      · rw [first_one x h, one_mul]
      · rw [hs x h, mul_zero]
    exact ⟨h1, by rw [mul_comm, h1]⟩

end Arche.Developments.SixIsOne.Claim8
