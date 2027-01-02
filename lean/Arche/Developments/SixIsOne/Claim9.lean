import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim9

/-!
Certificate for the claim `m9` of `dev.ring.cancel.corner.six-is-one`.

The places of a sequence are counted from `0`. So the first `k` places are those with a number less
than `k`, and the place `n ≥ 1` of the reading, where the sequence `1/n` has the value `1/n`, is the
place `n - 1` here: the value at the place `n` is `1 / (n + 1)`. Products of sequences and of
functions are taken value by value. `C(X, ℝ)` is the ring of the continuous real functions on `X`.

The lemmas `first`, `first_one`, `first_zero` and `values` are those of `Claim8`, and `connected` is
its `interval` for any connected space.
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

/-- A function with `f * f = f` has no values but `0` and `1`. -/
theorem values {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)} (hf : f * f = f) (x : X) :
    f x = 0 ∨ f x = 1 := by
  have h : f x * f x = f x := by rw [← mul_apply, hf]
  have h1 : f x * (f x - 1) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h1).imp id sub_eq_zero.1

/-- On a connected space such a function is `0` everywhere or `1` everywhere. -/
theorem connected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (f : C(X, ℝ))
    (hf : f * f = f) : (∀ x, f x = 0) ∨ ∀ x, f x = 1 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  push Not at h0 h1
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h0
  have ha' := (values hf a).resolve_right ha
  have hb' := (values hf b).resolve_left hb
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 / 2 : ℝ)) f.continuous
    ⟨a, by rw [ha']; norm_num⟩ ⟨b, by rw [hb']; norm_num⟩
  rcases values hf x with h | h <;> rw [h] at hx <;> norm_num at hx

/-- On a connected part of the two intervals such a function has one value. -/
theorem part {J : Set ℝ} (hJ : IsPreconnected J) (hT : J ⊆ Two) (f : C(Two, ℝ))
    (hf : f * f = f) :
    (∀ x : Two, (x : ℝ) ∈ J → f x = 0) ∨ ∀ x : Two, (x : ℝ) ∈ J → f x = 1 := by
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  let i : C(J, Two) := ⟨inclusion hT, continuous_inclusion hT⟩
  have hi : f.comp i * f.comp i = f.comp i := by
    ext x
    exact DFunLike.congr_fun hf (i x)
  exact (connected (f.comp i) hi).imp (fun h x hx => h ⟨x, hx⟩) fun h x hx => h ⟨x, hx⟩

/-- The claim `m9`. -/
theorem certificate :
    -- (i) a stair is a one for finitely many sequences that are `0` from some place on
    (∀ F : Finset (ℕ → ℝ), (∀ x ∈ F, ∃ N, ∀ n, N ≤ n → x n = 0) →
      ∃ k : ℕ, ∀ x ∈ F, (fun n => if n < k then (1 : ℝ) else 0) * x = x ∧
        x * (fun n => if n < k then (1 : ℝ) else 0) = x) ∧
    -- and no such sequence is a one for all of them
    (¬ ∃ e : ℕ → ℝ, (∃ N, ∀ n, N ≤ n → e n = 0) ∧
      ∀ x : ℕ → ℝ, (∃ N, ∀ n, N ≤ n → x n = 0) → e * x = x) ∧
    -- (ii) what leaves the sequence `1, 1/2, 1/3, …` as it is, is `1` at every place
    (∀ s : ℕ → ℝ, (∀ n : ℕ, s n * (1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1)) → ∀ n, s n = 1) ∧
    -- (iii) two continuous functions on the interval from `0` to `1`, not `0`, with product `0`
    (∀ t : ℝ, 0 < t → t < 1 →
      Continuous (fun x : Icc (0 : ℝ) 1 => max 0 (t - (x : ℝ))) ∧
      Continuous (fun x : Icc (0 : ℝ) 1 => max 0 ((x : ℝ) - t)) ∧
      (fun x : Icc (0 : ℝ) 1 => max 0 (t - (x : ℝ))) ≠ 0 ∧
      (fun x : Icc (0 : ℝ) 1 => max 0 ((x : ℝ) - t)) ≠ 0 ∧
      (fun x : Icc (0 : ℝ) 1 => max 0 (t - (x : ℝ))) *
        (fun x : Icc (0 : ℝ) 1 => max 0 ((x : ℝ) - t)) = 0) ∧
    -- (iv) on the two intervals, with `e` equal to `1` on the first and to `0` on the second
    (∃ e : C(Two, ℝ), (∀ x : Two, (x : ℝ) ∈ Icc (0 : ℝ) 1 → e x = 1) ∧
      (∀ x : Two, (x : ℝ) ∈ Icc (2 : ℝ) 3 → e x = 0) ∧
      -- the functions with `f * f = f` are these four
      (∀ f : C(Two, ℝ), f * f = f ↔ f = 0 ∨ f = 1 ∨ f = e ∨ f = 1 - e) ∧
      -- and the four are different
      ((0 : C(Two, ℝ)) ≠ 1 ∧ 0 ≠ e ∧ 0 ≠ 1 - e ∧ 1 ≠ e ∧ 1 ≠ 1 - e ∧ e ≠ 1 - e) ∧
      -- a part of the ring has a one if and only if it contains one of the four
      -- and all its functions are `0` wherever that one is
      (∀ S : NonUnitalSubring C(Two, ℝ),
        (∃ u ∈ S, ∀ s ∈ S, u * s = s ∧ s * u = s) ↔
          ∃ u : C(Two, ℝ), (u = 0 ∨ u = 1 ∨ u = e ∨ u = 1 - e) ∧ u ∈ S ∧
            ∀ s ∈ S, ∀ x, u x = 0 → s x = 0) ∧
      -- and the one is that same function
      ∀ (S : NonUnitalSubring C(Two, ℝ)) (u : C(Two, ℝ)),
        (u ∈ S ∧ ∀ s ∈ S, u * s = s ∧ s * u = s) ↔
          (u = 0 ∨ u = 1 ∨ u = e ∨ u = 1 - e) ∧ u ∈ S ∧
            ∀ s ∈ S, ∀ x, u x = 0 → s x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, first, first_one, first_zero, ?_⟩
  · intro F hF
    choose! N hN using hF
    have h : ∀ x ∈ F, (fun n => if n < F.sup N then (1 : ℝ) else 0) * x = x := by
      intro x hx
      funext n
      by_cases hn : n < F.sup N
      · rw [Pi.mul_apply, ite_eq_left hn, one_mul]
      · rw [Pi.mul_apply, ite_eq_right hn, zero_mul,
          hN x hx n ((Finset.le_sup hx).trans (not_lt.1 hn))]
    exact ⟨F.sup N, fun x hx => ⟨h x hx, by rw [mul_comm]; exact h x hx⟩⟩
  · rintro ⟨e, ⟨N, hN⟩, h⟩
    have h1 := congrFun (h (Pi.single N 1)
      ⟨N + 1, fun n hn => Pi.single_eq_of_ne (by omega) _⟩) N
    simp [hN N le_rfl] at h1
  · intro s hs n
    have h : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    exact mul_right_cancel₀ h (by rw [hs n, one_mul])
  · intro t h0 h1
    refine ⟨by fun_prop, by fun_prop, fun h => ?_, fun h => ?_, ?_⟩
    · have := congrFun h ⟨0, by norm_num⟩
      simp only [Pi.zero_apply, sub_zero] at this
      linarith [le_max_right 0 t]
    · have := congrFun h ⟨1, by norm_num⟩
      simp only [Pi.zero_apply] at this
      linarith [le_max_right 0 (1 - t)]
    · funext x
      simp only [Pi.mul_apply, Pi.zero_apply]
      rcases le_total t (x : ℝ) with h | h
      · rw [max_eq_left (by linarith : t - (x : ℝ) ≤ 0), zero_mul]
      · rw [max_eq_left (by linarith : (x : ℝ) - t ≤ 0), mul_zero]
  · have four : ∀ f : C(Two, ℝ), f * f = f ↔ f = 0 ∨ f = 1 ∨ f = first ∨ f = 1 - first := by
      intro f
      constructor
      · intro hf
        rcases part isPreconnected_Icc subset_union_left f hf with a | a <;>
          rcases part isPreconnected_Icc subset_union_right f hf with b | b
        · refine Or.inl (ContinuousMap.ext fun x => ?_)
          exact x.2.elim (a x) (b x)
        · refine Or.inr (Or.inr (Or.inr (ContinuousMap.ext fun x => ?_)))
          rcases x.2 with h | h
          · simp [a x h, first_one x h]
          · simp [b x h, first_zero x h]
        · refine Or.inr (Or.inr (Or.inl (ContinuousMap.ext fun x => ?_)))
          rcases x.2 with h | h
          · rw [a x h, first_one x h]
          · rw [b x h, first_zero x h]
        · refine Or.inr (Or.inl (ContinuousMap.ext fun x => ?_))
          exact x.2.elim (a x) (b x)
      · have hq : first * first = first := by
          ext x
          rw [mul_apply]
          rcases x.2 with h | h
          · rw [first_one x h, one_mul]
          · rw [first_zero x h, zero_mul]
        rintro (rfl | rfl | rfl | rfl)
        · exact zero_mul 0
        · exact one_mul 1
        · exact hq
        · linear_combination hq
    have one : ∀ (S : NonUnitalSubring C(Two, ℝ)) (u : C(Two, ℝ)),
        (u ∈ S ∧ ∀ s ∈ S, u * s = s ∧ s * u = s) ↔
          (u = 0 ∨ u = 1 ∨ u = first ∨ u = 1 - first) ∧ u ∈ S ∧
            ∀ s ∈ S, ∀ x, u x = 0 → s x = 0 := by
      intro S u
      constructor
      · rintro ⟨hu, h⟩
        refine ⟨(four u).1 (h u hu).1, hu, fun s hs x hx => ?_⟩
        rw [← (h s hs).1, mul_apply, hx, zero_mul]
      · rintro ⟨h4, hu, h⟩
        have key : ∀ s ∈ S, u * s = s := by
          intro s hs
          ext x
          rw [mul_apply]
          rcases values ((four u).2 h4) x with hx | hx
          · rw [h s hs x hx, mul_zero]
          · rw [hx, one_mul]
        exact ⟨hu, fun s hs => ⟨key s hs, by rw [mul_comm, key s hs]⟩⟩
    refine ⟨four, ?_, fun S => exists_congr (one S), one⟩
    let p : Two := ⟨0, Or.inl (by norm_num)⟩
    let q : Two := ⟨2, Or.inr (by norm_num)⟩
    have hp : first p = 1 := first_one p (by norm_num [p])
    have hq : first q = 0 := first_zero q (by norm_num [q])
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa using DFunLike.congr_fun h p
    · simpa [hp] using DFunLike.congr_fun h p
    · simpa [hq] using DFunLike.congr_fun h q
    · simpa [hq] using DFunLike.congr_fun h q
    · simpa [hp] using DFunLike.congr_fun h p
    · simpa [hp] using DFunLike.congr_fun h p

end Arche.Developments.SixIsOne.Claim9
