import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
opening on shuffled cards.

A pack is a list of cards, the card on top first. The place of a card is its index in the list,
beginning with 0, so `l[x]? = some c` says that the card `c` lies at the place `x` of the pack `l`.
-/

universe u

variable {α : Type u}

/-- Two heaps fall into each other: in turn one card of the first heap and one of the second,
beginning with the first. -/
def riffle : List α → List α → List α
  | a :: as, b :: bs => a :: b :: riffle as bs
  | _, _ => []

/-- One shuffle: the pack is cut in the middle, and the upper half (the first cards of the list) and
the lower half fall into each other, beginning with the upper half. -/
def shuffle (l : List α) : List α :=
  riffle (l.take (l.length / 2)) (l.drop (l.length / 2))

/-- The place to which the card at the place `x` of a pack of `2 * r` cards goes, as claimed. -/
def newPlace (r x : ℕ) : ℕ := if x < r then 2 * x else 2 * x - (2 * r - 1)

theorem riffle_length (as bs : List α) (h : as.length = bs.length) :
    (riffle as bs).length = 2 * as.length := by
  induction as generalizing bs with
  | nil => simp [riffle]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have := ih bs (by simpa using h)
      simp only [riffle, List.length_cons, this]
      ring

theorem riffle_get (as bs : List α) (h : as.length = bs.length) (i : ℕ) :
    (riffle as bs)[2 * i]? = as[i]? ∧ (riffle as bs)[2 * i + 1]? = bs[i]? := by
  induction as generalizing bs i with
  | nil =>
    cases bs with
    | nil => simp [riffle]
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      cases i with
      | zero => simp [riffle]
      | succ i =>
        have := ih bs (by simpa using h) i
        simpa [riffle, Nat.mul_succ] using this

theorem shuffle_length {r : ℕ} {l : List α} (hl : l.length = 2 * r) :
    (shuffle l).length = 2 * r := by
  have h : l.length / 2 = r := by omega
  rw [shuffle, h, riffle_length] <;> simp only [List.length_take, List.length_drop] <;> omega

/-- The card at the place `x` goes to the place `newPlace r x`. -/
theorem shuffle_get {r : ℕ} {l : List α} (hl : l.length = 2 * r) {x : ℕ} (hx : x < 2 * r) :
    (shuffle l)[newPlace r x]? = l[x]? := by
  have h : l.length / 2 = r := by omega
  have hh : (l.take r).length = (l.drop r).length := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [shuffle, h, newPlace]
  split_ifs with hxr
  · rw [(riffle_get _ _ hh x).1, List.getElem?_take_of_lt hxr]
  · have e : 2 * x - (2 * r - 1) = 2 * (x - r) + 1 := by omega
    rw [e, (riffle_get _ _ hh (x - r)).2, List.getElem?_drop]
    congr 1
    omega

theorem newPlace_lt {r x : ℕ} (hx : x < 2 * r) : newPlace r x < 2 * r := by
  unfold newPlace
  split_ifs <;> omega

theorem newPlace_modEq {r x : ℕ} (hx : x < 2 * r) : newPlace r x ≡ 2 * x [MOD 2 * r - 1] := by
  unfold newPlace
  split_ifs with h
  · rfl
  · exact ((Nat.modEq_iff_dvd' (by omega)).2 ⟨1, by omega⟩)

theorem iterate_length {r : ℕ} {l : List α} (hl : l.length = 2 * r) (k : ℕ) :
    (shuffle^[k] l).length = 2 * r := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shuffle_length ih

/-- After `k` shuffles the card of the place `x` lies at the place `(newPlace r)^[k] x`, which is
congruent to `2 ^ k * x`. -/
theorem iterate_get {r : ℕ} {l : List α} (hl : l.length = 2 * r) {x : ℕ} (hx : x < 2 * r) (k : ℕ) :
    (newPlace r)^[k] x < 2 * r ∧ (newPlace r)^[k] x ≡ 2 ^ k * x [MOD 2 * r - 1] ∧
      (shuffle^[k] l)[(newPlace r)^[k] x]? = l[x]? := by
  induction k with
  | zero => exact ⟨hx, by simp [Nat.ModEq], rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨newPlace_lt h1, (newPlace_modEq h1).trans ?_, ?_⟩
    · have := h2.mul_left 2
      rwa [← mul_assoc, ← pow_succ'] at this
    · rw [shuffle_get (iterate_length hl k) h1, h3]

theorem iterate_zero (r k : ℕ) (hr : 1 ≤ r) : (newPlace r)^[k] 0 = 0 :=
  Function.iterate_fixed (by unfold newPlace; split_ifs <;> omega) k

theorem iterate_last (r k : ℕ) (hr : 1 ≤ r) : (newPlace r)^[k] (2 * r - 1) = 2 * r - 1 :=
  Function.iterate_fixed (by unfold newPlace; split_ifs <;> omega) k

/-- `k` shuffles bring every card back if and only if `2 ^ k` is congruent to 1. -/
theorem back_iff {r : ℕ} (hr : 2 ≤ r) {l : List α} (hl : l.length = 2 * r) (hd : l.Nodup) (k : ℕ) :
    shuffle^[k] l = l ↔ 2 ^ k ≡ 1 [MOD 2 * r - 1] := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := iterate_get hl (x := 1) (by omega) k
    rw [h] at h3
    have e := (hd.getElem?_inj (by omega)).1 h3
    rw [e, mul_one] at h2
    exact h2.symm
  · intro h
    have key : ∀ x < 2 * r, (newPlace r)^[k] x = x := by
      intro x hx
      obtain ⟨h1, h2, -⟩ := iterate_get hl hx k
      by_cases h0 : x = 0
      · rw [h0]; exact iterate_zero r k (by omega)
      by_cases hL : x = 2 * r - 1
      · rw [hL]; exact iterate_last r k (by omega)
      have h4 : (newPlace r)^[k] x ≡ x [MOD 2 * r - 1] := by
        have := h.mul_right x
        rw [one_mul] at this
        exact h2.trans this
      have hx' : x % (2 * r - 1) = x := Nat.mod_eq_of_lt (by omega)
      unfold Nat.ModEq at h4
      rw [hx'] at h4
      by_cases h5 : (newPlace r)^[k] x < 2 * r - 1
      · rwa [Nat.mod_eq_of_lt h5] at h4
      · have h6 : (newPlace r)^[k] x = 2 * r - 1 := by omega
        rw [h6, Nat.mod_self] at h4
        omega
    apply List.ext_getElem?
    intro x
    by_cases hx : x < 2 * r
    · have := (iterate_get hl hx k).2.2
      rwa [key x hx] at this
    · rw [List.getElem?_eq_none (by rw [iterate_length hl]; omega),
        List.getElem?_eq_none (by omega)]

/-- The claim `m1`. A pack is any list of pairwise different cards. -/
theorem certificate :
    -- a pack of `2 r` cards, `r ≥ 1`
    (∀ (α : Type u) (r : ℕ), 1 ≤ r → ∀ l : List α, l.length = 2 * r → l.Nodup →
      -- the shuffle takes in turn one card of the upper half and one of the lower half,
      -- beginning with the upper half, and gives again a pack of `2 r` cards
      ((shuffle l).length = 2 * r ∧
        ∀ i < r, (shuffle l)[2 * i]? = l[i]? ∧ (shuffle l)[2 * i + 1]? = l[r + i]?) ∧
      -- the card at the place `x` goes to `2 x` if `x < r`
      (∀ x < r, ∀ c, l[x]? = some c → (shuffle l)[2 * x]? = some c) ∧
      -- and to `2 x - (2 r - 1)` if `x ≥ r`
      (∀ x, r ≤ x → x < 2 * r → ∀ c, l[x]? = some c →
        (shuffle l)[2 * x - (2 * r - 1)]? = some c) ∧
      -- so if a card goes from the place `x` to the place `y`, then `y` is `2 x` modulo `2 r - 1`
      (∀ x y c, l[x]? = some c → (shuffle l)[y]? = some c → y ≡ 2 * x [MOD 2 * r - 1]) ∧
      -- the cards at the places 0 and `2 r - 1` never move
      (∀ k, (shuffle^[k] l)[0]? = l[0]? ∧ (shuffle^[k] l)[2 * r - 1]? = l[2 * r - 1]?) ∧
      -- for `r ≥ 2`, `k` shuffles bring every card back if and only if `2 ^ k` is 1 modulo `2 r - 1`
      (2 ≤ r → ∀ k, shuffle^[k] l = l ↔ 2 ^ k ≡ 1 [MOD 2 * r - 1])) ∧
    -- the least number `k ≥ 1` of shuffles is 8 for 52 cards, 52 for 54 cards and 3 for 8 cards
    (∀ (α : Type u) (l : List α), l.Nodup →
      (l.length = 52 → IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} 8) ∧
      (l.length = 54 → IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} 52) ∧
      (l.length = 8 → IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} 3)) := by
  refine ⟨fun α r hr l hl hd => ⟨⟨shuffle_length hl, fun i hi => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩,
    fun α l hd => ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩⟩
  · have := shuffle_get hl (x := i) (by omega)
    rwa [newPlace, ite_eq_left hi] at this
  · have := shuffle_get hl (x := r + i) (by omega)
    rwa [newPlace, ite_eq_right (by omega),
      show 2 * (r + i) - (2 * r - 1) = 2 * i + 1 by omega] at this
  · intro x hx c hc
    have := shuffle_get hl (x := x) (by omega)
    rwa [newPlace, ite_eq_left hx, hc] at this
  · intro x hx hx' c hc
    have := shuffle_get hl hx'
    rwa [newPlace, ite_eq_right (by omega), hc] at this
  · intro x y c hx hy
    have hx2 : x < 2 * r := by
      rw [← hl]; exact (List.getElem?_eq_some_iff.1 hx).1
    have hy2 : y < 2 * r := by
      rw [← shuffle_length hl]; exact (List.getElem?_eq_some_iff.1 hy).1
    -- the card at the place `y` comes from the place `z`, and `z = x` as the cards are different
    obtain ⟨z, hz, rfl⟩ : ∃ z < 2 * r, newPlace r z = y := by
      rcases Nat.even_or_odd' y with ⟨i, rfl | rfl⟩
      · exact ⟨i, by omega, by rw [newPlace, ite_eq_left (by omega)]⟩
      · exact ⟨r + i, by omega, by rw [newPlace, ite_eq_right (by omega)]; omega⟩
    rw [shuffle_get hl hz, ← hx] at hy
    have e := (hd.getElem?_inj (by omega)).1 hy
    rw [← e]
    exact newPlace_modEq hz
  · intro k
    have h1 := (iterate_get hl (x := 0) (by omega) k).2.2
    have h2 := (iterate_get hl (x := 2 * r - 1) (by omega) k).2.2
    rw [iterate_zero r k hr] at h1
    rw [iterate_last r k hr] at h2
    exact ⟨h1, h2⟩
  · exact fun h2 k => back_iff h2 hl hd k
  · refine ⟨⟨by norm_num, (back_iff (r := 26) (by norm_num) hl hd 8).2 (by decide)⟩, ?_⟩
    rintro k ⟨h1, h2⟩
    rw [back_iff (r := 26) (by norm_num) hl hd] at h2
    by_contra h
    push Not at h
    interval_cases k <;> revert h2 <;> decide
  · refine ⟨⟨by norm_num, (back_iff (r := 27) (by norm_num) hl hd 52).2 (by decide)⟩, ?_⟩
    rintro k ⟨h1, h2⟩
    rw [back_iff (r := 27) (by norm_num) hl hd] at h2
    by_contra h
    push Not at h
    interval_cases k <;> revert h2 <;> decide
  · refine ⟨⟨by norm_num, (back_iff (r := 4) (by norm_num) hl hd 3).2 (by decide)⟩, ?_⟩
    rintro k ⟨h1, h2⟩
    rw [back_iff (r := 4) (by norm_num) hl hd] at h2
    by_contra h
    push Not at h
    interval_cases k <;> revert h2 <;> decide

end Arche.Developments.PowersReturn.Claim1
