import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# One element far away

`nt.sumsets.eg-far-point`: the set `{0, …, k - 2} ∪ {M}`.
-/

open scoped Pointwise
open Finset

namespace Arche.Lessons.Sumsets.FarPoint

/-- The set `{0, 1, …, k - 2} ∪ {M}`. -/
def far (k M : ℤ) : Finset ℤ := Icc 0 (k - 2) ∪ {M}

/-- `A` lies in the progression `a, a + q, …, a + (L - 1)q`. -/
def InProgression (A : Finset ℤ) (a q : ℤ) (L : ℕ) : Prop :=
  A ⊆ (range L).image fun i : ℕ => a + i * q

variable {k M : ℤ}

lemma card_far (hk : 3 ≤ k) (hM : 2 * k ≤ M) : (#(far k M) : ℤ) = k := by
  rw [far, card_union_of_disjoint (disjoint_singleton_right.2 (by simp; omega)), card_singleton,
    Int.card_Icc]
  omega

/-- The three groups of sums. -/
lemma sums_far (hk : 3 ≤ k) (hM : 2 * k ≤ M) :
    far k M + far k M = Icc 0 (2 * k - 4) ∪ Icc M (M + k - 2) ∪ {2 * M} := by
  ext x
  simp only [far, mem_add, mem_union, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨a, ha | rfl, b, hb | rfl, rfl⟩ <;> omega
  · rintro ((h | h) | rfl)
    · by_cases hx : x ≤ k - 2
      · exact ⟨x, by omega, 0, by omega, by ring⟩
      · exact ⟨k - 2, by omega, x - (k - 2), by omega, by ring⟩
    · exact ⟨x - M, by omega, M, by omega, by ring⟩
    · exact ⟨M, by omega, M, by omega, by ring⟩

lemma disjoint_far (hk : 3 ≤ k) (hM : 2 * k ≤ M) :
    Disjoint (Icc 0 (2 * k - 4)) (Icc M (M + k - 2)) ∧
    Disjoint (Icc 0 (2 * k - 4) ∪ Icc M (M + k - 2)) {2 * M} := by
  constructor
  · refine disjoint_left.2 fun x h1 h2 => ?_
    rw [mem_Icc] at h1 h2; omega
  · refine disjoint_singleton_right.2 ?_
    simp only [mem_union, mem_Icc]; omega

lemma card_sums_far (hk : 3 ≤ k) (hM : 2 * k ≤ M) : (#(far k M + far k M) : ℤ) = 3 * k - 3 := by
  obtain ⟨h1, h2⟩ := disjoint_far hk hM
  rw [sums_far hk hM, card_union_of_disjoint h2, card_union_of_disjoint h1, card_singleton,
    Int.card_Icc, Int.card_Icc]
  omega

/-- A progression that contains the set has difference `1` and at least `M + 1` members. -/
lemma progression_far (hk : 3 ≤ k) {a q : ℤ} {L : ℕ} (hq : 1 ≤ q)
    (h : InProgression (far k M) a q L) : q = 1 ∧ M + 1 ≤ L := by
  have key : ∀ x ∈ far k M, ∃ i : ℕ, i < L ∧ a + i * q = x := fun x hx => by
    simpa using h hx
  obtain ⟨i, -, hi⟩ := key 0 (by simp [far]; omega)
  obtain ⟨j, -, hj⟩ := key 1 (by simp [far]; omega)
  obtain ⟨l, hl, hl'⟩ := key M (by simp [far])
  -- the difference divides `1 - 0`
  have hd : q ∣ 1 := ⟨j - i, by linarith⟩
  obtain rfl : q = 1 := le_antisymm (Int.le_of_dvd one_pos hd) hq
  exact ⟨rfl, by omega⟩

/-- `nt.sumsets.eg-far-point`. For `k ≥ 3` and `M ≥ 2k` the set `A = {0, …, k - 2} ∪ {M}` has `k`
elements; its sums are three disjoint groups, together `3k - 3 = 3|A| - 3`; a progression that
contains `A` has difference `1` and at least `M + 1` members. So no bound for the length in terms of
`|A|` is possible, and in Freiman's theorem `3|A| - 4` cannot be replaced by `3|A| - 3`. -/
theorem farPoint :
    (∀ k M : ℤ, 3 ≤ k → 2 * k ≤ M →
      (#(far k M) : ℤ) = k ∧
      far k M + far k M = Icc 0 (2 * k - 4) ∪ Icc M (M + k - 2) ∪ {2 * M} ∧
      Disjoint (Icc 0 (2 * k - 4)) (Icc M (M + k - 2)) ∧
      Disjoint (Icc 0 (2 * k - 4) ∪ Icc M (M + k - 2)) {2 * M} ∧
      (#(far k M + far k M) : ℤ) = (2 * k - 3) + (k - 1) + 1 ∧
      (#(far k M + far k M) : ℤ) = 3 * #(far k M) - 3 ∧
      ∀ (a q : ℤ) (L : ℕ), 1 ≤ q → InProgression (far k M) a q L → q = 1 ∧ M + 1 ≤ L) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ N : ℕ, ∃ A : Finset ℤ, #A = n ∧ (#(A + A) : ℤ) = 3 * #A - 3 ∧
      ∀ (a q : ℤ) (L : ℕ), 1 ≤ q → InProgression A a q L → N < L) ∧
    ¬ ∀ A : Finset ℤ, A.Nonempty → (#(A + A) : ℤ) ≤ 3 * #A - 3 →
      ∃ a q : ℤ, 1 ≤ q ∧ ∃ L : ℕ, (L : ℤ) = #(A + A) - #A + 1 ∧ InProgression A a q L := by
  refine ⟨fun k M hk hM => ?_, fun n hn N => ?_, fun h => ?_⟩
  · have h1 := card_far hk hM
    have h2 := card_sums_far hk hM
    exact ⟨h1, sums_far hk hM, (disjoint_far hk hM).1, (disjoint_far hk hM).2, by omega, by omega,
      fun a q L hq hL => progression_far hk hq hL⟩
  · have hk : (3 : ℤ) ≤ n := by omega
    have hM : 2 * (n : ℤ) ≤ 2 * n + N := by omega
    have h1 := card_far hk hM
    have h2 := card_sums_far hk hM
    refine ⟨far n (2 * n + N), by omega, by omega, fun a q L hq hL => ?_⟩
    have := (progression_far hk hq hL).2
    omega
  · have h1 := card_far (k := 3) (M := 6) (by norm_num) (by norm_num)
    have h2 := card_sums_far (k := 3) (M := 6) (by norm_num) (by norm_num)
    obtain ⟨a, q, hq, L, hL, hA⟩ := h (far 3 6) ⟨6, by simp [far]⟩ (by omega)
    have := (progression_far (by norm_num) hq hA).2
    omega

end Arche.Lessons.Sumsets.FarPoint
