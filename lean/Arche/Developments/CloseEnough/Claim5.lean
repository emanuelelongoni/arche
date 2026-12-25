import Arche.Developments.CloseEnough.Claim1
import Mathlib.Data.PNat.Interval
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim5

/-!
Certificate for the claim `m5` of `dev.top.filters.filters-suffice.close-enough`, stated in
the problem "Almost always".

`ℕ+` are the numbers `1, 2, 3, …`. The notions for filters are explained in `Claim1`; `HasLimit a 𝓕 y`
says that the image of `𝓕` under `a` converges to `y`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Developments.CloseEnough.Claim1

open Classical in
/-- The number of elements of `S` among `1, …, n`. -/
noncomputable def count (S : Set ℕ+) (n : ℕ+) : ℕ := ((Finset.Icc 1 n).filter (· ∈ S)).card

/-- `S` has density one: the number of elements of `S` up to `n`, divided by `n`, tends to `1`. -/
def DensityOne (S : Set ℕ+) : Prop :=
  ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |(count S n : ℝ) / n - 1| < ε

open Classical in
/-- `a n = 1` if `n` is a square, and `a n = 0` if not. -/
noncomputable def a (n : ℕ+) : ℝ := if ∃ k : ℕ+, n = k * k then 1 else 0

theorem count_mono {S T : Set ℕ+} (h : S ⊆ T) (n : ℕ+) : count S n ≤ count T n := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hx => h hx)

theorem count_univ (n : ℕ+) : count univ n = n := by
  classical
  simp [count]

theorem count_empty (n : ℕ+) : count ∅ n = 0 := by
  classical
  simp [count]

/-- `S` and its complement together have `n` elements up to `n`. -/
theorem count_compl (S : Set ℕ+) (n : ℕ+) : count S n + count Sᶜ n = n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (p := (· ∈ S))
  rw [PNat.card_Icc] at h
  simpa [count] using h

/-- What is missing from `S ∩ T` is missing from `S` or from `T`. -/
theorem missing_inter (S T : Set ℕ+) (n : ℕ+) :
    count (S ∩ T)ᶜ n ≤ count Sᶜ n + count Tᶜ n := by
  classical
  refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union, mem_compl_iff, mem_inter_iff] at hx ⊢
  tauto

/-- `S` has density one iff the part of the missing numbers tends to `0`. -/
theorem densityOne_iff (S : Set ℕ+) :
    DensityOne S ↔ ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, (count Sᶜ n : ℝ) < ε * n := by
  refine forall₂_congr fun ε _ => exists_congr fun N => forall₂_congr fun n _ => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h : (count S n : ℝ) + count Sᶜ n = n := by exact_mod_cast count_compl S n
  have h' : (count S n : ℝ) / n - 1 = -(count Sᶜ n / n) := by
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← add_div, h, div_self hn.ne', sub_self]
  rw [h', abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hn]

theorem proper : Proper {S | DensityOne S} := by
  refine ⟨⟨⟨univ, fun ε hε => ⟨1, fun n _ => ?_⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [count_univ, div_self (by exact_mod_cast n.ne_zero), sub_self, abs_zero]
    exact hε
  · intro S T hS hST
    refine (densityOne_iff T).2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (densityOne_iff S).1 hS ε hε
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
    exact_mod_cast count_mono (compl_subset_compl.2 hST) n
  · intro S T hS hT
    refine (densityOne_iff _).2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (densityOne_iff S).1 hS (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := (densityOne_iff T).1 hT (ε / 2) (half_pos hε)
    refine ⟨max N M, fun n hn => ?_⟩
    have h1 := hN n (le_trans (le_max_left N M) hn)
    have h2 := hM n (le_trans (le_max_right N M) hn)
    have h3 : (count (S ∩ T)ᶜ n : ℝ) ≤ count Sᶜ n + count Tᶜ n := by
      exact_mod_cast missing_inter S T n
    linarith
  · intro h
    obtain ⟨N, hN⟩ := h 1 one_pos
    have := hN N le_rfl
    rw [count_empty] at this
    norm_num at this

/-- Up to `n` there are at most `√n` squares. -/
theorem count_squares (n : ℕ+) : count {n | ∃ k : ℕ+, n = k * k} n ≤ Nat.sqrt n := by
  classical
  have h : ((Finset.Icc 1 n).filter (· ∈ {n : ℕ+ | ∃ k : ℕ+, n = k * k})).image PNat.val ⊆
      (Finset.Icc 1 (Nat.sqrt n)).image fun k => k * k := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hxn, k, rfl⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨k.pos, Nat.le_sqrt.2 ?_⟩, rfl⟩
    exact_mod_cast (Finset.mem_Icc.1 hxn).2
  have h2 := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ PNat.coe_injective, Nat.card_Icc, Nat.add_sub_cancel] at h2
  exact h2

theorem nonsquares : DensityOne {n | ¬ ∃ k : ℕ+, n = k * k} := by
  refine (densityOne_iff _).2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨⟨(m + 1) * (m + 1), by positivity⟩, fun n hn => ?_⟩
  have hn' : (m + 1) * (m + 1) ≤ (n : ℕ) := hn
  have h1 : (count {n | ¬ ∃ k : ℕ+, n = k * k}ᶜ n : ℝ) ≤ Nat.sqrt n := by
    have : {n : ℕ+ | ¬ ∃ k : ℕ+, n = k * k}ᶜ = {n | ∃ k : ℕ+, n = k * k} := by
      ext x
      simp
    rw [this]
    exact_mod_cast count_squares n
  have h2 : m + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn'
  have h2' : (m : ℝ) + 1 ≤ Nat.sqrt n := by exact_mod_cast h2
  have h3 : (Nat.sqrt n : ℝ) * Nat.sqrt n ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h4 : 1 < ε * Nat.sqrt n := by
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  have h5 : (0 : ℝ) < Nat.sqrt n := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  calc (count {n | ¬ ∃ k : ℕ+, n = k * k}ᶜ n : ℝ) ≤ Nat.sqrt n := h1
    _ < (ε * Nat.sqrt n) * Nat.sqrt n := by nlinarith
    _ = ε * (Nat.sqrt n * Nat.sqrt n) := by ring
    _ ≤ ε * n := by gcongr

/-- The number `N * N + 1` is not a square. -/
theorem not_square (N : ℕ+) : ¬ ∃ k : ℕ+, N * N + 1 = k * k := by
  rintro ⟨k, hk⟩
  have h : (N : ℕ) * N + 1 = k * k := by exact_mod_cast congrArg PNat.val hk
  have hN := N.pos
  rcases le_or_gt (k : ℕ) N with h1 | h1
  · nlinarith
  · nlinarith

/-- The sequence is `1` and `0` again and again, so it has no limit. -/
theorem no_limit : ¬ ∃ y : ℝ, ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |a n - y| < ε := by
  rintro ⟨y, h⟩
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have hle : N ≤ N * N := by
    rw [← PNat.coe_le_coe, PNat.mul_coe]
    exact Nat.le_mul_of_pos_left _ N.pos
  have h1 := hN (N * N) hle
  have h2 := hN (N * N + 1) (hle.trans (PNat.lt_add_right _ _).le)
  have e1 : a (N * N) = 1 := ite_eq_left ⟨N, rfl⟩
  have e2 : a (N * N + 1) = 0 := ite_eq_right (not_square N)
  rw [e1, abs_lt] at h1
  rw [e2, abs_lt] at h2
  linarith [h1.2, h2.1]

/-- The claim `m5`. -/
theorem certificate :
    -- the sets of density one form a proper filter
    Proper {S | DensityOne S} ∧
    -- the sequence that is 1 at the squares and 0 elsewhere
    ((∀ n, (∃ k : ℕ+, n = k * k) → a n = 1) ∧ (∀ n, (¬ ∃ k : ℕ+, n = k * k) → a n = 0)) ∧
    -- converges to 0 along this filter
    HasLimit a {S | DensityOne S} 0 ∧
    -- and does not converge in the usual sense
    ¬ ∃ y : ℝ, ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |a n - y| < ε := by
  refine ⟨proper, ⟨fun n h => ite_eq_left h, fun n h => ite_eq_right h⟩, fun V _ h0 => ?_, no_limit⟩
  refine proper.1.enlarge nonsquares fun n hn => ?_
  have e : a n = 0 := ite_eq_right hn
  change a n ∈ V
  rwa [e]

end Arche.Developments.CloseEnough.Claim5
