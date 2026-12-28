import Arche.Lessons.Next.N12Chance.Waiting
import Mathlib.Analysis.PSeries
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# How long until somebody has worse luck than I?
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.BadLuck
open Finset Waiting
open scoped ENNReal

/-! ## Part (a) -/

section order
variable {m : ℕ} (a : Fin m → ℝ) (n : ℕ)

open Classical in
/-- The orders in which the largest of the first `n` numbers stands in place `i`. In the order `s`
the number `a (s j)` stands in place `j`. -/
def leads (i : Fin m) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter fun s => ∀ j : Fin m, j.val < n → a (s j) ≤ a (s i)

/-- Exchanging the places `i` and `k` is a bijection from the orders with the largest number in `i`
to those with the largest number in `k`. -/
theorem exchange (i k : Fin m) (hi : i.val < n) (hk : k.val < n) :
    (leads a n i).card = (leads a n k).card := by
  have stays (j : Fin m) (hj : j.val < n) : (Equiv.swap i k j).val < n := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine card_bij' (fun s _ => s * Equiv.swap i k) (fun s _ => s * Equiv.swap i k) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [leads, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right] at hs ⊢
    exact fun j hj => hs _ (stays j hj)
  · intro s hs
    simp only [leads, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left] at hs ⊢
    exact fun j hj => hs _ (stays j hj)
  · intro s _; simp [mul_assoc]
  · intro s _; simp [mul_assoc]

/-- Step 1. The first of the numbers is the largest among the first `n` with the chance `1 / n`. -/
theorem largest_first (inj : Function.Injective a) (hn : 1 ≤ n) (hm : n ≤ m) :
    ((leads a n ⟨0, by omega⟩).card : ℝ) / (m.factorial : ℝ) = 1 / n := by
  classical
  let z : Fin m := ⟨0, by omega⟩
  let places : Finset (Fin m) := univ.filter fun i => i.val < n
  have count : places.card = n := by
    have : places = univ.map (Fin.castLEEmb hm) := by
      ext i
      simp only [places, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have disj : (places : Set (Fin m)).PairwiseDisjoint (leads a n) := by
    intro i hi k hk ne
    refine disjoint_left.mpr fun s hs ht => ne ?_
    simp only [places, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
    simp only [leads, mem_filter, mem_univ, true_and] at hs ht
    exact s.injective (inj (le_antisymm (ht i hi) (hs k hk)))
  have all : places.biUnion (leads a n) = univ := by
    refine eq_univ_of_forall fun s => ?_
    obtain ⟨i, hi, max⟩ := places.exists_max_image (fun i => a (s i))
      ⟨z, by simp only [places, z, mem_filter, mem_univ, true_and]; omega⟩
    refine mem_biUnion.mpr ⟨i, hi, ?_⟩
    simp only [leads, mem_filter, mem_univ, true_and]
    exact fun j hj => max j (by simpa [places] using hj)
  have total : n * (leads a n z).card = m.factorial := by
    have := card_biUnion disj
    rw [all, card_univ, Fintype.card_perm, Fintype.card_fin,
      sum_congr rfl fun i hi => exchange a n i z (by simpa [places] using hi) (by simp [z]; omega),
      sum_const, count, smul_eq_mul] at this
    exact this.symm
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have fz : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [div_eq_div_iff fz nz, one_mul, mul_comm]
  exact_mod_cast total

end order

/-! ## Parts (b), (c), (d). The outcome `k` stands for `N = k + 1`. -/

/-- The weights from `n + 1` on are differences of neighbouring reciprocals. -/
theorem telescope (n : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (1 / (((n + j : ℕ) + 1 : ℝ) * ((n + j : ℕ) + 2))) =
      ENNReal.ofReal (1 / (n + 1)) := by
  have pos (j : ℕ) : 0 ≤ 1 / (((n + j : ℕ) + 1 : ℝ) * ((n + j : ℕ) + 2)) := by positivity
  have h : HasSum (fun j : ℕ => 1 / (((n + j : ℕ) + 1 : ℝ) * ((n + j : ℕ) + 2)))
      (1 / ((n : ℝ) + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg pos]
    have part (r : ℕ) : ∑ j ∈ range r, 1 / (((n + j : ℕ) + 1 : ℝ) * ((n + j : ℕ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / (((r + n : ℕ) : ℝ) + 1) := by
      rw [sum_congr rfl fun j _ => show 1 / (((n + j : ℕ) + 1 : ℝ) * ((n + j : ℕ) + 2)) =
        1 / (((n + j : ℕ) : ℝ) + 1) - 1 / (((n + (j + 1) : ℕ) : ℝ) + 1) by
          push_cast; field_simp; ring]
      rw [sum_range_sub' (fun j => 1 / (((n + j : ℕ) : ℝ) + 1)) r, add_comm r n]
      simp
    simp_rw [part]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat n)
    simpa [Function.comp_def] using this.const_sub (1 / ((n : ℝ) + 1))
  rw [← ENNReal.ofReal_tsum_of_nonneg pos h.summable, h.tsum_eq]

/-- The law `P(N = n) = 1 / (n (n + 1))`. -/
def law : Space ℕ where
  w k := ENNReal.ofReal (1 / (((k : ℝ) + 1) * (k + 2)))
  total := by simpa using telescope 0

/-- Step 2. `P(N ≥ n + 1) = 1 / (n + 1)`. -/
theorem tail (n : ℕ) : P law {k | n + 1 ≤ k + 1} = ENNReal.ofReal (1 / (n + 1)) := by
  rw [← telescope, ← sum_from (fun k => ENNReal.ofReal (1 / (((k : ℕ) + 1 : ℝ) * ((k : ℕ) + 2)))) n]
  exact tsum_congr fun k => by simp [Set.indicator_apply, law]

/-- Step 3. -/
theorem mean_infinite : mean law (fun k => ((k + 1 : ℕ) : ℝ≥0∞)) = ∞ := by
  rw [(tail_sum law fun k => k + 1).1]
  simp_rw [tail]
  by_contra h
  have s := ENNReal.summable_toReal h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (s.congr fun n => ?_))
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rfl

/-- Step 4. -/
theorem mean_stopped (m : ℕ) : mean law (fun k => ((min (k + 1) m : ℕ) : ℝ≥0∞)) =
    ENNReal.ofReal (∑ n ∈ range m, 1 / ((n : ℝ) + 1)) := by
  rw [(tail_sum law fun k => min (k + 1) m).1, tsum_eq_sum (s := range m),
    ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  · refine sum_congr rfl fun n hn => ?_
    rw [← tail]
    congr 1
    ext k
    have := mem_range.mp hn
    simp only [Set.mem_ofPred_eq, le_min_iff]
    omega
  · intro n hn
    have : {k | n + 1 ≤ min (k + 1) m} = (∅ : Set ℕ) := by
      ext k
      simp only [mem_range] at hn
      simp only [Set.mem_ofPred_eq, le_min_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [this, P]
    simp

/-- `x.prob.chance.bad-luck.solution`. -/
theorem bad_luck :
    -- (a)
    (∀ (m n : ℕ) (a : Fin m → ℝ), Function.Injective a → ∀ (hn : 1 ≤ n) (hm : n ≤ m),
      ((leads a n ⟨0, by omega⟩).card : ℝ) / (m.factorial : ℝ) = 1 / n) ∧
    -- (b) with the comparison
    (∑' k : ℕ, ENNReal.ofReal (1 / (((k : ℝ) + 1) * (k + 2))) = 1 ∧
      (∀ n : ℕ, 1 ≤ n → P law {k | n ≤ k + 1} = ENNReal.ofReal (1 / n)) ∧
      ∀ (m n : ℕ) (a : Fin m → ℝ), Function.Injective a → ∀ (hn : 1 ≤ n) (hm : n ≤ m),
        P law {k | n ≤ k + 1} =
          ENNReal.ofReal ((leads a n ⟨0, by omega⟩).card / (m.factorial : ℝ))) ∧
    -- (c), and the chance of `N = 1`
    (mean law (fun k => ((k + 1 : ℕ) : ℝ≥0∞)) = ∞ ∧ law.w 0 = ENNReal.ofReal (1 / 2)) ∧
    -- (d)
    ∀ m : ℕ, 1 ≤ m → mean law (fun k => ((min (k + 1) m : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (∑ n ∈ range m, 1 / ((n : ℝ) + 1)) := by
  have b (n : ℕ) (hn : 1 ≤ n) : P law {k | n ≤ k + 1} = ENNReal.ofReal (1 / n) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [tail]
    push_cast
    rfl
  refine ⟨fun m n a inj hn hm => largest_first a n inj hn hm, ⟨law.total, b, ?_⟩,
    ⟨mean_infinite, by simp [law]⟩, fun m _ => mean_stopped m⟩
  intro m n a inj hn hm
  rw [b n hn, largest_first a n inj hn hm]

end Arche.Lessons.Next.N12Chance.BadLuck
