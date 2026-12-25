import Arche.Lessons.First.W5Operators.Continuous
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.operators.bounded.hairs-breadth`, stated in the problem
"Make the sum zero". The rows are `ℕ →₀ ℝ`; the places are numbered from `0`.
-/

open Finset
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Continuous

/-- The rows of numbers of which only finitely many are not 0. -/
abbrev Row := ℕ →₀ ℝ

/-- The sum of a row. -/
noncomputable def f : Row →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

/-- The row `(1, 0, 0, …)`. -/
noncomputable def e : Row := Finsupp.single 0 1

/-- The largest entry without the sign. -/
noncomputable def largest (x : Row) : ℝ := ⨆ i, |x i|

/-- The sum of the entries without their signs. -/
noncomputable def total (x : Row) : ℝ := ∑ i ∈ x.support, |x i|

/-- The row with the entry `c` in the first `n` places and `0` after them. -/
noncomputable def block (n : ℕ) (c : ℝ) : Row :=
  Finsupp.onFinset (range n) (fun i => if i < n then c else 0) fun i h => by
    rw [mem_range]; by_contra H; exact h (ite_eq_right H)

theorem block_apply (n : ℕ) (c : ℝ) (i : ℕ) : block n c i = if i < n then c else 0 := rfl

/-- The sum may be taken over any finite set of places that contains the entries. -/
theorem f_eq {x : Row} {s : Finset ℕ} (h : x.support ⊆ s) : f x = ∑ i ∈ s, x i := by
  rw [f, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp)]
  simp

theorem total_eq {x : Row} {s : Finset ℕ} (h : x.support ⊆ s) : total x = ∑ i ∈ s, |x i| :=
  sum_subset h fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, abs_zero]

theorem f_block (n : ℕ) (c : ℝ) : f (block n c) = n * c := by
  have h : (block n c).support ⊆ range n := Finsupp.support_onFinset_subset
  rw [f_eq h,
    sum_congr rfl fun i hi => by rw [block_apply, ite_eq_left (mem_range.1 hi)]]
  simp

theorem largest_isGreatest (x : Row) : IsGreatest (Set.range fun i => |x i|) (largest x) := by
  have fin : (Set.range fun i => |x i|).Finite := by
    refine ((x.support.finite_toSet.image fun i => |x i|).insert 0).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : x i = 0
    · left; simp [h]
    · right; exact ⟨i, by simpa using h, rfl⟩
  exact ⟨(Set.range_nonempty _).csSup_mem fin, fun _ h => le_csSup fin.bddAbove h⟩

theorem le_largest (x : Row) (i : ℕ) : |x i| ≤ largest x := (largest_isGreatest x).2 ⟨i, rfl⟩

theorem largest_isNorm : IsNorm ℝ largest := by
  refine ⟨fun x => (abs_nonneg _).trans (le_largest x 0),
    fun x h => Finsupp.ext fun i => abs_nonpos_iff.1 ((le_largest x i).trans h.le),
    fun t x => ?_, fun x y => ciSup_le fun i =>
      (abs_add_le _ _).trans (add_le_add (le_largest x i) (le_largest y i))⟩
  simp only [largest, Real.norm_eq_abs, smul_apply, smul_eq_mul, abs_mul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg t) _).symm

theorem total_isNorm : IsNorm ℝ total := by
  refine ⟨fun x => sum_nonneg fun _ _ => abs_nonneg _, fun x h => Finsupp.ext fun i => ?_,
    fun t x => ?_, fun x y => ?_⟩
  · by_contra hi
    exact hi (abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h i
      (Finsupp.mem_support_iff.2 hi)))
  · rw [total_eq (Finsupp.support_smul (b := t) (g := x)), total, mul_sum]
    exact sum_congr rfl fun i _ => by simp [abs_mul]
  · classical
    rw [total_eq (Finsupp.support_add (g₁ := x) (g₂ := y)), total_eq (subset_union_left),
      total_eq (x := y) (subset_union_right (s₁ := x.support)), ← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_add_le _ _

/-- The size of a block. -/
theorem largest_block {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) : largest (block n c) = c := by
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · rw [block_apply]; split_ifs <;> simp [abs_of_nonneg hc, hc]
  · have := le_largest (block n c) 0
    rwa [block_apply, ite_eq_left (by omega), abs_of_nonneg hc] at this

theorem f_e : f e = 1 := by simp [f, e]

theorem total_e : total e = 1 := by
  rw [total_eq (x := e) (s := {0}) Finsupp.support_single_subset]
  simp [e]

/-- A sum is not larger than the sum without signs. -/
theorem abs_f_le (x : Row) : |f x| ≤ total x := by
  rw [f_eq subset_rfl]; exact abs_sum_le_sum_abs _ _

/-- The claim `m6`. -/
theorem certificate :
    -- both lengths are norms, and the first is the largest entry without the sign
    (IsNorm ℝ largest ∧ IsNorm ℝ total ∧
      ∀ x : Row, IsGreatest (Set.range fun i => |x i|) (largest x)) ∧
    -- `f` is the sum of the row
    (∀ x : Row, f x = ∑ i ∈ x.support, x i) ∧
    -- the row of the text, with `1999` negative entries
    (∃ u : Row, u 0 = 1999 / 2000 ∧ (∀ i, 1 ≤ i → i < 2000 → u i = -(1 / 2000)) ∧
      (∀ i, 2000 ≤ i → u i = 0) ∧ f u = 0 ∧ largest (e - u) = 1 / 2000) ∧
    -- `f` has no factor for the largest entry: the row with `n` entries 1
    (∀ n : ℕ, 1 ≤ n → largest (block n 1) = 1 ∧ f (block n 1) = n) ∧
    (¬ ∃ C : ℝ, ∀ x, |f x| ≤ C * largest x) ∧
    -- for the sum without signs the distance from `e` is at least 1, and `u = 0` has the distance 1
    (∀ u : Row, f u = 0 → 1 ≤ total (e - u)) ∧ (f 0 = 0 ∧ total (e - 0) = 1) ∧
    -- and `f` has the factor 1, which is the least
    (Serves total (fun y => |y|) f 1 ∧ opNorm total (fun y => |y|) f = 1) := by
  have ones : ∀ n : ℕ, 1 ≤ n → largest (block n 1) = 1 ∧ f (block n 1) = n := fun n hn =>
    ⟨largest_block hn zero_le_one, by rw [f_block, mul_one]⟩
  have serve : Serves total (fun y => |y|) f 1 :=
    ⟨zero_le_one, fun x => by rw [one_mul]; exact abs_f_le x⟩
  refine ⟨⟨largest_isNorm, total_isNorm, largest_isGreatest⟩, fun x => f_eq subset_rfl,
    ⟨e - block 2000 (1 / 2000), ?_, fun i h1 h2 => ?_, fun i hi => ?_, ?_, ?_⟩, ones, ?_,
    fun u hu => ?_, ⟨map_zero f, by rw [sub_zero, total_e]⟩, serve,
    opNorm_eq total_isNorm serve total_e.le (by simp [f_e])⟩
  · rw [sub_apply, block_apply]; norm_num [e]
  · rw [sub_apply, block_apply, ite_eq_left h2, e, Finsupp.single_eq_of_ne (by omega), zero_sub]
  · rw [sub_apply, block_apply, ite_eq_right (by omega), e, Finsupp.single_eq_of_ne (by omega),
      sub_zero]
  · rw [map_sub, f_e, f_block]; norm_num
  · rw [sub_sub_cancel]; exact largest_block (by norm_num) (by norm_num)
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    have pos := (le_max_right _ _).trans_lt hn
    have := hC (block n 1)
    obtain ⟨h1, h2⟩ := ones n (by exact_mod_cast pos)
    rw [h1, h2, Nat.abs_cast] at this
    linarith [le_max_left C 0]
  · have := abs_f_le (e - u)
    rwa [map_sub, f_e, hu, sub_zero, abs_one] at this

end Arche.Developments.HairsBreadth.Claim6
