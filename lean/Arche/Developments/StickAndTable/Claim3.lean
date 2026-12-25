import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace Arche.Developments.StickAndTable.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.nearest.shadow.stick-and-table`, stated in the problem
"The best guess".
-/

open Finset

section General

variable {ι : Type*} [Fintype ι]

/-- `g` is constant on each group. The groups are the classes of the equivalence relation `r`. -/
def ConstOn (r : Setoid ι) (g : ι → ℝ) : Prop := ∀ i j, r i j → g i = g j

open Classical in
/-- The group of `i`. -/
noncomputable def group (r : Setoid ι) (i : ι) : Finset ι := univ.filter fun j => r i j

/-- The function whose value at `i` is the average of `f` on the group of `i`. -/
noncomputable def avg (r : Setoid ι) (f : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ group r i, f j) / #(group r i)

/-- The sum of the squares of `f - g`. -/
def cost (f g : ι → ℝ) : ℝ := ∑ i, (f i - g i) ^ 2

theorem group_congr (r : Setoid ι) {i j : ι} (h : r i j) : group r i = group r j := by
  ext k
  simp only [group, mem_filter, mem_univ, true_and]
  exact ⟨fun hk => r.trans (r.symm h) hk, fun hk => r.trans h hk⟩

theorem avg_const (r : Setoid ι) (f : ι → ℝ) : ConstOn r (avg r f) := fun i j h => by
  simp only [avg, group_congr r h]

/-- `f` and its averages have the same product with a function that is constant on each group. -/
theorem sum_avg_mul (r : Setoid ι) (f k : ι → ℝ) (hk : ConstOn r k) :
    ∑ i, avg r f i * k i = ∑ i, f i * k i := by
  classical
  have h1 : ∀ i, avg r f i * k i = ∑ j, if r i j then f j * k j / #(group r j) else 0 := by
    intro i
    rw [← sum_filter, avg, div_mul_eq_mul_div, sum_mul, sum_div]
    refine sum_congr (by ext; simp [group]) fun j hj => ?_
    have hij : r i j := (mem_filter.1 hj).2
    rw [hk i j hij, group_congr r hij]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h2 : (univ.filter fun i => r i j) = group r j := by
    ext i
    simp only [group, mem_filter, mem_univ, true_and]
    exact ⟨fun h => r.symm h, fun h => r.symm h⟩
  have h3 : (#(group r j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (a := j) (by simp [group]))
  rw [← sum_filter, h2, sum_const, nsmul_eq_mul]
  field_simp

/-- The theorem of Pythagoras for the averages. -/
theorem cost_eq (r : Setoid ι) (f g : ι → ℝ) (hg : ConstOn r g) :
    cost f g = cost f (avg r f) + ∑ i, (avg r f i - g i) ^ 2 := by
  have h := sum_avg_mul r f (fun i => avg r f i - g i) fun i j hij => by
    simp only [avg_const r f i j hij, hg i j hij]
  have h2 : cost f g - (cost f (avg r f) + ∑ i, (avg r f i - g i) ^ 2) =
      2 * (∑ i, f i * (avg r f i - g i) - ∑ i, avg r f i * (avg r f i - g i)) := by
    simp only [cost, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h, sub_self, mul_zero] at h2
  exact sub_eq_zero.1 h2

end General

/-- The six cases of the die, the numbers `1, ..., 6`. -/
abbrev Die : Type := Icc 1 6

/-- The two groups of the die: the odd and the even numbers. -/
def parity : Setoid Die := Setoid.comap (fun i : Die => (i : ℕ) % 2) ⊥

/-- What the die shows. -/
def shown (i : Die) : ℝ := (i : ℕ)

theorem avg_shown (i : Die) : avg parity shown i = if (i : ℕ) % 2 = 1 then 3 else 4 := by
  have hs : ∀ F : ℕ → ℝ, ∑ j ∈ group parity i, F j =
      ∑ j ∈ Icc 1 6, if (i : ℕ) % 2 = j % 2 then F j else 0 := by
    intro F
    classical
    rw [← sum_coe_sort (Icc 1 6), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [group, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hc : (#(group parity i) : ℝ) = ∑ j ∈ group parity i, (1 : ℝ) := by simp
  have h1 := hs (fun n => (n : ℝ))
  have h2 := hs (fun _ => 1)
  simp only [avg, shown]
  rw [hc, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    norm_num [h, sum_Icc_succ_top, -sum_boole]

/-- The claim `m3`. -/
theorem certificate :
    -- among the functions constant on each group the averages, and only they, have the least cost
    (∀ (ι : Type*) [Fintype ι] [Nonempty ι] (r : Setoid ι) (f g : ι → ℝ),
      (ConstOn r g ∧ ∀ h, ConstOn r h → cost f g ≤ cost f h) ↔ g = avg r f) ∧
    -- the die: the averages are 3 for odd and 4 for even numbers
    (∀ i : Die, avg parity shown i = if (i : ℕ) % 2 = 1 then 3 else 4) ∧
    -- and the average of the six squares is 8/3
    cost shown (avg parity shown) / 6 = 8 / 3 := by
  refine ⟨fun ι _ _ r f g => ⟨?_, ?_⟩, avg_shown, ?_⟩
  · rintro ⟨hg, hmin⟩
    have h1 := cost_eq r f g hg
    have h2 := hmin _ (avg_const r f)
    have h3 : ∑ i, (avg r f i - g i) ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    have h4 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 i (mem_univ i)
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).symm
  · rintro rfl
    refine ⟨avg_const r f, fun h hh => ?_⟩
    rw [cost_eq r f h hh]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  · simp only [cost, avg_shown, shown]
    rw [sum_coe_sort (Icc 1 6) (fun j : ℕ => ((j : ℝ) - if j % 2 = 1 then 3 else 4) ^ 2)]
    norm_num [sum_Icc_succ_top]

end Arche.Developments.StickAndTable.Claim3
