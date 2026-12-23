import Mathlib
import Arche.Lessons.Mixing.Shared

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared
noncomputable section
namespace Arche.Lessons.Mixing.Distance
variable {S : Type*} [Fintype S] {μ ν : S → ℝ}

/-- `δ`, the sum of the excesses `a_x = μ_x - min(μ_x, ν_x)`. -/
def excess (μ ν : S → ℝ) : ℝ := ∑ x, (μ x - min (μ x) (ν x))

/-- One of `a_x`, `b_x` is zero. -/
lemma excess_mul (a b : ℝ) : (a - min a b) * (b - min a b) = 0 := by
  rcases le_total a b with h | h <;> simp [h]

/-- `|μ_x - ν_x| = a_x + b_x`. -/
lemma abs_split (a b : ℝ) : |a - b| = (a - min a b) + (b - min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- `δ = 1 - ∑ min`. -/
lemma excess_eq (hμ : μ ∈ simplex S) : excess μ ν = 1 - ∑ x, min (μ x) (ν x) := by
  rw [excess, sum_sub_distrib, hμ.2]

/-- `δ = ∑ b_x`. -/
lemma excess_symm (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    excess μ ν = ∑ x, (ν x - min (μ x) (ν x)) := by
  rw [excess_eq hμ, sum_sub_distrib, hν.2]

lemma excess_nonneg : 0 ≤ excess μ ν :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)

/-- Step 1: the distance is `δ`; the event `{x | ν x < μ x}` attains it. -/
lemma tv_eq_excess (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) : tv μ ν = excess μ ν := by
  have split (A : Finset S) : event μ A - event ν A =
      ∑ x ∈ A, (μ x - min (μ x) (ν x)) - ∑ x ∈ A, (ν x - min (μ x) (ν x)) := by
    simp only [event, sum_sub_distrib]; ring
  have a0 (x : S) : 0 ≤ μ x - min (μ x) (ν x) := sub_nonneg.mpr (min_le_left _ _)
  have b0 (x : S) : 0 ≤ ν x - min (μ x) (ν x) := sub_nonneg.mpr (min_le_right _ _)
  apply le_antisymm
  · refine tv_le fun A => ?_
    have a1 := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => a0 x
    have b1 := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => b0 x
    have a2 := sum_nonneg fun x (_ : x ∈ A) => a0 x
    have b2 := sum_nonneg fun x (_ : x ∈ A) => b0 x
    rw [← excess_symm hμ hν] at b1
    change _ ≤ excess μ ν at a1
    rw [split, abs_le]
    constructor <;> linarith
  · classical
    let A := univ.filter fun x => ν x < μ x
    have ea : ∑ x ∈ A, (μ x - min (μ x) (ν x)) = excess μ ν := by
      rw [excess, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · rw [min_eq_left (not_lt.mp h), sub_self]
    have eb : ∑ x ∈ A, (ν x - min (μ x) (ν x)) = 0 :=
      sum_eq_zero fun x hx => by
        rw [min_eq_right (mem_filter.mp hx).2.le, sub_self]
    have := event_le_tv μ ν A
    rw [split, ea, eb, sub_zero, abs_of_nonneg excess_nonneg] at this
    exact this

/-- (a): the distance is half the sum of the absolute values. -/
lemma tv_eq_half (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv μ ν = 1 / 2 * ∑ x, |μ x - ν x| := by
  simp_rw [abs_split]
  rw [sum_add_distrib, ← excess_symm hμ hν, ← excess, tv_eq_excess hμ hν]; ring

/-- (a), with the notation of the certificates of lin-positive. -/
lemma tv_eq_mass (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) : tv μ ν = 1 / 2 * mass (μ - ν) :=
  tv_eq_half hμ hν

/-- (b), first form. -/
lemma tv_eq_pos (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv μ ν = ∑ x, max (μ x - ν x) 0 := by
  rw [tv_eq_excess hμ hν, excess]
  refine sum_congr rfl fun x _ => ?_
  rcases le_total (μ x) (ν x) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- (b), second form. -/
lemma tv_eq_min (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv μ ν = 1 - ∑ x, min (μ x) (ν x) := (tv_eq_excess hμ hν).trans (excess_eq hμ)

variable [DecidableEq S]

omit [DecidableEq S] in
/-- The mass of a joint distribution is one. -/
lemma joint_total {w : S → S → ℝ} (hw : Joint w μ ν) (hμ : μ ∈ simplex S) :
    ∑ x, ∑ y, w x y = 1 := by simp_rw [hw.2.1, hμ.2]

lemma apart_add_diag (w : S → S → ℝ) : apart w + ∑ x, w x x = ∑ x, ∑ y, w x y := by
  rw [apart, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have : w x x = ∑ y, if x = y then w x y else 0 := by simp
  rw [this, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp

/-- Step 2: every joint distribution has at least the mass `‖μ-ν‖` off the diagonal. -/
lemma tv_le_apart {w : S → S → ℝ} (hw : Joint w μ ν) (hμ : μ ∈ simplex S)
    (hν : ν ∈ simplex S) : tv μ ν ≤ apart w := by
  have diag (x : S) : w x x ≤ min (μ x) (ν x) := le_min
    ((single_le_sum (f := w x) (fun y _ => hw.1 x y) (mem_univ x)).trans_eq (hw.2.1 x))
    ((single_le_sum (f := fun y => w y x) (fun y _ => hw.1 y x) (mem_univ x)).trans_eq
      (hw.2.2 x))
  have h := apart_add_diag w
  rw [joint_total hw hμ] at h
  have := sum_le_sum fun x (_ : x ∈ univ) => diag x
  rw [tv_eq_min hμ hν]
  linarith

/-- Step 3: the common part stays on the diagonal, and the rest is a product. -/
lemma exists_joint (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    ∃ w, Joint w μ ν ∧ apart w = tv μ ν := by
  have ab0 (x : S) := excess_mul (μ x) (ν x)
  have a0 (x : S) : 0 ≤ μ x - min (μ x) (ν x) := sub_nonneg.mpr (min_le_left _ _)
  have b0 (x : S) : 0 ≤ ν x - min (μ x) (ν x) := sub_nonneg.mpr (min_le_right _ _)
  rcases excess_nonneg (μ := μ) (ν := ν) |>.eq_or_lt with h | h
  · have e : μ = ν := by
      have h' := h
      rw [excess_symm hμ hν] at h'
      funext x
      have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => a0 x).mp h.symm x (mem_univ x)
      have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => b0 x).mp h'.symm x (mem_univ x)
      linarith
    subst e
    refine ⟨fun x y => if x = y then μ x else 0, ⟨fun x y => ?_, fun x => by simp,
      fun y => by simp⟩, ?_⟩
    · dsimp only; split_ifs
      · exact hμ.1 x
      · exact le_rfl
    · rw [tv_self, apart]
      exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => by split_ifs <;> rfl
  · let w (x y : S) : ℝ := (if x = y then min (μ x) (ν x) else 0) +
      (μ x - min (μ x) (ν x)) * (ν y - min (μ y) (ν y)) / excess μ ν
    have hw : Joint w μ ν := by
      refine ⟨fun x y => add_nonneg ?_ (div_nonneg (mul_nonneg (a0 x) (b0 y)) h.le),
        fun x => ?_, fun y => ?_⟩
      · split_ifs
        · exact le_min (hμ.1 x) (hν.1 x)
        · exact le_rfl
      · simp only [w, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
        rw [← sum_div, ← mul_sum, ← excess_symm hμ hν, mul_div_cancel_right₀ _ h.ne']
        ring
      · simp only [w, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
        rw [← sum_div, ← sum_mul, ← excess, mul_div_cancel_left₀ _ h.ne']
        ring
    refine ⟨w, hw, ?_⟩
    have diag : ∑ x, w x x = ∑ x, min (μ x) (ν x) :=
      sum_congr rfl fun x _ => by simp [w, ab0 x]
    have := apart_add_diag w
    rw [joint_total hw hμ, diag] at this
    rw [tv_eq_min hμ hν]
    linarith

omit [DecidableEq S] in
lemma tv_le_one (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) : tv μ ν ≤ 1 := by
  rw [tv_eq_min hμ hν]
  linarith [sum_nonneg fun x (_ : x ∈ univ) => le_min (hμ.1 x) (hν.1 x)]

omit [DecidableEq S] in
lemma tv_eq_zero (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) : tv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, fun h => h ▸ tv_self μ⟩
  rw [tv_eq_half hμ hν] at h
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg (μ x - ν x)).mp
    (by linarith) x (mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp this)

omit [DecidableEq S] in
lemma tv_eq_one (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv μ ν = 1 ↔ ¬∃ x, 0 < μ x ∧ 0 < ν x := by
  have m0 (x : S) := le_min (hμ.1 x) (hν.1 x)
  rw [tv_eq_min hμ hν, sub_eq_self, sum_eq_zero_iff_of_nonneg fun x _ => m0 x]
  constructor
  · rintro h ⟨x, h1, h2⟩
    exact (lt_min h1 h2).ne' (h x (mem_univ x))
  · intro h x _
    by_contra hx
    exact h ⟨x, lt_min_iff.mp ((m0 x).lt_of_ne' hx)⟩

/-- prob.mixing.distance.proof -/
theorem distance (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv μ ν = 1 / 2 * ∑ x, |μ x - ν x| ∧
    (tv μ ν = ∑ x, max (μ x - ν x) 0 ∧ tv μ ν = 1 - ∑ x, min (μ x) (ν x)) ∧
    IsLeast {c | ∃ w, Joint w μ ν ∧ apart w = c} (tv μ ν) ∧
    (0 ≤ tv μ ν ∧ tv μ ν ≤ 1) ∧ (tv μ ν = 0 ↔ μ = ν) ∧
    (tv μ ν = 1 ↔ ¬∃ x, 0 < μ x ∧ 0 < ν x) := by
  refine ⟨tv_eq_half hμ hν, ⟨tv_eq_pos hμ hν, tv_eq_min hμ hν⟩, ⟨exists_joint hμ hν, ?_⟩,
    ⟨tv_nonneg _ _, tv_le_one hμ hν⟩, tv_eq_zero hμ hν, tv_eq_one hμ hν⟩
  rintro _ ⟨w, hw, rfl⟩
  exact tv_le_apart hw hμ hν

end Arche.Lessons.Mixing.Distance
