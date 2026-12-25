import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.nearest.best.three-points`, stated in the problem
"How strong are the teams?".
-/

variable {n : ℕ}

/-- The sum of the squares of the errors, each pair `i < j` counted once. -/
def cost (r : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (r i j - (x i - x j)) ^ 2 else 0

/-- The list `x` of strengths is best: no other list has a smaller sum. -/
def Best (r : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop := ∀ y, cost r x ≤ cost r y

/-- If each result is counted from both sides, the sum doubles. -/
theorem two_mul_cost {r : Fin n → Fin n → ℝ} (hr : ∀ i j, r j i = -r i j)
    (x : Fin n → ℝ) : 2 * cost r x = ∑ i, ∑ j, (r i j - (x i - x j)) ^ 2 := by
  have h1 : cost r x = ∑ i, ∑ j, if j < i then (r i j - (x i - x j)) ^ 2 else 0 := by
    rw [cost, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [hr i j]
      ring
    · rfl
  rw [two_mul]
  nth_rw 2 [h1]
  rw [cost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h
    have h0 : r i i = 0 := by linarith [hr i i]
    simp [h0]
  · simp [h, h.not_gt]

/-- The sum of all results is `0`, since each is counted once with each sign. -/
theorem sum_all {r : Fin n → Fin n → ℝ} (hr : ∀ i j, r j i = -r i j) :
    ∑ i, ∑ j, r i j = 0 := by
  have h : ∑ i, ∑ j, r i j = -∑ i, ∑ j, r i j := by
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hr i j
  linarith

/-- How far a list is from the best sum. -/
theorem excess (hn : 1 ≤ n) {r : Fin n → Fin n → ℝ} (hr : ∀ i j, r j i = -r i j)
    (h : Fin n → ℝ) :
    2 * cost r (fun i => (∑ j, r i j) / n + h i) =
      2 * cost r (fun i => (∑ j, r i j) / n) + ∑ i, ∑ j, (h i - h j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set u : Fin n → ℝ := fun i => (∑ j, r i j) / n with hu
  have hu0 : ∑ i, u i = 0 := by rw [hu, ← Finset.sum_div, sum_all hr, zero_div]
  let e : Fin n → Fin n → ℝ := fun i j => r i j - (u i - u j)
  have he : ∀ i, ∑ j, e i j = 0 := fun i => by
    simp only [e, Finset.sum_sub_distrib, hu0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [hu]
    field_simp
    ring
  have hanti : ∀ i j, e j i = -e i j := fun i j => by
    simp only [e, hr i j]
    ring
  have h1 : ∑ i, ∑ j, e i j * h i = 0 := by
    simp only [← Finset.sum_mul, he, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ i, ∑ j, e i j * h j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ => hanti i j, Finset.sum_neg_distrib, he]
    simp
  rw [two_mul_cost hr, two_mul_cost hr]
  have h3 : ∀ i j, (r i j - (u i + h i - (u j + h j))) ^ 2 =
      (r i j - (u i - u j)) ^ 2 + (h i - h j) ^ 2 - 2 * (e i j * h i) + 2 * (e i j * h j) :=
    fun i j => by
      simp only [e]
      ring
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- The first part: the best lists. -/
theorem best_iff (hn : 1 ≤ n) {r : Fin n → Fin n → ℝ} (hr : ∀ i j, r j i = -r i j)
    (x : Fin n → ℝ) : Best r x ↔ ∃ t : ℝ, ∀ i, x i = (∑ j, r i j) / n + t := by
  have hx : ∀ x : Fin n → ℝ, x = fun i => (∑ j, r i j) / n + (x i - (∑ j, r i j) / n) :=
    fun x => funext fun i => by ring
  have hnn : ∀ h : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, (h i - h j) ^ 2 := fun h =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  constructor
  · intro h
    have h1 := h fun i => (∑ j, r i j) / n
    have h2 := excess hn hr fun i => x i - (∑ j, r i j) / n
    rw [← hx x] at h2
    have h3 := le_antisymm (by linarith) (hnn fun i => x i - (∑ j, r i j) / n)
    let k : Fin n := ⟨0, by omega⟩
    refine ⟨x k - (∑ j, r k j) / n, fun i => ?_⟩
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h4 k (Finset.mem_univ k)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h5]
  · rintro ⟨t, ht⟩ y
    have h1 := excess hn hr fun _ => t
    have h2 := excess hn hr fun i => y i - (∑ j, r i j) / n
    rw [← hx y] at h2
    rw [← funext ht] at h1
    have h3 := hnn fun i => y i - (∑ j, r i j) / n
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    linarith

/-- The results of the three teams `A`, `B`, `C`, numbered `0`, `1`, `2`: `A` against `B` is `3`,
`B` against `C` is `2`, and `C` against `A` is `1`. -/
def three : Fin 3 → Fin 3 → ℝ := ![![0, 3, -1], ![-3, 0, 2], ![1, -2, 0]]

/-- The claim `m5`. -/
theorem certificate :
    -- the best lists for `n` teams
    (∀ n : ℕ, 1 ≤ n → ∀ r : Fin n → Fin n → ℝ, (∀ i j, r j i = -r i j) →
      ∀ x : Fin n → ℝ, Best r x ↔ ∃ t : ℝ, ∀ i, x i = (∑ j, r i j) / n + t) ∧
    -- the table of the three teams has the three results and the rule of signs
    (three 0 1 = 3 ∧ three 1 2 = 2 ∧ three 2 0 = 1 ∧ ∀ i j, three j i = -three i j) ∧
    -- the only best list with the sum `0`
    (∀ x : Fin 3 → ℝ, Best three x ∧ ∑ i, x i = 0 ↔ x = ![2 / 3, -1 / 3, -1 / 3]) ∧
    -- no list makes the sum of the squares `0`
    ∀ x : Fin 3 → ℝ, cost three x ≠ 0 := by
  have hr : ∀ i j, three j i = -three i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [three]
  refine ⟨fun n hn r hr x => best_iff hn hr x, ⟨rfl, rfl, rfl, hr⟩, fun x => ?_, fun x h => ?_⟩
  · rw [best_iff (by norm_num) hr]
    constructor
    · rintro ⟨⟨t, ht⟩, h0⟩
      have e0 := ht 0
      have e1 := ht 1
      have e2 := ht 2
      norm_num [three, Fin.sum_univ_three] at e0 e1 e2
      rw [Fin.sum_univ_three] at h0
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨⟨0, fun i => ?_⟩, by norm_num [Fin.sum_univ_three]⟩
      fin_cases i <;> norm_num [three, Fin.sum_univ_three]
  · have h1 : cost three x =
        (3 - (x 0 - x 1)) ^ 2 + (-1 - (x 0 - x 2)) ^ 2 + (2 - (x 1 - x 2)) ^ 2 := by
      simp [cost, three, Fin.sum_univ_three]
    rw [h1] at h
    nlinarith [sq_nonneg ((3 - (x 0 - x 1)) + (-1 - (x 0 - x 2))),
      sq_nonneg ((3 - (x 0 - x 1)) - (2 - (x 1 - x 2))),
      sq_nonneg ((-1 - (x 0 - x 2)) + (2 - (x 1 - x 2)))]

end Arche.Developments.MissedPoints.Claim5
