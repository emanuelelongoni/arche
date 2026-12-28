import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
The greedy set cover. `U` is a finite set, `S : Fin m → Finset α` are subsets of `U` with the
union `U`. A run of the greedy method from the covered set `cov` is a list of indices; each
index taken names a set with the largest number of points not yet covered, the run goes on
while `U` is not covered, and it ends when `U` is covered. Ties are broken arbitrarily: any
list with these properties is a run.
-/

namespace Arche.Lessons.Complexity.SetCover

open Finset

/-- The harmonic number `H_d = 1 + 1/2 + ⋯ + 1/d`, with `H_0 = 0`. -/
noncomputable def H (d : ℕ) : ℝ := ∑ i ∈ range d, 1 / ((i : ℝ) + 1)

lemma H_nonneg (d : ℕ) : 0 ≤ H d := sum_nonneg (fun i _ => by positivity)

lemma H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)

/-- `(a - b)/a ≤ H_a - H_b`: each of the `a - b` terms `1/j`, `b < j ≤ a`, is at least `1/a`. -/
lemma H_sub {a b : ℕ} (hb : b ≤ a) (_ha : 0 < a) : ((a : ℝ) - b) / a ≤ H a - H b := by
  have e : H a - H b = ∑ j ∈ Ico b a, 1 / ((j : ℝ) + 1) := by
    unfold H; rw [← sum_range_add_sum_Ico _ hb]; ring
  rw [e]
  have := card_nsmul_le_sum (Ico b a) (fun j : ℕ => 1 / ((j : ℝ) + 1)) (1 / (a : ℝ))
    (fun j hj => by
      have := (mem_Ico.1 hj).2
      have : (j : ℝ) + 1 ≤ a := by exact_mod_cast this
      exact one_div_le_one_div_of_le (by positivity) this)
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hb] at this
  rw [div_eq_mul_one_div]; exact this

variable {α : Type} [DecidableEq α] {m : ℕ} (U : Finset α) (S : Fin m → Finset α)

/-- A run of the greedy method from the covered set `cov`. -/
def Greedy : Finset α → List (Fin m) → Prop
  | cov, [] => U ⊆ cov
  | cov, i :: l => ¬ U ⊆ cov ∧ (∀ j, (S j \ cov).card ≤ (S i \ cov).card) ∧ Greedy (cov ∪ S i) l

/-- The price of a point: a step that covers `k` new points gives each of them `1/k`. -/
noncomputable def price : Finset α → List (Fin m) → α → ℝ
  | _, [], _ => 0
  | cov, i :: l, x => (if x ∈ S i \ cov then 1 / ((S i \ cov).card : ℝ) else 0) + price (cov ∪ S i) l x

lemma price_nonneg (cov : Finset α) (l : List (Fin m)) (x : α) : 0 ≤ price S cov l x := by
  induction l generalizing cov with
  | nil => simp [price]
  | cons i l ih => simp only [price]; exact add_nonneg (by split_ifs <;> positivity) (ih _)

lemma price_covered (l : List (Fin m)) : ∀ cov : Finset α, ∀ x ∈ cov, price S cov l x = 0 := by
  induction l with
  | nil => simp [price]
  | cons i l ih =>
    intro cov x hx
    simp only [price, mem_sdiff, hx, not_true_eq_false, and_false, ite_false, zero_add]
    exact ih _ x (mem_union_left _ hx)

lemma sum_ind (A B : Finset α) (c : ℝ) :
    ∑ x ∈ A, (if x ∈ B then c else 0) = (A ∩ B).card * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]

/-- Step 1. Each step has the total price `1`, so the prices of the points not covered at the
start add up to the number of steps. A set with a new point exists while `U` is not covered,
since the union of the sets is `U`; so each step covers `k ≥ 1` new points. -/
lemma total (hS : ∀ i, S i ⊆ U) (hU : U ⊆ univ.biUnion S) (l : List (Fin m)) :
    ∀ cov : Finset α, Greedy U S cov l → ∑ x ∈ U \ cov, price S cov l x = l.length := by
  induction l with
  | nil => intro cov h; simp [Greedy] at h; simp [sdiff_eq_empty_iff_subset.2 h]
  | cons i l ih =>
    intro cov ⟨open_, best, rest⟩
    simp only [price, sum_add_distrib, sum_ind, List.length_cons, Nat.cast_add, Nat.cast_one]
    have inter : (U \ cov) ∩ (S i \ cov) = S i \ cov := by
      ext x; simp only [mem_inter, mem_sdiff]; have := @hS i x; tauto
    have k1 : 1 ≤ (S i \ cov).card := by
      obtain ⟨x, hxU, hxc⟩ := not_subset.1 open_
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 (hU hxU)
      exact (card_pos.2 ⟨x, mem_sdiff.2 ⟨hj, hxc⟩⟩).trans_le (best j)
    have hk : ((S i \ cov).card : ℝ) ≠ 0 := by positivity
    rw [inter, mul_one_div_cancel hk, ← ih _ rest, add_comm]
    congr 1
    symm
    refine sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)
    · simp only [mem_sdiff, mem_union, not_or] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
    · apply price_covered
      simp only [mem_sdiff, mem_union, not_or, not_and, not_not] at hx hx' ⊢
      by_cases h : x ∈ cov
      · exact Or.inl h
      · exact Or.inr (hx' hx.1 h)

/-- Step 2. For each set `S_j` the prices of its points not covered at the start add up to at
most `H` of their number. When a step takes `S_i`, the points of `S_j` covered in it get the
price `1/k` with `k ≥ |S_j \ cov|` (the method takes a largest set), and `(a-b)/a ≤ H_a - H_b`
says that the `j`-th last point of `S_j` to be covered pays at most `1/j`. -/
lemma one_set (l : List (Fin m)) :
    ∀ cov : Finset α, Greedy U S cov l → ∀ j, ∑ x ∈ S j \ cov, price S cov l x ≤ H (S j \ cov).card := by
  induction l with
  | nil => intro cov _ j; simp [price, H_nonneg]
  | cons i l ih =>
    intro cov ⟨_, best, rest⟩ j
    simp only [price, sum_add_distrib, sum_ind]
    have split : (S j \ cov).card = (S j \ (cov ∪ S i)).card + ((S j \ cov) ∩ (S i \ cov)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_sdiff, mem_inter, not_or]; tauto
      · rw [disjoint_left]; intro x h1 h2; simp only [mem_sdiff, mem_union, not_or, mem_inter] at h1 h2
        exact h1.2.2 h2.2.1
    have second : ∑ x ∈ S j \ cov, price S (cov ∪ S i) l x = ∑ x ∈ S j \ (cov ∪ S i), price S (cov ∪ S i) l x := by
      symm
      refine sum_subset (fun x hx => ?_) (fun x hx hx' => price_covered S l _ x ?_)
      · simp only [mem_sdiff, mem_union, not_or] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · simp only [mem_sdiff, mem_union, not_or, not_and, not_not] at hx hx' ⊢
        exact Or.inr (hx' hx.1 hx.2)
    rw [second]
    have ih' := ih _ rest j
    set a := (S j \ cov).card
    set b := (S j \ (cov ∪ S i)).card
    have hba : b ≤ a := by rw [split]; exact Nat.le_add_right _ _
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · have : ((S j \ cov) ∩ (S i \ cov)).card = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ih'.trans (H_mono hba)
    · have hk : (a : ℝ) ≤ (S i \ cov).card := by exact_mod_cast best j
      have c : (((S j \ cov) ∩ (S i \ cov)).card : ℝ) = a - b := by
        have : (a : ℝ) = b + ((S j \ cov) ∩ (S i \ cov)).card := by exact_mod_cast split
        linarith
      rw [c]
      have hapos : (0 : ℝ) < a := by exact_mod_cast hpos
      have step : ((a : ℝ) - b) * (1 / (S i \ cov).card) ≤ (a - b) / a := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by have : (b : ℝ) ≤ a := by exact_mod_cast hba
                                            linarith) hapos hk
      have := H_sub hba hpos
      linarith

/-- Step 4. `1/j ≤ log j - log (j-1)` for `j ≥ 2` (the integral of `1/t` over `[j-1, j]`,
here by `1 - 1/x ≤ log x`), added up: `H_d ≤ 1 + log d` for `d ≥ 1`. -/
lemma H_log (d : ℕ) (hd : 1 ≤ d) : H d ≤ 1 + Real.log d := by
  induction d, hd using Nat.le_induction with
  | base => simp [H]
  | succ d hd ih =>
    have hsplit : H (d + 1) = H d + 1 / ((d : ℝ) + 1) := by simp [H, sum_range_succ]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have key : 1 / ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) - Real.log d := by
      rw [← Real.log_div (by positivity) hdpos.ne']
      have := Real.one_sub_inv_le_log_of_pos (x := ((d : ℝ) + 1) / d) (by positivity)
      rw [inv_div] at this
      have e : 1 - (d : ℝ) / (d + 1) = 1 / (d + 1) := by field_simp; ring
      linarith
    rw [hsplit]; push_cast; linarith

/-- The largest number of elements of a set `S_i`. -/
def dmax : ℕ := univ.sup (fun i => (S i).card)

/-- The smallest number of sets in a cover. -/
noncomputable def tau : ℕ := sInf {k | ∃ T : Finset (Fin m), U ⊆ T.biUnion S ∧ T.card = k}

/-- logic.complexity.set-cover.proof. Every run of the greedy method takes `g ≤ H_d τ` sets,
`d` the largest size of a set; and for `U ≠ ∅`, `H_d ≤ 1 + ln d ≤ 1 + ln |U|`. -/
theorem certificate (hS : ∀ i, S i ⊆ U) (hU : U = univ.biUnion S) (l : List (Fin m))
    (run : Greedy U S ∅ l) :
    (l.length : ℝ) ≤ H (dmax S) * tau U S ∧
    (U.Nonempty → H (dmax S) ≤ 1 + Real.log (dmax S) ∧
      1 + Real.log (dmax S) ≤ 1 + Real.log U.card) := by
  set d := dmax S
  have hd : ∀ j, (S j).card ≤ d := fun j => le_sup (f := fun i => (S i).card) (mem_univ j)
  refine ⟨?_, fun hne => ?_⟩
  · -- Step 3: compare with a cover with `τ` sets.
    have ne : {k | ∃ T : Finset (Fin m), U ⊆ T.biUnion S ∧ T.card = k}.Nonempty :=
      ⟨_, univ, hU.le, rfl⟩
    obtain ⟨T, hT, hTc⟩ := Nat.sInf_mem ne
    rw [tau, ← hTc]
    have g := total U S hS hU.le l ∅ run
    rw [sdiff_empty] at g
    have cover : ∀ T : Finset (Fin m), ∑ x ∈ T.biUnion S, price S ∅ l x ≤
        ∑ j ∈ T, ∑ x ∈ S j, price S ∅ l x := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert i T hi ih =>
        rw [biUnion_insert, sum_insert hi]
        have := sum_union_inter (s₁ := S i) (s₂ := T.biUnion S) (f := price S ∅ l)
        have : 0 ≤ ∑ x ∈ S i ∩ T.biUnion S, price S ∅ l x := sum_nonneg (fun x _ => price_nonneg S _ _ _)
        linarith
    have sub : ∑ x ∈ U, price S ∅ l x ≤ ∑ x ∈ T.biUnion S, price S ∅ l x :=
      sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => price_nonneg S _ _ _)
    have each : ∀ j ∈ T, ∑ x ∈ S j, price S ∅ l x ≤ H d := by
      intro j _
      have := one_set U S l ∅ run j
      rw [sdiff_empty] at this
      exact this.trans (H_mono (hd j))
    have := sum_le_sum each
    rw [sum_const, nsmul_eq_mul] at this
    rw [← g]; linarith [cover T]
  · -- Step 4, and `1 ≤ d ≤ |U|`.
    obtain ⟨x, hx⟩ := hne
    rw [hU] at hx
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hx
    have d1 : 1 ≤ d := (card_pos.2 ⟨x, hj⟩).trans_le (hd j)
    have dU : d ≤ U.card := Finset.sup_le (fun i _ => card_le_card (hS i))
    refine ⟨H_log d d1, ?_⟩
    have : Real.log d ≤ Real.log U.card :=
      Real.log_le_log (by exact_mod_cast d1) (by exact_mod_cast dU)
    linarith

end Arche.Lessons.Complexity.SetCover
