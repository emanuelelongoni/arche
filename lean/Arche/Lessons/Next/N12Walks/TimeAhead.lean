import Arche.Lessons.Next.N12Walks.Ahead

/-!
# How long is Ann ahead?

A game that does not end before its first tie belongs to one person until then, and after the tie a
shorter game begins. Ann's tosses are counted along the path, for independent fair tosses.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.TimeAhead
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared AtHome Avoid LastZero Ahead

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-! ## Step 3 -/

/-- Until the first tie at the time `2j` the account is positive, or it is negative. -/
def side (b : Bool) (j : ℕ) : Set (ℕ → Bool) :=
  {x | x ∈ first (2 * j) ∧ if b then 0 < pos x 1 else pos x 1 < 0}

lemma side_upto (b : Bool) {j : ℕ} (hj : 1 ≤ j) : Upto (2 * j) (side b j) := fun x y e =>
  and_congr (first_upto _ x y e) (by rw [pos_congr e (by omega : 1 ≤ 2 * j)])

/-- Both have the same chance. -/
lemma side_chance (h : FairTosses μ X) (b : Bool) {j : ℕ} (hj : 1 ≤ j) :
    μ.real (ev X (side b j)) = 1 / 2 * μ.real (ev X (first (2 * j))) := by
  have k := two_cases h (E := first (2 * j)) (side_upto true hj) (side_upto false hj)
    (fun x => by
      have := one_ne x
      simp only [side, Set.mem_ofPred_eq, ite_true, Bool.false_eq_true, ite_false, ← and_or_left]
      exact ⟨fun u => ⟨u, by omega⟩, fun u => u.1⟩)
    fun x u v => by
      have p := u.2
      have q := v.2
      simp at p q; omega
  have s : μ.real (ev X (side true j)) = μ.real (ev X (side false j)) := by
    rw [← symmetric h (side_upto false hj)]
    congr 2
    ext x
    simp [side, first, pos_swap]
  cases b <;> linarith

/-- Until the first tie all tosses belong to Ann, or none of them does. -/
lemma side_ann {b : Bool} {j : ℕ} {x : ℕ → Bool} (u : x ∈ side b j) :
    ann (2 * j) x = if b then 2 * j else 0 := by
  have key {y : ℕ → Bool} (v : y ∈ side true j) : ann (2 * j) y = 2 * j := by
    rw [ann_all]
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h1
    · simp
    rcases ht.lt_or_eq with c | rfl
    · exact (keep (l := 2 * j - 1) (fun t h1 h2 => v.1.2 t h1 (by omega)) (by simpa using v.2)
        t h1 (by omega)).le
    · exact v.1.1.ge
  cases b
  · have := key (y := swap x) (by simpa [side, first, pos_swap] using u)
    have := ann_swap (2 * j) x
    simp; omega
  · simpa using key u

lemma none_ann (h : FairTosses μ X) (n : ℕ) : μ.real (ev X {x | ann (2 * n) x = 0}) = a n := by
  rw [← all_ann h n, ← symmetric h (ann_upto (2 * n) (2 * n))]
  congr 2
  ext x
  have := ann_swap (2 * n) x
  simp only [Set.mem_ofPred_eq]
  omega

/-- If both have some toss, there is a tie after the start. -/
lemma tie {n k : ℕ} (h0 : 0 < k) (hk : k < n) {x : ℕ → Bool} (u : ann (2 * n) x = 2 * k) :
    ∃ j ∈ Icc 1 n, x ∈ first (2 * j) := by
  by_contra c
  have ne : ∀ t, 1 ≤ t → t ≤ 2 * n → pos x t ≠ 0 := fun t h1 h2 z => c (first_tie h1 h2 z)
  have full {y : ℕ → Bool} (ny : ∀ t, 1 ≤ t → t ≤ 2 * n → pos y t ≠ 0) (p : 0 < pos y 1) :
      ann (2 * n) y = 2 * n := by
    rw [ann_all]
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h1
    exacts [by simp, (keep ny p t h1 ht).le]
  rcases one_ne x with p | p
  · have := full ne (by omega); omega
  · have := full (y := swap x) (fun t h1 h2 => by rw [pos_swap]; exact neg_ne_zero.2 (ne t h1 h2))
      (by rw [pos_swap]; omega)
    have := ann_swap (2 * n) x
    omega

/-- The two cases at the first tie, before the induction hypothesis is used. In a game that starts
with Ann ahead, `2k - 2j` of the later tosses have to be hers, and otherwise all `2k`. -/
lemma split (h : FairTosses μ X) {n k : ℕ} (h0 : 0 < k) (hk : k < n) :
    μ.real (ev X {x | ann (2 * n) x = 2 * k}) =
      1 / 2 * ∑ j ∈ Icc 1 k, μ.real (ev X (first (2 * j))) *
        μ.real (ev X {x | ann (2 * (n - j)) x = 2 * (k - j)}) +
      1 / 2 * ∑ j ∈ Icc 1 (n - k), μ.real (ev X (first (2 * j))) *
        μ.real (ev X {x | ann (2 * (n - j)) x = 2 * k}) := by
  let F : ℕ × Bool → Set (ℕ → Bool) := fun q =>
    {x | x ∈ side q.2 q.1 ∧
      later (2 * q.1) x ∈ {x | (if q.2 then 2 * q.1 else 0) + ann (2 * (n - q.1)) x = 2 * k}}
  have up (b : Bool) (j : ℕ) : Upto (2 * (n - j))
      {x | (if b then 2 * j else 0) + ann (2 * (n - j)) x = 2 * k} := fun x y e => by
    have := (ann_upto (2 * (n - j)) (ann (2 * (n - j)) y) x y e).2 rfl
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [this]
  have val (j : ℕ) (hj : 1 ≤ j) (b : Bool) : μ.real (ev X (F (j, b))) =
      1 / 2 * (μ.real (ev X (first (2 * j))) *
        μ.real (ev X {x | (if b then 2 * j else 0) + ann (2 * (n - j)) x = 2 * k})) := by
    rw [cut h (side_upto b hj) (up b j), side_chance h b hj, mul_assoc]
  rw [cases_sum h (m := 2 * n) (Icc 1 n ×ˢ univ) F]
  · rw [sum_product]
    simp only [Fintype.sum_bool]
    rw [sum_add_distrib, mul_sum, mul_sum]
    congr 1
    · refine Eq.symm ((sum_congr rfl fun j hj => ?_).trans
        (sum_subset (Icc_subset_Icc_right hk.le) fun j hj hj' => ?_))
      · have := mem_Icc.1 hj
        rw [val j this.1]
        congr 4
        ext x
        simp only [Set.mem_ofPred_eq, ite_true]
        omega
      · have := mem_Icc.1 hj
        have : ¬ j ≤ k := fun c => hj' (mem_Icc.2 ⟨this.1, c⟩)
        rw [val j (by omega), show {x | (if true then 2 * j else 0) + ann (2 * (n - j)) x = 2 * k}
          = ∅ by ext x; simp; omega, never, mul_zero, mul_zero]
    · refine Eq.symm ((sum_congr rfl fun j hj => ?_).trans
        (sum_subset (Icc_subset_Icc_right (Nat.sub_le n k)) fun j hj hj' => ?_))
      · have := mem_Icc.1 hj
        rw [val j this.1]
        simp
      · have := mem_Icc.1 hj
        have : ¬ j ≤ n - k := fun c => hj' (mem_Icc.2 ⟨this.1, c⟩)
        rw [val j (by omega), show {x | (if false then 2 * j else 0) + ann (2 * (n - j)) x = 2 * k}
          = ∅ by ext x; have := ann_le (2 * (n - j)) x; simp; omega, never, mul_zero, mul_zero]
  · rintro ⟨j, b⟩ hj
    have := mem_Icc.1 (mem_product.1 hj).1
    exact (upto_cut (side_upto b this.1) (up b j)).mono (by simp only at this ⊢; omega)
  · intro x
    have e (j) (b) (hj : j ∈ Icc 1 n) (u : x ∈ side b j) : ann (2 * n) x =
        (if b then 2 * j else 0) + ann (2 * (n - j)) (later (2 * j) x) := by
      have := mem_Icc.1 hj
      rw [← side_ann u, ← ann_add u.1.1, show 2 * j + 2 * (n - j) = 2 * n by omega]
    constructor
    · intro u
      obtain ⟨j, hj, v⟩ := tie h0 hk u
      rcases one_ne x with p | p
      · have s : x ∈ side true j := ⟨v, by simp [p]⟩
        exact ⟨(j, true), by simpa using hj, s, (e j _ hj s).symm.trans u⟩
      · have s : x ∈ side false j := ⟨v, by simp [p]⟩
        exact ⟨(j, false), by simpa using hj, s, (e j _ hj s).symm.trans u⟩
    · rintro ⟨⟨j, b⟩, hj, s, v⟩
      exact (e j b (mem_product.1 hj).1 s).trans v
  · rintro ⟨i, b⟩ hi ⟨j, c⟩ hj x u v
    have p := mem_Icc.1 (mem_product.1 hi).1
    have q := mem_Icc.1 (mem_product.1 hj).1
    have := first_unique (by omega) (by omega) u.1.1 v.1.1
    have r := u.1.2
    have s := v.1.2
    simp only at p q r s this
    obtain rfl : i = j := by omega
    cases b <;> cases c <;> simp at r s ⊢ <;> omega

/-- Part (c), by induction on `n`. -/
theorem law (h : FairTosses μ X) (n : ℕ) :
    ∀ k ≤ n, μ.real (ev X {x | ann (2 * n) x = 2 * k}) = a k * a (n - k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simpa using none_ann h n
    rcases hk.lt_or_eq with hk | rfl
    · rw [split h h0 hk]
      have one : ∀ j ∈ Icc 1 k, μ.real (ev X (first (2 * j))) *
          μ.real (ev X {x | ann (2 * (n - j)) x = 2 * (k - j)}) =
          μ.real (ev X (first (2 * j))) * a (k - j) * a (n - k) := fun j hj => by
        have := mem_Icc.1 hj
        rw [ih (n - j) (by omega) (k - j) (by omega), show n - j - (k - j) = n - k by omega,
          mul_assoc]
      have two : ∀ j ∈ Icc 1 (n - k), μ.real (ev X (first (2 * j))) *
          μ.real (ev X {x | ann (2 * (n - j)) x = 2 * k}) =
          μ.real (ev X (first (2 * j))) * a (n - k - j) * a k := fun j hj => by
        have := mem_Icc.1 hj
        rw [ih (n - j) (by omega) k (by omega), show n - j - k = n - k - j by omega]
        ring
      rw [sum_congr rfl one, sum_congr rfl two, ← sum_mul, ← sum_mul, renewal h h0,
        renewal h (by omega)]
      ring
    · simpa using all_ann h k

/-! ## Step 4 -/

/-- Part (d): in ten tosses at least eight belong to one person for `k = 0, 1, 4, 5`. -/
lemma ten (h : FairTosses μ X) :
    μ.real (ev X {x | 8 ≤ ann 10 x ∨ 8 ≤ 10 - ann 10 x}) = 784 / 1024 := by
  rw [cases_sum h ({0, 1, 4, 5} : Finset ℕ) (fun k => {x | ann (2 * 5) x = 2 * k})
    fun _ _ => ann_upto _ _]
  · have e : ∀ k ∈ ({0, 1, 4, 5} : Finset ℕ), μ.real (ev X {x | ann (2 * 5) x = 2 * k}) =
        a k * a (5 - k) := fun k hk => law h 5 k (by simp at hk; omega)
    rw [sum_congr rfl e]
    norm_num [a, Nat.choose]
  · intro x
    obtain ⟨i, hi⟩ := ann_even 5 x
    have := ann_le (2 * 5) x
    simp only [Set.mem_ofPred_eq, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      show (2 * 5) = 10 by rfl] at *
    omega
  · intro i _ j _ x u v
    simp only [Set.mem_ofPred_eq] at u v
    omega

/-- `x.prob.walks.time-ahead.solution`. Here `ann m x` is the number of the first `m` tosses that
belong to Ann, and `first (2j)` the event that the account is `0` after `2j` tosses for the first
time since the start. -/
theorem time_ahead (h : FairTosses μ X) :
    (∀ n : ℕ, 1 ≤ n → μ.real {ω | ann (2 * n) (fun i => X i ω) = 2 * n} = a n) ∧
    (∀ m : ℕ, 1 ≤ m → ∑ j ∈ Icc 1 m, μ.real (ev X (first (2 * j))) * a (m - j) = a m) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ k ≤ n,
      μ.real {ω | ann (2 * n) (fun i => X i ω) = 2 * k} = a k * a (n - k) ∧
      μ.real {ω | ann (2 * n) (fun i => X i ω) = 2 * k} = μ.real (ev X (last n (2 * k)))) ∧
    μ.real {ω | 8 ≤ ann 10 (fun i => X i ω) ∨ 8 ≤ 10 - ann 10 (fun i => X i ω)} = 784 / 1024 ∧
    (3 / 4 : ℝ) < 784 / 1024 :=
  ⟨fun n _ => all_ann h n, fun _ hm => renewal h hm,
    fun n _ k hk => ⟨law h n k hk, (law h n k hk).trans (last_chance h hk).symm⟩, ten h,
    by norm_num⟩

end Arche.Lessons.Next.N12Walks.TimeAhead
