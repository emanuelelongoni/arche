import Arche.Lessons.Next.C4Numeric.Digits
import Arche.Lessons.Next.C4Numeric.ManyRoundings
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Order.Interval.Finset.Nat

/-!
`x.lin.numeric.summation.solution`: adding a long list with rounding.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Summation

open Finset Arche.Lessons.Next.C4Numeric.Digits Arche.Lessons.Next.C4Numeric.Shared
  Arche.Lessons.Next.C4Numeric.ManyRoundings

/-- The indices `k` of the roundings that touch `x i` in the sum of `n` numbers: `k ≥ max i 2`. -/
def touch (n i : ℕ) : Finset ℕ := Icc (max i 2) n

/-- `x i` is touched by `n - i + 1` roundings for `i ≥ 2`, and `x 1` by `n - 1`. -/
theorem card_touch (n : ℕ) :
    #(touch n 1) = n - 1 ∧ ∀ i, 2 ≤ i → i ≤ n → #(touch n i) = n - i + 1 := by
  refine ⟨by simp [touch], fun i h1 h2 => ?_⟩
  rw [touch, max_eq_left h1, Nat.card_Icc]; omega

theorem card_touch_le (n i : ℕ) : #(touch n i) ≤ n - 1 := by
  rw [touch, Nat.card_Icc]; have := le_max_right i 2; omega

section
variable {n : ℕ} {u : ℝ} {x s ε : ℕ → ℝ}

/-- Step 1: `s n = ∑ x i (1 + θ i)`, where `1 + θ i` is the product of the factors `1 + ε k` for
`max i 2 ≤ k ≤ n`. By induction from `s k = (s (k - 1) + x k) (1 + ε k)`. -/
theorem unfold_sum (h1 : s 1 = x 1) (hs : ∀ k, 2 ≤ k → k ≤ n → s k = (s (k - 1) + x k) * (1 + ε k)) :
    ∀ m, 1 ≤ m → m ≤ n → s m = ∑ i ∈ Icc 1 m, x i * ∏ k ∈ touch m i, (1 + ε k) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp [touch, h1]
  | succ m hm ih =>
    intro hmn
    rw [hs (m + 1) (by omega) hmn, Nat.add_sub_cancel, ih (by omega),
      sum_Icc_succ_top (by omega), add_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := (mem_Icc.1 hi).2
      rw [touch, touch, prod_Icc_succ_top (by omega), mul_assoc]
    · rw [touch, max_eq_left (by omega : 2 ≤ m + 1), Icc_self, prod_singleton]

/-- A product of factors `1 + ε k` is a product of roundings. -/
theorem rounds_prod (T : Finset ℕ) (hε : ∀ k ∈ T, |ε k| ≤ u) :
    Rounds u #T (∏ k ∈ T, (1 + ε k)) := by
  induction T using Finset.induction_on with
  | empty => simpa using Rounds.one
  | insert a T ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, mul_comm]
    exact (ih fun k hk => hε k (mem_insert_of_mem hk)).mul (hε a (mem_insert_self _ _))

/-- Step 1, the size of `θ i`: at most `γ` of the number of roundings, and so at most
`γ (n - 1)`, by `lin.numeric.many-roundings`. -/
theorem theta_le (hn : 2 ≤ n) (hu : 0 ≤ u) (hnu : n * u < 1)
    (hε : ∀ k, 2 ≤ k → k ≤ n → |ε k| ≤ u) (i : ℕ) :
    |∏ k ∈ touch n i, (1 + ε k) - 1| ≤ γ u #(touch n i) ∧
      γ u #(touch n i) ≤ γ u (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u < 1 := by nlinarith
  have hlt : ∀ j ≤ n, (j : ℝ) * u < 1 := fun j hj =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hu) hnu
  have hc := card_touch_le n i
  refine ⟨(rounds_prod _ fun k hk => ?_).abs_sub_one_le le_rfl hu hu1 (hlt _ (by omega)),
    γ_mono hu (hlt _ (by omega)) hc⟩
  have := mem_Icc.1 hk
  exact hε k (le_trans (le_max_right i 2) this.1) this.2

/-- Step 2: for positive numbers the error is at most `∑ x i γ (c i)`, where `c i` is the number
of roundings that touch `x i`, and this is at most `γ (n - 1) ∑ x i`. -/
theorem error_le (hn : 2 ≤ n) (hu : 0 ≤ u) (hnu : n * u < 1) (h1 : s 1 = x 1)
    (hs : ∀ k, 2 ≤ k → k ≤ n → s k = (s (k - 1) + x k) * (1 + ε k))
    (hε : ∀ k, 2 ≤ k → k ≤ n → |ε k| ≤ u) (hx : ∀ i ∈ Icc 1 n, 0 < x i) :
    |s n - ∑ i ∈ Icc 1 n, x i| ≤ ∑ i ∈ Icc 1 n, x i * γ u #(touch n i) ∧
      ∑ i ∈ Icc 1 n, x i * γ u #(touch n i) ≤ γ u (n - 1) * ∑ i ∈ Icc 1 n, x i := by
  constructor
  · rw [unfold_sum h1 hs n (by omega) le_rfl, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub_one, abs_mul, abs_of_pos (hx i hi)]
    exact mul_le_mul_of_nonneg_left (theta_le hn hu hnu hε i).1 (hx i hi).le
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (theta_le hn hu hnu hε i).2 (hx i hi).le

/-- Step 2: the bound for `θ i` is largest for the numbers that come first, so among all orders of
the same numbers the bound for the error is smallest for the increasing order. -/
theorem best_order (hu : 0 ≤ u) (hnu : n * u < 1) (hx : MonotoneOn x (Icc 1 n : Finset ℕ))
    (σ : Equiv.Perm ℕ) (hσ : {i | σ i ≠ i} ⊆ (Icc 1 n : Finset ℕ)) :
    AntitoneOn (fun i => γ u #(touch n i)) (Icc 1 n : Finset ℕ) ∧
    ∑ i ∈ Icc 1 n, x i * γ u #(touch n i) ≤ ∑ i ∈ Icc 1 n, x (σ i) * γ u #(touch n i) := by
  have anti : AntitoneOn (fun i => γ u #(touch n i)) (Icc 1 n : Finset ℕ) := by
    intro i _ j _ hij
    refine γ_mono hu (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hu) hnu)
      (card_le_card (Icc_subset_Icc (max_le_max hij le_rfl) le_rfl))
    exact_mod_cast (card_touch_le n i).trans (Nat.sub_le n 1)
  exact ⟨anti, (hx.antivaryOn anti).sum_mul_le_sum_comp_perm_mul hσ⟩
end

/-! ### Step 3: three decimal digits -/

/-- Add the numbers of a list one after the other, rounding each sum by `rd`. -/
def addUp (rd : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => l.foldl (fun s x => rd (s + x)) a

/-- The numbers of `F` from `1000` to `10000` are `1000, 1010, 1020, …`. -/
theorem from_thousand {f : ℝ} (h1 : 1000 ≤ f) (h2 : f ≤ 10000) :
    f ∈ Fl 10 3 ↔ ∃ k : ℕ, f = 10 * k := by
  constructor
  · intro hf
    rcases grid (by norm_num) (by norm_num) 1 hf with h | ⟨k, hk⟩
    · exact ⟨100, by norm_num at h ⊢; linarith⟩
    · have h0 : (0 : ℤ) ≤ k := by
        by_contra hneg
        have : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hneg
        norm_num at hk; linarith
      lift k to ℕ using h0
      exact ⟨k, by rw [hk]; norm_num; ring⟩
  · rintro ⟨k, rfl⟩
    have a : 100 ≤ k := by exact_mod_cast (by linarith : (100 : ℝ) ≤ k)
    have b : k ≤ 1000 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1000)
    rcases eq_or_lt_of_le b with rfl | b
    · exact mem3 100 2 (by norm_num) (by norm_num) (by norm_num)
    · exact mem3 k 1 a b (by norm_num; ring)

/-- The multiples of `0.4` up to `0.4 · 40 = 16` have at most three digits. -/
theorem mem_small (k : ℕ) (hk : k ≤ 40) : (0.4 * k : ℝ) ∈ Fl 10 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact Or.inl (by simp)
  rcases lt_or_ge k 3 with h | h
  · exact mem3 (400 * k) (-3) (by omega) (by omega) (by push_cast; norm_num; ring)
  rcases lt_or_ge k 25 with h' | h'
  · exact mem3 (40 * k) (-2) (by omega) (by omega) (by push_cast; norm_num; ring)
  · exact mem3 (4 * k) (-1) (by omega) (by omega) (by push_cast; norm_num; ring)

section
variable {rd : ℝ → ℝ}

/-- `1000 + 0.4` and `1004` are rounded to `1000`. -/
theorem rd_thousand (h : IsRounding 10 3 rd) {x : ℝ} (h1 : 1000 ≤ x) (h2 : x < 1005) :
    rd x = 1000 :=
  (near3 100 1 (mem3 100 1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by rw [abs_lt]; constructor <;> norm_num <;> linarith) _).1 (h x)

/-- `1016` is rounded to `1020`. -/
theorem rd_1016 (h : IsRounding 10 3 rd) : rd 1016 = 1020 :=
  (near3 102 1 (mem3 102 1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_lt]; norm_num) _).1 (h _)

/-- `1000` first: each `0.4` is rounded away. -/
theorem large_first (h : IsRounding 10 3 rd) (m : ℕ) :
    addUp rd (1000 :: List.replicate m 0.4) = 1000 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [addUp, List.replicate_succ, List.foldl_cons,
      rd_thousand h (by norm_num) (by norm_num)]
    exact ih

/-- The partial sums `0.4, 0.8, …` are exact. -/
theorem small_exact (h : IsRounding 10 3 rd) (m : ℕ) : ∀ k : ℕ, k + m ≤ 40 →
    (List.replicate m (0.4 : ℝ)).foldl (fun s x => rd (s + x)) (0.4 * k) = 0.4 * (k + m : ℕ) := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [List.replicate_succ, List.foldl_cons,
      show (0.4 * k + 0.4 : ℝ) = 0.4 * (k + 1 : ℕ) by push_cast; ring,
      h.fix (mem_small _ (by omega)), ih (k + 1) (by omega)]
    congr 2; omega

theorem small_first (h : IsRounding 10 3 rd) (m : ℕ) (hm : m + 1 ≤ 40) :
    addUp rd (List.replicate (m + 1) 0.4) = 0.4 * (m + 1 : ℕ) ∧
    addUp rd (List.replicate (m + 1) 0.4 ++ [1000]) = rd (0.4 * (m + 1 : ℕ) + 1000) := by
  have e := small_exact h m 1 (by omega)
  rw [Nat.cast_one, mul_one, add_comm 1 m] at e
  refine ⟨by rw [List.replicate_succ, addUp, e], ?_⟩
  rw [List.replicate_succ, List.cons_append, addUp, List.foldl_append, e]
  rfl

/-- Step 3: the results in part (c), and the exact sums. -/
theorem results (h : IsRounding 10 3 rd) :
    addUp rd (1000 :: List.replicate 10 0.4) = 1000 ∧
    addUp rd (List.replicate 10 0.4 ++ [1000]) = 1000 ∧
    addUp rd (1000 :: List.replicate 40 0.4) = 1000 ∧
    addUp rd (List.replicate 40 0.4 ++ [1000]) = 1020 ∧
    (List.replicate 10 (0.4 : ℝ) ++ [1000]).sum = 1004 ∧
    (List.replicate 40 (0.4 : ℝ) ++ [1000]).sum = 1016 := by
  refine ⟨large_first h 10, ?_, large_first h 40, ?_, ?_, ?_⟩
  · rw [(small_first h 9 (by norm_num)).2]
    exact rd_thousand h (by norm_num) (by norm_num)
  · rw [(small_first h 39 (by norm_num)).2,
      show (0.4 * (39 + 1 : ℕ) + 1000 : ℝ) = 1016 by norm_num]
    exact rd_1016 h
  · rw [List.sum_append, List.sum_replicate]; norm_num
  · rw [List.sum_append, List.sum_replicate]; norm_num
end

/-- Certifies `x.lin.numeric.summation.solution`. -/
theorem summation :
    (∀ (n : ℕ) (u : ℝ) (x s ε : ℕ → ℝ), 2 ≤ n → 0 ≤ u → n * u < 1 → s 1 = x 1 →
      (∀ k, 2 ≤ k → k ≤ n → s k = (s (k - 1) + x k) * (1 + ε k)) →
      (∀ k, 2 ≤ k → k ≤ n → |ε k| ≤ u) →
      -- (a)
      (s n = ∑ i ∈ Icc 1 n, x i * ∏ k ∈ touch n i, (1 + ε k)) ∧
      (∀ i, |∏ k ∈ touch n i, (1 + ε k) - 1| ≤ γ u (n - 1)) ∧
      #(touch n 1) = n - 1 ∧ (∀ i, 2 ≤ i → i ≤ n → #(touch n i) = n - i + 1) ∧
      -- (b)
      ((∀ i ∈ Icc 1 n, 0 < x i) →
        |s n - ∑ i ∈ Icc 1 n, x i| ≤ ∑ i ∈ Icc 1 n, x i * γ u #(touch n i) ∧
        |s n - ∑ i ∈ Icc 1 n, x i| / ∑ i ∈ Icc 1 n, x i ≤ γ u (n - 1)) ∧
      (MonotoneOn x (Icc 1 n : Finset ℕ) → ∀ σ : Equiv.Perm ℕ,
        {i | σ i ≠ i} ⊆ (Icc 1 n : Finset ℕ) →
        ∑ i ∈ Icc 1 n, x i * γ u #(touch n i) ≤ ∑ i ∈ Icc 1 n, x (σ i) * γ u #(touch n i))) ∧
    -- (c)
    (∀ rd : ℝ → ℝ, IsRounding 10 3 rd →
      addUp rd (1000 :: List.replicate 10 0.4) = 1000 ∧
      addUp rd (List.replicate 10 0.4 ++ [1000]) = 1000 ∧
      addUp rd (1000 :: List.replicate 40 0.4) = 1000 ∧
      addUp rd (List.replicate 40 0.4 ++ [1000]) = 1020 ∧
      (List.replicate 10 (0.4 : ℝ) ++ [1000]).sum = 1004 ∧
      (List.replicate 40 (0.4 : ℝ) ++ [1000]).sum = 1016) := by
  refine ⟨fun n u x s ε hn hu hnu h1 hs hε => ⟨unfold_sum h1 hs n (by omega) le_rfl,
    fun i => (theta_le hn hu hnu hε i).1.trans (theta_le hn hu hnu hε i).2,
    (card_touch n).1, (card_touch n).2, fun hx => ?_,
    fun hx σ hσ => (best_order hu hnu hx σ hσ).2⟩, fun rd h => results h⟩
  have e := error_le hn hu hnu h1 hs hε hx
  have hpos : 0 < ∑ i ∈ Icc 1 n, x i := sum_pos hx ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  exact ⟨e.1, (div_le_iff₀ hpos).2 (e.1.trans e.2)⟩

end Arche.Lessons.Next.C4Numeric.Summation
