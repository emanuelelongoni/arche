import Arche.Lessons.SecondProofs.Rearrangement
import Arche.Lessons.SecondProofs.SignedHarmonic
import Mathlib.Analysis.PSeries

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim5

open Filter Finset Topology
open Arche.Lessons.SecondProofs.SignedHarmonic (a a_even a_odd)
open Arche.Lessons.SecondProofs.Rearrangement (Pos Below d pick s I J)

/-!
Certificate for the claim `m5` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "Any amount you like".

`a n = (-1)^n / (n+1)` is the term number `n` of `1 - 1/2 + 1/3 - ...`, counted from zero. So the
positive terms `1, 1/3, 1/5, ...` have the numbers `0, 2, 4, ...`, and the negative ones the numbers
`1, 3, 5, ...`. The general facts are taken from the certificate of `ana.second-proofs.rearrangement`.
-/

/-- The rule, for the order in which the term number `σ n` stands at the place `n`. If the sum so far
is at most 2, the next term is the positive one whose place among the positive ones is the number of
positive ones used so far (counted from zero); otherwise the same with the negative ones. -/
def Rule (σ : ℕ → ℕ) : Prop := ∀ n, σ n =
  if ∑ i ∈ range n, a (σ i) ≤ 2 then 2 * #{i ∈ range n | Even (σ i)}
  else 2 * #{i ∈ range n | Odd (σ i)} + 1

/-! ### The supplies -/

lemma supplies (x : ℕ → ℝ) (hc : ∃ S, Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S))
    (hd : ¬ Summable (fun n => |x n|)) :
    Tendsto (fun n => ∑ i ∈ range n with 0 < x i, x i) atTop atTop ∧
      Tendsto (fun n => ∑ i ∈ range n with x i < 0, |x i|) atTop atTop := by
  obtain ⟨h1, h2⟩ := Arche.Lessons.SecondProofs.Rearrangement.parts hc hd
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => le_max_right _ _)] at h1 h2
  constructor
  · refine h1.congr (fun n => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  · refine h2.congr (fun n => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rw [abs_of_neg h, max_eq_left (by linarith)]
    · exact max_eq_right (by linarith)

/-! ### The rule -/

lemma pos_iff (n : ℕ) : Pos a n ↔ Even n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [Pos, a_even, even_two_mul, iff_true]; positivity
  · have : 0 < 1 / (2*(k:ℝ)+2) := by positivity
    simp only [Pos, a_odd, Nat.not_even_two_mul_add_one, iff_false, not_le]; linarith

lemma nth_pos (k : ℕ) : Nat.nth (Pos a) k = 2*k := by
  classical
  have c : Nat.count (Pos a) (2*k) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.count_succ, Nat.count_succ, ih]
      simp [pos_iff]
  have h := Nat.nth_count (p := Pos a) (n := 2*k) ((pos_iff _).mpr (even_two_mul k))
  rwa [c] at h

lemma nth_neg (k : ℕ) : Nat.nth (Arche.Lessons.SecondProofs.Rearrangement.Neg a) k = 2*k+1 := by
  classical
  have c : Nat.count (Arche.Lessons.SecondProofs.Rearrangement.Neg a) (2*k+1) = k := by
    induction k with
    | zero => simp [Nat.count_succ, Arche.Lessons.SecondProofs.Rearrangement.Neg, pos_iff]
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, Nat.count_succ, Nat.count_succ, ih]
      simp [Arche.Lessons.SecondProofs.Rearrangement.Neg, pos_iff, Nat.even_add_one]
  have h := Nat.nth_count (p := Arche.Lessons.SecondProofs.Rearrangement.Neg a) (n := 2*k+1)
    (fun h => Nat.not_even_two_mul_add_one k ((pos_iff _).mp h))
  rwa [c] at h

lemma pick_even (n : ℕ) : d a (Below 2) n ↔ Even (pick a (Below 2) n) := by
  by_cases h : d a (Below 2) n
  · simp only [h, pick, ite_true, nth_pos, even_two_mul]
  · simp only [h, pick, ite_false, nth_neg, Nat.not_even_two_mul_add_one]

/-- The order of the atom's proof follows the rule. -/
lemma rule_pick : Rule (pick a (Below 2)) := by
  intro n
  have hI : I a (Below 2) n = #{i ∈ range n | Even (pick a (Below 2) i)} := by
    rw [Arche.Lessons.SecondProofs.Rearrangement.I_count, Nat.count_eq_card_filter_range]
    congr 1; ext i; simp only [mem_filter, pick_even]
  have hJ : J a (Below 2) n = #{i ∈ range n | Odd (pick a (Below 2) i)} := by
    rw [Arche.Lessons.SecondProofs.Rearrangement.J_count, Nat.count_eq_card_filter_range]
    congr 1; ext i
    simp only [mem_filter, Arche.Lessons.SecondProofs.Rearrangement.e, pick_even, Nat.not_even_iff_odd]
  rw [← hI, ← hJ, Arche.Lessons.SecondProofs.Rearrangement.s_sum]
  by_cases h : d a (Below 2) n
  · rw [ite_eq_left (show s a (Below 2) n ≤ 2 from h), pick, ite_eq_left h, nth_pos]
  · rw [ite_eq_right (show ¬ s a (Below 2) n ≤ 2 from h), pick, ite_eq_right h, nth_neg]

/-- The rule leaves no choice. -/
lemma rule_unique {σ τ : ℕ → ℕ} (hσ : Rule σ) (hτ : Rule τ) : σ = τ := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e1 : ∑ i ∈ range n, a (σ i) = ∑ i ∈ range n, a (τ i) :=
      sum_congr rfl (fun i hi => by rw [ih i (mem_range.mp hi)])
    have e2 : #{i ∈ range n | Even (σ i)} = #{i ∈ range n | Even (τ i)} := by
      congr 1; exact filter_congr (fun i hi => by rw [ih i (mem_range.mp hi)])
    have e3 : #{i ∈ range n | Odd (σ i)} = #{i ∈ range n | Odd (τ i)} := by
      congr 1; exact filter_congr (fun i hi => by rw [ih i (mem_range.mp hi)])
    rw [hσ n, hτ n, e1, e2, e3]

/-- After `n` terms: `i` positive and `j` negative ones, with the sum `x`. -/
def At (σ : ℕ → ℕ) (n i j : ℕ) (x : ℝ) : Prop :=
  #{k ∈ range n | Even (σ k)} = i ∧ #{k ∈ range n | Odd (σ k)} = j ∧ ∑ k ∈ range n, a (σ k) = x

lemma take {σ : ℕ → ℕ} (h : Rule σ) {n i j : ℕ} {x : ℝ} (hA : At σ n i j x) (hx : x ≤ 2) :
    σ n = 2*i ∧ At σ (n+1) (i+1) j (x + 1/(2*(i:ℝ)+1)) := by
  obtain ⟨h1, h2, h3⟩ := hA
  have e : σ n = 2*i := by rw [h n, h3, ite_eq_left hx, h1]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [range_add_one, filter_insert, ite_eq_left (by rw [e]; exact even_two_mul i),
      card_insert_of_notMem (by simp), h1]
  · rw [range_add_one, filter_insert, ite_eq_right (by rw [e]; simp), h2]
  · rw [sum_range_succ, h3, e, a_even]

lemma pay {σ : ℕ → ℕ} (h : Rule σ) {n i j : ℕ} {x : ℝ} (hA : At σ n i j x) (hx : 2 < x) :
    σ n = 2*j+1 ∧ At σ (n+1) i (j+1) (x - 1/(2*(j:ℝ)+2)) := by
  obtain ⟨h1, h2, h3⟩ := hA
  have e : σ n = 2*j+1 := by rw [h n, h3, ite_eq_right (not_le.mpr hx), h2]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [range_add_one, filter_insert, ite_eq_right (by rw [e]; simp), h1]
  · rw [range_add_one, filter_insert, ite_eq_left (by rw [e]; exact odd_two_mul_add_one j),
      card_insert_of_notMem (by simp), h2]
  · rw [sum_range_succ, h3, e, a_odd]; ring

/-- Eight positive terms, one negative one, and then a positive one again. -/
lemma start {σ : ℕ → ℕ} (h : Rule σ) :
    (∀ n < 8, σ n = 2*n) ∧ σ 8 = 1 ∧ σ 9 = 16 := by
  have t0 : At σ 0 0 0 0 := by simp [At]
  have t1 := take h t0 (by norm_num)
  have t2 := take h t1.2 (by norm_num)
  have t3 := take h t2.2 (by norm_num)
  have t4 := take h t3.2 (by norm_num)
  have t5 := take h t4.2 (by norm_num)
  have t6 := take h t5.2 (by norm_num)
  have t7 := take h t6.2 (by norm_num)
  have t8 := take h t7.2 (by norm_num)
  have t9 := pay h t8.2 (by norm_num)
  have t10 := take h t9.2 (by norm_num)
  refine ⟨fun n hn => ?_, t9.1, t10.1⟩
  interval_cases n
  exacts [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1, t7.1, t8.1]

/-- The sum `1 - 1/2 + 1/3 - ...` has a value. -/
lemma converges : ∃ S, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 S) := by
  have anti : Antitone (fun n : ℕ => 1 / ((n:ℝ)+1)) := fun m n h =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨s, hs⟩ := anti.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨s, hs.congr (fun n => sum_congr rfl (fun i _ => by rw [a, mul_one_div]))⟩

/-- The sizes `1, 1/2, 1/3, ...` have no value. -/
lemma sizes : ¬ Summable (fun n => |a n|) := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (h.congr (fun n => ?_)))
  rw [a, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
  push_cast; rfl

/-- The order of the rule uses every term once and leads to 2. -/
lemma leads {σ : ℕ → ℕ} (h : Rule σ) :
    Function.Bijective σ ∧ Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 2) := by
  rw [rule_unique h rule_pick]
  obtain ⟨hp, hn, hA, hB⟩ := Arche.Lessons.SecondProofs.Rearrangement.step1 converges sizes
  have inf := Arche.Lessons.SecondProofs.Rearrangement.step2 hA hB 2
  let τ := Arche.Lessons.SecondProofs.Rearrangement.perm hp hn
    (Arche.Lessons.SecondProofs.Rearrangement.often inf.1)
    (Arche.Lessons.SecondProofs.Rearrangement.often inf.2)
  have bij : Function.Bijective (pick a (Below 2)) := τ.bijective
  refine ⟨bij, ?_⟩
  have zero : Tendsto a atTop (𝓝 0) := by
    obtain ⟨S, hS⟩ := converges
    have := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
    rw [sub_self] at this
    exact this.congr (fun n => by simp [sum_range_succ])
  have small : Tendsto (fun n => a (pick a (Below 2) n)) atTop (𝓝 0) := by
    have := bij.injective.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    exact zero.comp this
  exact (Arche.Lessons.SecondProofs.Rearrangement.step3 small inf hp hn).congr
    (fun n => (Arche.Lessons.SecondProofs.Rearrangement.s_sum n).symm)

/-- The claim `m5`. -/
theorem certificate :
    -- both supplies pass every bound
    (∀ x : ℕ → ℝ, (∃ S, Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) →
      ¬ Summable (fun n => |x n|) →
      Tendsto (fun n => ∑ i ∈ range n with 0 < x i, x i) atTop atTop ∧
      Tendsto (fun n => ∑ i ∈ range n with x i < 0, |x i|) atTop atTop) ∧
    -- the terms of the example
    (∀ k : ℕ, a (2*k) = 1 / (2*(k:ℝ)+1) ∧ a (2*k+1) = -(1 / (2*(k:ℝ)+2))) ∧
    -- the rule describes exactly one order; it takes every term exactly once, leads to 2, and
    -- begins with eight positive terms, one negative one and then a positive one
    (∃! σ : ℕ → ℕ, Rule σ) ∧
    (∀ σ : ℕ → ℕ, Rule σ → Function.Bijective σ ∧
      Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 2) ∧
      (∀ n < 8, σ n = 2*n) ∧ σ 8 = 1 ∧ σ 9 = 16) ∧
    -- a sum that has a value: one value in all orders, or every number in some order, never both
    ∀ (x : ℕ → ℝ) (S : ℝ), Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S) →
      ((∀ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S)) ∨
        ∀ t : ℝ, ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 t)) ∧
      ¬ ((∀ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S)) ∧
        ∀ t : ℝ, ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 t)) := by
  refine ⟨supplies, fun k => ⟨a_even k, a_odd k⟩,
    ⟨_, rule_pick, fun τ hτ => rule_unique hτ rule_pick⟩,
    fun σ h => ⟨(leads h).1, (leads h).2, start h⟩, fun x S hS => ⟨?_, ?_⟩⟩
  · by_cases h : Summable (fun n => |x n|)
    · refine Or.inl (fun σ => ?_)
      have hx := h.of_abs.hasSum
      rw [tendsto_nhds_unique hS hx.tendsto_sum_nat]
      exact (σ.hasSum_iff.mpr hx).tendsto_sum_nat
    · exact Or.inr (Arche.Lessons.SecondProofs.Rearrangement.rearrangement x ⟨S, hS⟩ h).1
  · rintro ⟨h1, h2⟩
    obtain ⟨σ, hσ⟩ := h2 (S+1)
    have := tendsto_nhds_unique (h1 σ) hσ
    linarith

end Arche.Developments.TheHeadStart.Claim5
