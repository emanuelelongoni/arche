import Arche.Lessons.Next.N12Fair.SharedE

/-!
# Fair means that no system wins

The rounds are numbered from `0`: the stake `S t` of the round `t + 1` is a function of the first `t`
observations, and the gain of this round is `S t * (M (t + 1) - M t)`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.NoSystem
open Finset Arche.Lessons.FiniteChance SharedE
open Martingale (cell Fair gain Stops)
open scoped Classical

variable {Ω : Type} [Fintype Ω] {V : Type*} {P : Space.Law Ω} {X : ℕ → Ω → V} {M : ℕ → Ω → ℝ}
  {n : ℕ}

/-- (b): the total gain has the mean `0` for all stakes that use only the past. -/
def NoStakesWin (P : Space.Law Ω) (X : ℕ → Ω → V) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∀ S : ℕ → Ω → ℝ, (∀ t < n, Known X t (S t)) →
    Space.E P (fun x => ∑ t ∈ range n, S t x * (M (t + 1) x - M t x)) = 0

/-- (c): `E(M_τ) = E(M_0)` for every stopping time `τ ≤ n`. -/
def NoRuleWins (P : Space.Law Ω) (X : ℕ → Ω → V) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∀ τ : Ω → ℕ, (∀ x, τ x ≤ n) → (∀ t ≤ n, Known X t fun x => τ x ≤ t) →
    Space.E P (fun x => M (τ x) x) = Space.E P (M 0)

/-- Step 1. In each round the stake is constant on the cells, and the mean gain on a cell is `0`. -/
lemma no_stakes (h : IsMartingale P X M n) : NoStakesWin P X M n := by
  intro S hS
  rw [Space.sums]
  refine sum_eq_zero fun t ht => ?_
  have ht := mem_range.1 ht
  rw [← add_cells (hS t ht) (gain P (past X) M h.fair ht)]
  exact sum_congr rfl fun x _ => by ring

/-- Step 2. Stake `1` as long as `τ ≥ t`. -/
lemma no_rule (h : NoStakesWin P X M n) : NoRuleWins P X M n := by
  intro τ hb hτ
  have g := h (fun t x => if t + 1 ≤ τ x then 1 else 0) fun t ht x y e => by
    -- `τ ≥ t + 1` means that `τ ≤ t` does not hold
    have k : (τ x ≤ t) = (τ y ≤ t) := hτ t ht.le x y e
    have k' : t + 1 ≤ τ x ↔ t + 1 ≤ τ y := by
      rw [Nat.succ_le_iff, Nat.succ_le_iff, ← not_le, ← not_le, k]
    simp only [k']
  have total (x : Ω) : ∑ t ∈ range n, (if t + 1 ≤ τ x then (1 : ℝ) else 0) * (M (t + 1) x - M t x) =
      1 * M (τ x) x + -1 * M 0 x := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, show (range n).filter (fun t => t + 1 ≤ τ x) = range (τ x) by
      ext t; have := hb x; simp only [mem_filter, mem_range]; omega,
      sum_range_sub fun t => M t x]
    ring
  simp only [total] at g
  rw [Space.linear] at g
  linarith

/-- Step 3. Compare the rule "stop at `t` on the cell `A`, and at `t + 1` elsewhere" with the
constant time `t + 1`. -/
lemma each_round (h : NoRuleWins P X M n) : Fair P (past X) M n := by
  intro t ht A
  have const := h (fun _ => t + 1) (fun _ => ht) fun _ _ _ _ _ => rfl
  have rule := h (fun x => if past X t x = A then t else t + 1)
    (fun x => by split <;> omega) fun s _ x y e => by
      rcases lt_trichotomy s t with l | rfl | l
      · have no (z : Ω) : ¬ (if past X t z = A then t else t + 1) ≤ s := by split <;> omega
        simp only [no]
      · simp only [e]
      · have yes (z : Ω) : (if past X t z = A then t else t + 1) ≤ s := by split <;> omega
        simp only [yes]
  -- the two variables differ only on `A`
  have diff := rule.trans const.symm
  rw [Space.E, Space.E, ← sub_eq_zero, ← sum_sub_distrib] at diff
  have only (x : Ω) : M (if past X t x = A then t else t + 1) x * P.w x - M (t + 1) x * P.w x =
      if past X t x = A then P.w x * M t x - P.w x * M (t + 1) x else 0 := by
    split <;> ring
  simp only [only] at diff
  rw [← sum_filter, sum_sub_distrib] at diff
  exact (sub_eq_zero.1 diff).symm

/-- `prob.martingales.no-system.proof`. For variables `M 0, …, M n`, where `M t` is a function of the
first `t` observations, on any finite probability space. -/
theorem no_system (P : Space.Law Ω) (X : ℕ → Ω → V) (M : ℕ → Ω → ℝ) (n : ℕ)
    (hM : ∀ t ≤ n, Known X t (M t)) :
    [IsMartingale P X M n, NoStakesWin P X M n, NoRuleWins P X M n].TFAE := by
  tfae_have 1 → 2 := no_stakes
  tfae_have 2 → 3 := no_rule
  tfae_have 3 → 1 := fun h => ⟨hM, each_round h⟩
  tfae_finish

end Arche.Lessons.Next.N12Fair.NoSystem
