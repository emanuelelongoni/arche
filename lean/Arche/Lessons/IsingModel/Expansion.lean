import Arche.Lessons.IsingModel.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
`prob.ising.expansion.proof`: multiply out and average the signs.
A pair is a set with two elements, and `F` runs through the sets of pairs.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Expansion
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All pairs of different points. -/
def pairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) := univ.powersetCard 2

@[simp] lemma mem_pairs {e : Finset V} : e ∈ pairs V ↔ e.card = 2 := by simp [pairs]

/-- The points that lie in an odd number of pairs of `F`. -/
def odd (F : Finset (Finset V)) : Finset V := univ.filter fun x => Odd (#{e ∈ F | x ∈ e})

@[simp] lemma mem_odd {F : Finset (Finset V)} {x : V} :
    x ∈ odd F ↔ Odd (#{e ∈ F | x ∈ e}) := by simp [odd]

/-- Products of spins multiply like sets under the symmetric difference. -/
lemma mon_mul (σ : V → Bool) (A B : Finset V) : mon σ A * mon σ B = mon σ (symmDiff A B) := by
  have ind (C : Finset V) : mon σ C = ∏ x, if x ∈ C then sp (σ x) else 1 := by
    simp [mon, prod_ite_mem]
  rw [ind, ind, ind, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [mem_symmDiff, a, b]

/-- In the product over `F` the spin at `x` occurs as often as `x` lies in pairs of `F`. -/
lemma prod_mon (σ : V → Bool) (F : Finset (Finset V)) : ∏ e ∈ F, mon σ e = mon σ (odd F) := by
  have ind (C : Finset V) : mon σ C = ∏ x, if x ∈ C then sp (σ x) else 1 := by
    simp [mon, prod_ite_mem]
  rw [ind, prod_congr rfl fun e _ => ind e, prod_comm]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp only [mem_odd]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [hk, pow_succ, pow_mul, pow_two, sp_mul_self, one_pow, one_mul]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    rw [hk, ← two_mul, pow_mul, pow_two, sp_mul_self, one_pow]

/-- For a sign `ε` the exponential is linear in `ε`. -/
lemma exp_sign (J ε : ℝ) (h : ε = 1 ∨ ε = -1) :
    Real.exp (J * ε) = Real.cosh J * (1 + Real.tanh J * ε) := by
  have c := (Real.cosh_pos J).ne'
  rw [mul_add, mul_one, ← mul_assoc, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ c]
  rcases h with rfl | rfl
  · simp [Real.cosh_add_sinh]
  · simp [← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Step 1: one factor for each pair, multiplied out. -/
lemma step1 (J : Finset V → ℝ) (only : ∀ A, A.card ≠ 2 → J A = 0) (σ : V → Bool) :
    weight J σ = (∏ e ∈ pairs V, Real.cosh (J e)) *
      ∑ F ∈ (pairs V).powerset, (∏ e ∈ F, Real.tanh (J e)) * mon σ (odd F) := by
  have energy : ∑ A with A.Nonempty, J A * mon σ A = ∑ e ∈ pairs V, J e * mon σ e := by
    symm
    refine sum_subset ?_ ?_
    · intro e he
      rw [mem_pairs] at he
      simp [← card_pos, he]
    · intro A _ hA
      rw [only A (by simpa using hA), zero_mul]
  rw [weight, energy, Real.exp_sum, prod_congr rfl fun e _ => exp_sign (J e) _ (mon_eq σ e),
    prod_mul_distrib, prod_one_add]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  rw [prod_mul_distrib, prod_mon]

/-- The sum of a product of spins over all configurations. -/
lemma sum_mon (B : Finset V) : ∑ σ : V → Bool, mon σ B = if B = ∅ then 2 ^ Fintype.card V else 0 := by
  have ind (σ : V → Bool) : mon σ B = ∏ x, if x ∈ B then sp (σ x) else 1 := by
    simp [mon, prod_ite_mem]
  rw [sum_congr rfl fun σ _ => ind σ,
    ← Fintype.prod_sum (fun (x : V) (b : Bool) => if x ∈ B then sp b else 1)]
  split_ifs with h
  · subst h; norm_num
  · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp h
    exact prod_eq_zero (mem_univ x) (by simp [hx])

lemma sum_mon_mul (A B : Finset V) :
    ∑ σ : V → Bool, mon σ A * mon σ B = if A = B then 2 ^ Fintype.card V else 0 := by
  simp_rw [mon_mul, sum_mon]
  simp [← bot_eq_empty, symmDiff_eq_bot]

/-- `prob.ising.expansion.proof`. For an interaction that is zero except on pairs: the first
formula, the positive denominator and the quotient. -/
theorem certificate (J : Finset V → ℝ) (only : ∀ A, A.card ≠ 2 → J A = 0) (A : Finset V) :
    (∑ σ, mon σ A * weight J σ =
      2 ^ Fintype.card V * (∏ e ∈ pairs V, Real.cosh (J e)) *
        ∑ F ∈ (pairs V).powerset with odd F = A, ∏ e ∈ F, Real.tanh (J e)) ∧
    (0 < ∑ F ∈ (pairs V).powerset with odd F = ∅, ∏ e ∈ F, Real.tanh (J e)) ∧
    avg J (fun σ => mon σ A) =
      (∑ F ∈ (pairs V).powerset with odd F = A, ∏ e ∈ F, Real.tanh (J e)) /
        ∑ F ∈ (pairs V).powerset with odd F = ∅, ∏ e ∈ F, Real.tanh (J e) := by
  -- Step 2: only the sets with the odd points `A` remain.
  have first (A : Finset V) : ∑ σ, mon σ A * weight J σ =
      2 ^ Fintype.card V * (∏ e ∈ pairs V, Real.cosh (J e)) *
        ∑ F ∈ (pairs V).powerset with odd F = A, ∏ e ∈ F, Real.tanh (J e) := by
    calc ∑ σ, mon σ A * weight J σ
        = ∑ σ, ∑ F ∈ (pairs V).powerset, (∏ e ∈ pairs V, Real.cosh (J e)) *
            (∏ e ∈ F, Real.tanh (J e)) * (mon σ A * mon σ (odd F)) := by
          refine sum_congr rfl fun σ _ => ?_
          rw [step1 J only, mul_sum, mul_sum]
          exact sum_congr rfl fun F _ => by ring
      _ = ∑ F ∈ (pairs V).powerset, (∏ e ∈ pairs V, Real.cosh (J e)) *
            (∏ e ∈ F, Real.tanh (J e)) * (if odd F = A then 2 ^ Fintype.card V else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun F _ => ?_
          rw [← mul_sum, sum_mon_mul]
          simp only [eq_comm]
      _ = _ := by
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun F _ => ?_
          split_ifs <;> ring
  have cpos : 0 < 2 ^ Fintype.card V * ∏ e ∈ pairs V, Real.cosh (J e) :=
    mul_pos (by positivity) (prod_pos fun e _ => Real.cosh_pos _)
  have z : part J = 2 ^ Fintype.card V * (∏ e ∈ pairs V, Real.cosh (J e)) *
        ∑ F ∈ (pairs V).powerset with odd F = ∅, ∏ e ∈ F, Real.tanh (J e) := by
    rw [← first ∅]; simp [part]
  have den : 0 < ∑ F ∈ (pairs V).powerset with odd F = ∅, ∏ e ∈ F, Real.tanh (J e) :=
    (mul_pos_iff_of_pos_left cpos).mp (z ▸ part_pos J)
  refine ⟨first A, den, ?_⟩
  rw [avg, first A, z, mul_div_mul_left _ _ cpos.ne']

omit [Fintype V] in
/-- An Ising model without fields is zero except on pairs. -/
lemma ising_only (K : V → V → ℝ) (A : Finset V) (h : A.card ≠ 2) : ising K (fun _ => 0) A = 0 := by
  simp [ising, h]

end Arche.Lessons.IsingModel.Expansion
