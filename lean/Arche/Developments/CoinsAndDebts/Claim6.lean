import Arche.Lessons.First.W5Near.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim6

open Filter Topology Finset MeasureTheory ProbabilityTheory
open Arche.Lessons.First.W5Near.Series

/-!
Certificate for the claim `m6` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section "Turned over on purpose".

`ConvergesTo v s` says that the partial sums of `v 0 + v 1 + v 2 + ⋯` go to `s`. So the row `n ≥ 1`
of the text is written `n + 1` with `n ≥ 0`, and the same for the columns.
-/

/-- The staircase: in row `n` the number `1/2^n` stands in the places `k ≤ n`. -/
noncomputable def stair (n k : ℕ) : ℝ := if k ≤ n then 1 / 2 ^ n else 0

/-- `1/2^m + 1/2^(m+1) + ⋯ = 2/2^m`. -/
theorem geometric (m : ℕ) : HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ (n + m)) (2 / 2 ^ m) := by
  have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2 ^ m)
  convert h using 1
  · funext n
    rw [one_div_pow, pow_add]
    field_simp
  · ring

/-- The row `n + 1` holds the number `1/2^(n+1)` in `n + 1` places. -/
theorem row (n : ℕ) :
    HasSum (fun k => stair (n + 1) (k + 1)) (((n : ℝ) + 1) / 2 ^ (n + 1)) := by
  have e : ((n : ℝ) + 1) / 2 ^ (n + 1) = ∑ k ∈ range (n + 1), stair (n + 1) (k + 1) := by
    have h : ∀ k ∈ range (n + 1), stair (n + 1) (k + 1) = 1 / 2 ^ (n + 1) := fun k hk =>
      ite_eq_left (Nat.succ_le_of_lt (mem_range.1 hk))
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right (by simpa using hk)

/-- The column `k + 1` begins in the row `k + 1` and has the sum `1/2^k`. -/
theorem column (k : ℕ) : HasSum (fun n => stair (n + 1) (k + 1)) (1 / 2 ^ k) := by
  have h : ∀ n ∈ range k, stair (n + 1) (k + 1) = 0 := fun n hn =>
    ite_eq_right (by simpa using hn)
  rw [← hasSum_nat_add_iff' k, sum_eq_zero h, sub_zero]
  convert geometric (k + 1) using 1
  · funext n
    rw [stair, ite_eq_left (by omega), add_assoc]
  · rw [pow_succ]
    field_simp

/-- The sum of all `n/2^n` by turning the staircase over: no entry is negative. -/
theorem by_columns : HasSum (fun n : ℕ => ((n : ℝ) + 1) / 2 ^ (n + 1)) 2 := by
  have hc : HasSum (fun k : ℕ => (1 : ℝ) / 2 ^ k) 2 := by simpa using geometric 0
  have h0 : ∀ p : ℕ × ℕ, 0 ≤ stair (p.2 + 1) (p.1 + 1) := fun p => by
    unfold stair
    split_ifs <;> positivity
  -- the whole table is summable, because its columns have a finite total
  have hs : Summable fun p : ℕ × ℕ => stair (p.2 + 1) (p.1 + 1) := by
    refine (summable_prod_of_nonneg h0).2 ⟨fun k => (column k).summable, ?_⟩
    simpa only [(column _).tsum_eq] using hc.summable
  have hS : HasSum (fun p : ℕ × ℕ => stair (p.2 + 1) (p.1 + 1)) 2 := by
    rw [← (hs.hasSum.prod_fiberwise column).unique hc]
    exact hs.hasSum
  have hS' : HasSum (fun p : ℕ × ℕ => stair (p.1 + 1) (p.2 + 1)) 2 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.1 (by simpa [Function.comp_def] using hS)
  exact hS'.prod_fiberwise row

/-- Independent throws `X 0, X 1, …` of a fair coin; `true` stands for heads. -/
structure FairThrows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Bool) :
    Prop where
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X P
  fair : ∀ i b, P {ω | X i ω = b} = 1 / 2

/-- Each prescribed result of the first `m` throws has the chance `1/2^m`. -/
theorem pattern {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
    (h : FairThrows P X) (f : ℕ → Bool) (m : ℕ) :
    P {ω | ∀ i < m, X i ω = f i} = 1 / 2 ^ m := by
  have e : {ω | ∀ i < m, X i ω = f i} = ⋂ i ∈ range m, X i ⁻¹' {f i} := by
    ext ω
    simp
  rw [e, h.independent.measure_inter_preimage_eq_mul (range m) fun i _ => measurableSet_singleton _]
  have : ∀ i ∈ range m, P (X i ⁻¹' {f i}) = 1 / 2 := fun i _ => h.fair i (f i)
  rw [prod_congr rfl this, prod_const, card_range]
  simp [ENNReal.inv_pow]

/-- A fair coin can be thrown endlessly often: such throws exist. -/
theorem throws_exist :
    ∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure P ∧ FairThrows P X := by
  let μ : Measure Bool :=
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  have hμ : ∀ b, μ {b} = 1 / 2 := fun b => by
    cases b <;> simp [μ]
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨Measure.infinitePi fun _ => μ, fun i ω => ω i, inferInstance,
    fun i => measurable_pi_apply i,
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id), fun i b => ?_⟩
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet
  exact this.trans (hμ b)

/-- The claim `m6`. -/
theorem certificate :
    -- the sum of all `n/2^n`, `n ≥ 1`, is `2`
    ConvergesTo (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) 2 ∧
    -- in the staircase the row `n` has the sum `n/2^n`
    (∀ n ≥ 1, ConvergesTo (fun k => stair n (k + 1)) (n / 2 ^ n)) ∧
    -- and the column `k` the sum `1/2^(k-1)`
    (∀ k ≥ 1, ConvergesTo (fun n => stair (n + 1) k) (1 / 2 ^ (k - 1))) ∧
    -- the column sums add up to `2` as well
    ConvergesTo (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 1 - 1)) 2 ∧
    -- the sum of all `1/2^n`, `n ≥ 1`, is `1`
    ConvergesTo (fun n : ℕ => (1 : ℝ) / 2 ^ (n + 1)) 1 ∧
    -- for independent throws of a fair coin (throw number `i + 1` is `X i`)
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Bool), FairThrows P X →
      -- the chance of no head in the first `k - 1` throws is `1/2^(k-1)`
      (∀ k ≥ 1, P {ω | ∀ i < k - 1, X i ω = false} = 1 / 2 ^ (k - 1)) ∧
      -- and the chance that the first head comes at the throw `n` is `1/2^n`
      (∀ n ≥ 1, P {ω | (∀ i < n - 1, X i ω = false) ∧ X (n - 1) ω = true} = 1 / 2 ^ n)) ∧
    -- and such throws exist
    (∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure P ∧ FairThrows P X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, throws_exist⟩
  · simpa [ConvergesTo] using by_columns.tendsto_sum_nat
  · rintro (_ | n) hn
    · omega
    · simpa [ConvergesTo] using (row n).tendsto_sum_nat
  · rintro (_ | k) hk
    · omega
    · exact (column k).tendsto_sum_nat
  · exact (by simpa using geometric 0 : HasSum (fun k : ℕ => (1 : ℝ) / 2 ^ k) 2).tendsto_sum_nat
  · exact (by simpa using geometric 1 : HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ (n + 1)) 1).tendsto_sum_nat
  · intro Ω _ P X h
    refine ⟨fun k _ => pattern h (fun _ => false) (k - 1), ?_⟩
    rintro (_ | n) hn
    · omega
    · rw [← pattern h (fun i => decide (i = n)) (n + 1)]
      congr 1
      ext ω
      simp only [Nat.add_sub_cancel, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨h1, h2⟩ i (hi | rfl)
        · simpa [hi.ne] using h1 i hi
        · simpa using h2
      · intro h1
        exact ⟨fun i hi => by simpa [hi.ne] using h1 i (.inl hi), by simpa using h1 n (.inr rfl)⟩

end Arche.Developments.CoinsAndDebts.Claim6
