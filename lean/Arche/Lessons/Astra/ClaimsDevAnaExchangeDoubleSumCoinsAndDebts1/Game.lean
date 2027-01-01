import Arche.Developments.CoinsAndDebts.Claim5
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeDoubleSumCoinsAndDebts1.Game

open Finset Arche.Developments.CoinsAndDebts.Claim5
open Arche.Lessons.First.W5Near.Series

/-- Index n denotes row n+1 and k denotes column k+1. -/
noncomputable def entry (h : ℝ) (n k : ℕ) := if k ≤ n then h * (1-h)^n else 0

lemma row (h : ℝ) (n : ℕ) :
    HasSum (entry h n) (((n:ℝ)+1) * h * (1-h)^n) := by
  have he : ∑ k ∈ range (n+1), entry h n k = ((n:ℝ)+1) * h * (1-h)^n := by
    calc
      _ = ∑ _k ∈ range (n+1), h * (1-h)^n := sum_congr rfl fun k hk =>
        ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))
      _ = _ := by simp [mul_assoc]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun k hk =>
    ite_eq_right (by simp at hk; omega)

theorem certificate :
    (∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ n, HasSum (entry h n) (((n:ℝ)+1) * h * (1-h)^n)) ∧
      (∀ k, HasSum (fun n => entry h n k) ((1-h)^k)) ∧
      ConvergesTo (fun n : ℕ => ((n:ℝ)+1) * h * (1-h)^n) (1/h) ∧
      HasSum (fun k : ℕ => (1-h)^k) (1/h)) ∧
    ∀ n k, entry 1 n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  constructor
  · intro h hp hu
    have hg : HasSum (fun k : ℕ => (1-h)^k) (1/h) := by
      simpa [one_div] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hu) (by linarith)
    have col (k : ℕ) : HasSum (fun n => entry h n k) ((1-h)^k) := by
      apply (hasSum_nat_add_iff' k).mp
      have z : ∑ i ∈ range k, entry h i k = 0 :=
        sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
      rw [z,sub_zero]
      have ht := hg.mul_right (h * (1-h)^k)
      rw [show 1/h * (h * (1-h)^k) = (1-h)^k by field_simp] at ht
      convert ht using 1
      funext n
      rw [entry,ite_eq_left (Nat.le_add_left _ _),pow_add]
      ring
    refine ⟨row h,col,?_,hg⟩
    have nn (n k) : 0 ≤ entry h n k := by
      have : 0 ≤ 1-h := by linarith
      unfold entry
      split <;> positivity
    obtain ⟨r,hr,ht⟩ := (Arche.Developments.CoinsAndDebts.Claim5.certificate.{0}.2.1
      _ nn (1/h)).mpr ⟨_,fun k => (col k).tendsto_sum_nat,hg.tendsto_sum_nat⟩
    have eq : r = fun n : ℕ => ((n:ℝ)+1) * h * (1-h)^n :=
      funext fun n => tendsto_nhds_unique (hr n) (row h n).tendsto_sum_nat
    exact eq ▸ ht
  · rintro (_|n) k <;> simp [entry]
end Arche.Lessons.Astra.ClaimsDevAnaExchangeDoubleSumCoinsAndDebts1.Game
