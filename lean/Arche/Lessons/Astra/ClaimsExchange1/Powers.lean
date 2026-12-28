import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The same nonnegative table, sorted by bases, exponents, then primitive roots. -/
namespace Arche.Lessons.Astra.ClaimsExchange1.Powers
open Filter Topology Finset

private noncomputable def piece (p : ℕ × ℕ) : ℝ := 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)

private theorem geometric (m : ℝ) (hm : 1 < m) (s : ℕ) :
    HasSum (fun k : ℕ => 1 / m ^ (k + s)) ((1 / m) ^ s * (1 - 1 / m)⁻¹) := by
  have hp : 0 < m := by linarith
  have h : |1 / m| < 1 := by rw [abs_of_pos (by positivity), div_lt_one hp]; exact hm
  convert (hasSum_geometric_of_abs_lt_one h).mul_left ((1 / m) ^ s) using 1
  funext k
  rw [← pow_add, add_comm s, one_div_pow]

private theorem table : HasSum piece 1 := by
  let r (m : ℕ) : ℝ := 1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)
  have row (m : ℕ) : HasSum (fun k => piece (m,k)) (r m) := by
    have hm : 1 < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have key : 1 - 1 / ((m : ℝ) + 2) = (m + 1) / (m + 2) := by field_simp; ring
    convert geometric _ hm 2 using 1
    dsimp [r]
    rw [key]
    field_simp
    ring
  have total : HasSum r 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (f := r) (fun m => sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))) 1).mpr
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      dsimp [r]
      push_cast
      ring
  have ht : Summable piece := by
    apply (summable_prod_of_nonneg (f := piece) (fun p => by unfold piece; positivity)).mpr
    refine ⟨fun m => (row m).summable, ?_⟩
    convert total.summable using 1
    exact funext fun m => (row m).tsum_eq
  rw [← (ht.hasSum.prod_fiberwise row).unique total]
  exact ht.hasSum

/-- Both indices begin at two. Each inner sum exists, and their sum by exponents is one. -/
theorem stick_of_powers :
    (∀ k : ℕ, Summable (fun m : ℕ => 1 / ((m : ℝ) + 2) ^ (k + 2))) ∧
    HasSum (fun k : ℕ => ∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ (k + 2)) 1 := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr table
  exact ⟨h.summable.prod_factor, h.prod_fiberwise (fun k => (h.summable.prod_factor k).hasSum)⟩
