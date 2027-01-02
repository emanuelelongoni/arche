import Mathlib
namespace Arche.Lessons.Astra.ClaimsIrrational1.Basel
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- The term at zero vanishes. -/
def term : ℕ →*₀ ℝ where
  toFun n := 1 / (n:ℝ)^2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp [mul_pow, div_eq_mul_inv, mul_comm]

def factor (p : Nat.Primes) : ℚ := (p.val:ℚ)^2 / ((p.val:ℚ)^2 - 1)

theorem product_formula (S : Finset Nat.Primes) (all : ∀ p, p ∈ S)
    (h : Summable fun n : ℕ => 1 / (n:ℝ)^2) :
    (∑' n : ℕ, 1 / (n:ℝ)^2) = ((∏ p ∈ S, factor p : ℚ) : ℝ) := by
  have h' : Summable fun n => ‖term n‖ := h.norm
  change (∑' n, term n) = _
  rw [← EulerProduct.eulerProduct_completely_multiplicative_tprod h',
    tprod_eq_prod (s := S) (fun p hp => (hp (all p)).elim), Rat.cast_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  unfold factor
  push_cast
  change (1 - 1 / (p.val:ℝ)^2)⁻¹ = _
  rw [one_sub_div (pow_ne_zero 2 hp), inv_div]

theorem certificate
    (basel : HasSum (fun n : ℕ => 1 / (n:ℝ)^2) (π^2/6))
    (irr : Irrational (π^2)) :
    Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  let : Fintype Nat.Primes := fin.fintype
  have e := basel.tsum_eq.symm.trans
    (product_formula Finset.univ (fun p => Finset.mem_univ p) basel.summable)
  apply irr
  refine ⟨6 * ∏ p : Nat.Primes, factor p, ?_⟩
  rw [Rat.cast_mul, ← e]
  push_cast
  ring

theorem from_known_values : Set.Infinite {p : ℕ | p.Prime} := by
  apply certificate hasSum_zeta_two
  have tr : Transcendental ℚ π :=
    fun h => Real.transcendental_pi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  exact (tr.pow (by decide : 0 < 2)).irrational

end
end Arche.Lessons.Astra.ClaimsIrrational1.Basel
