import Arche.Lessons.Astra.NtProgressions2.Factor
import Arche.Lessons.Astra.NtProgressions2.Arrange
import Arche.Lessons.Astra.NtProgressions2.Supply
import Arche.Lessons.Astra.NtProgressions2.Alternating

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtProgressions2.Witness
noncomputable section

open Filter Finset
open scoped Topology
set_option maxHeartbeats 500000
open Factor Alternating

lemma signs :
    (¬ Summable (fun p => max (a p) 0)) ∧ (¬ Summable (fun p => max (-a p) 0)) := by
  constructor
  · intro h
    apply Supply.supply 1 (.inl rfl)
    apply h.of_nonneg_of_le
    · intro p; split <;> positivity
    intro p
    split
    · next hp => exact (one p hp).2.trans (le_max_left _ _)
    · exact le_max_right _ _
  · intro h
    apply Supply.supply 3 (.inr rfl)
    apply (h.mul_left 2).of_nonneg_of_le
    · intro p; split <;> positivity
    intro p
    split
    · next hp => exact (three p hp).2.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact mul_nonneg (by norm_num) (le_max_right _ _)

def product (e : ℕ ≃ Nat.Primes) (n : ℕ) : ℂ :=
  ∏ i ∈ range n, 1 / (1 - χ (e i) / (e i : ℂ))

lemma exp_sum (e : ℕ ≃ Nat.Primes) (n : ℕ) :
    (Real.exp (∑ i ∈ range n, a (e i)) : ℂ) = product e n := by
  rw [Real.exp_sum, Complex.ofReal_prod,product]
  refine prod_congr rfl fun i _ => ?_
  rw [a,Real.exp_log (pos _),f,v,Alternating.val]
  push_cast
  rw [one_div]

lemma orders :
    (∃ e : ℕ ≃ Nat.Primes, Tendsto (fun n => (product e n).re) atTop atTop ∧
      ¬ Tendsto (product e) atTop (𝓝 (χ.LFunction 1))) ∧
    (∀ c : ℝ, 0 < c → ∃ e : ℕ ≃ Nat.Primes, Tendsto (product e) atTop (𝓝 (c:ℂ))) := by
  obtain ⟨⟨e,he⟩,all⟩ := Arrange.arrange a small signs.1 signs.2
  have t : Tendsto (fun n => (product e n).re) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp he).congr fun n => ?_
    rw [← exp_sum, Complex.ofReal_re]
    rfl
  refine ⟨⟨e,t,fun h => not_tendsto_nhds_of_tendsto_atTop t _ h.re⟩,fun c hc => ?_⟩
  obtain ⟨b,hb⟩ := all (Real.log c)
  have l := hb.rexp
  rw [Real.exp_log hc] at l
  exact ⟨b,(Complex.continuous_ofReal.continuousAt.tendsto.comp l).congr (exp_sum b)⟩

/-- Part (b) of the separately cited nt.progressions.product-in-order. -/
def InOrder := ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 →
  Tendsto (fun n => ∏ p ∈ Nat.primesLE n, 1 / (1 - ψ p / (p:ℂ))) atTop (𝓝 (ψ.LFunction 1))

theorem certificate :
    χ ≠ 1 ∧
    (∃ e : ℕ ≃ Nat.Primes, Tendsto (fun n => (product e n).re) atTop atTop ∧
      ¬ Tendsto (product e) atTop (𝓝 (χ.LFunction 1))) ∧
    (∀ c : ℝ, 0 < c → ∃ e : ℕ ≃ Nat.Primes, Tendsto (product e) atTop (𝓝 (c:ℂ))) ∧
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (-1 : ℂ) ^ i / (2 * i + 1))
      atTop (𝓝 (χ.LFunction 1)) ∧
    (InOrder → Tendsto (fun n => ∏ p ∈ Nat.primesLE n, 1 / (1 - χ p / (p:ℂ)))
      atTop (𝓝 (χ.LFunction 1))) ∧
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : Nat.Primes => ‖-Complex.log (1 - χ p * (p:ℂ)^(-s))‖) ∧
      ∀ e : ℕ ≃ Nat.Primes,
        Tendsto (fun n => ∏ i ∈ range n, (1 - χ (e i) * (e i:ℂ)^(-s))⁻¹)
          atTop (𝓝 (χ.LFunction s)) :=
  ⟨Alternating.ne,orders.1,orders.2,Alternating.limit,fun h => h 4 χ Alternating.ne,
    fun _ hs => Factor.right χ hs⟩


end
end Arche.Lessons.Astra.NtProgressions2.Witness
