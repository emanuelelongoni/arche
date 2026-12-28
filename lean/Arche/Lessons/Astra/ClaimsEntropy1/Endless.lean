import Mathlib
namespace Arche.Lessons.Astra.ClaimsEntropy1.Endless
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Index j corresponds to group k = j+1. -/
abbrev size (j : ℕ) : ℕ := 2^(2^(j+1) : ℕ)
abbrev Message := Σ j : ℕ, Fin (size j)
def mass (i : Message) : ℝ := 1 / 2^(i.1+1+2^(i.1+1))
def term (i : Message) := mass i * log (1/mass i) / log 2

lemma block (j : ℕ) :
    (∑' i : Fin (size j), mass ⟨j,i⟩) = 1/2/2^j := by
  simp only [mass, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,size,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_succ]
  field_simp

lemma cost (j : ℕ) :
    1 < ∑' i : Fin (size j), term ⟨j,i⟩ := by
  have e (i : Fin (size j)) : term ⟨j,i⟩ =
      mass ⟨j,i⟩ * ((j:ℝ)+1+2^(j+1)) := by
    have z : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    unfold term
    rw [show 1 / mass ⟨j,i⟩ = (2:ℝ)^(j+1+2^(j+1)) by simp [mass], log_pow]
    push_cast
    field_simp
  simp_rw [e]
  rw [tsum_mul_right,block, pow_succ]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem certificate :
    (∀ i, 0 < mass i) ∧ HasSum mass 1 ∧
    (∀ j, 1 < ∑' i : Fin (size j), term ⟨j,i⟩) ∧
    ¬ Summable term ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ∑' i : Fin (size j), term ⟨j,i⟩)
      atTop atTop := by
  have pos (i : Message) : 0 < mass i := by unfold mass; positivity
  have geo : HasSum (fun j : ℕ => ∑' i : Fin (size j), mass ⟨j,i⟩) 1 := by
    simp_rw [block]
    exact hasSum_geometric_two' 1
  have sm (j : ℕ) : Summable (fun i : Fin (size j) => mass ⟨j,i⟩) := (hasSum_fintype _).summable
  have total := (summable_sigma_of_nonneg (fun i => (pos i).le)).mpr ⟨sm,geo.summable⟩
  have nn (i : Message) : 0 ≤ term i := by
    have m : 1 ≤ 1 / mass i := by
      simp only [mass,one_div, inv_inv]
      exact one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (pos i).le (log_nonneg m)) (log_nonneg (by norm_num))
  have div : ¬ Summable (fun j => ∑' i : Fin (size j), term ⟨j,i⟩) := by
    intro outer
    obtain ⟨j,hj⟩ := (outer.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
    exact (cost j).not_ge (le_of_lt hj)
  refine ⟨pos,total.hasSum_iff.mpr ((total.tsum_sigma' sm).trans geo.tsum_eq),cost,
    fun s => div ((summable_sigma_of_nonneg nn).mp s).2,?_⟩
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => zero_le_one.trans (cost j).le)).mp div

end
end Arche.Lessons.Astra.ClaimsEntropy1.Endless
