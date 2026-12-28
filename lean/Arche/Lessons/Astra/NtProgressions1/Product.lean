import Mathlib
import TauCeti.Analysis.Normed.Module.Basic

namespace Arche.Lessons.Astra.NtProgressions1.Product

noncomputable section
open Complex Filter Finset Topology
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def first (p : ℕ) : ℂ := if p.Prime then χ p / (p:ℂ) else 0
def z (s : ℝ) (p : ℕ) := ((p:ℝ)^(-s)) • first χ p
def rest (p : ℕ) (s : ℝ) := -log (1-z χ s p) - z χ s p
def part (n : ℕ) (s : ℝ) := ∑ p ∈ range n, z χ s p

lemma uniform {l : ℂ} (h : Tendsto (fun n => ∑ i ∈ range n, first χ i) atTop (𝓝 l)) :
    UniformCauchySeqOn (part χ) atTop (Set.Ici 0) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (ε/2) (half_pos he)
  have bound (m n : ℕ) (hm : N+1 ≤ m) (hmn : m ≤ n) (s : ℝ) (hs : 0 ≤ s) :
      dist (part χ n s) (part χ m s) < ε := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [dist_eq_norm,part,part,sum_range_add,add_sub_cancel_left]
    let w := fun i : ℕ => ((m+i : ℕ) : ℝ)^(-s)
    have hw : Antitone w := by
      intro i j le
      have : 0 < m := by omega
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left le m)
        (neg_nonpos.mpr hs)
    have b (k : ℕ) (_ : k ≤ r) : ‖∑ i ∈ range k, first χ (m+i)‖ ≤ ε/2 := by
      have g := hN (m+k) (by omega) m (by omega)
      rw [dist_eq_norm,sum_range_add,add_sub_cancel_left] at g
      exact g.le
    refine lt_of_le_of_lt (TauCeti.norm_sum_range_smul_le_of_antitoneOn
      (w := w) b (hw.antitoneOn _) (by unfold w; positivity)) ?_
    have e : w 0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ m+0 by omega)) (neg_nonpos.mpr hs)
    exact (mul_le_of_le_one_right (half_pos he).le e).trans_lt (half_lt_self he)
  refine ⟨N+1,fun m hm n hn s hs => ?_⟩
  rcases le_total n m with a|a
  · exact bound n m hn a s hs
  rw [dist_comm]
  exact bound m n hm a s hs

#check UniformCauchySeqOn.cauchySeq
#check UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
#check continuousOn_tsum
#check ContinuousOn.tsum
#check Complex.norm_log_one_add_sub_self_le
#check Complex.exp_log
#check Complex.cpow_add
#check Real.continuousAt_rpow_const_of_ne
#check Complex.ofReal_cpow

end
end Arche.Lessons.Astra.NtProgressions1.Product
