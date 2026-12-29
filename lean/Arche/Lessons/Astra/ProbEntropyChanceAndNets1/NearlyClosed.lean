import Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Families
import Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Parameters

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets1.NearlyClosed

open Filter Finset Families Layers Slice Parameters
open scoped Topology

noncomputable section

def F (n : ℕ) : Finset (Finset (Fin n)) := whole n (a n) (b n)

private lemma bad_error_tends : Tendsto (fun n => 4 * delta n + 2 * tailBound n) atTop (𝓝 0) := by
  simpa using (delta_tends.const_mul 4).add (tail_tends.const_mul 2)

private lemma share_error_tends : Tendsto (fun n : ℕ => tailBound n + (delta n + 1 / n)) atTop (𝓝 0) := by
  simpa using tail_tends.add (delta_tends.add inverse_tends)

theorem eventual_witness {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∃ A ∈ F n, A.Nonempty) ∧
      (1 - ε) * ((F n).card : ℝ) ^ 2 ≤ ((goodPairs (F n)).card : ℝ) ∧
      ∀ i : Fin n, share (F n) i < 1 / 2 ∧ |share (F n) i - psi| < ε := by
  have badSmall := (tendsto_order.1 bad_error_tends).2 ε hε
  have close := (tendsto_order.1 share_error_tends).2 (min ε (1 / 2 - psi))
    (lt_min hε (by linarith [psi_bounds.2]))
  have grow := growth_tends.eventually_ge_atTop (2 : ℝ)
  filter_upwards [sizes_eventually, union_margin_eventually, chebyshev_decay, grow,
    badSmall, close, eventually_ge_atTop 1] with n sizes margin decay grow badSmall close hn
  obtain ⟨ha, hab, hs⟩ := sizes
  have aLe : a n ≤ n := by omega
  have tpos : 0 < growth n - 1 := by linarith
  have Fpos : 0 < ((F n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (whole_nonempty (b := b n) aLe)
  have tail : ((large n (b n)).card : ℝ) / (F n).card ≤ tailBound n := by
    have hc : n - b n ≤ a n := by
      exact_mod_cast (show (c n : ℝ) ≤ a n by
        linarith [c_le n, (a_bounds n).1, growth_nonneg n])
    exact (tail_share_le (b := b n) aLe).trans ((large_ratio (b_le n) hc hs).trans (tail_dominates n))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := family_nonempty aLe
    refine ⟨A, mem_union_left _ hA, card_pos.mp ?_⟩
    rw [mem_family.mp hA]
    omega
  · have bound := bad_share_le (b := b n) ha aLe tpos margin
    have small : ((badPairs (F n)).card : ℝ) / ((F n).card : ℝ) ^ 2 < ε := by
      calc
        ((badPairs (F n)).card : ℝ) / ((F n).card : ℝ) ^ 2
            ≤ (n : ℝ) / (growth n - 1) ^ 2 +
              2 * ((large n (b n)).card : ℝ) / (F n).card := bound
        _ ≤ 4 * delta n + 2 * tailBound n := by
          rw [mul_div_assoc]
          linarith
        _ < ε := badSmall
    have bad := (div_lt_iff₀ (sq_pos_of_pos Fpos)).mp small
    have partition : ((goodPairs (F n)).card : ℝ) + ((badPairs (F n)).card : ℝ) =
        ((F n).card : ℝ) ^ 2 := by exact_mod_cast pair_partition (F n)
    linarith
  · intro i
    have err := (share_error (by omega : 1 ≤ a n) aLe hab i).trans tail
    have distance : |share (F n) i - psi| ≤ tailBound n + (delta n + 1 / n) := by
      have triangle := abs_sub_le (share (F n) i) ((a n : ℝ) / n) psi
      exact triangle.trans (add_le_add err (a_error (show 0 < n by omega)))
    have near := distance.trans_lt close
    refine ⟨?_, near.trans_le (min_le_left _ _)⟩
    have lt := near.trans_le (min_le_right _ _)
    linarith [le_abs_self (share (F n) i - psi)]

theorem example_claims :
    phi ^ 2 = psi ∧
    (∀ n i j, share (F n) i = share (F n) j) ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop,
        (∃ A ∈ F n, A.Nonempty) ∧
        (1 - ε) * ((F n).card : ℝ) ^ 2 ≤ ((goodPairs (F n)).card : ℝ) ∧
        ∀ i : Fin n, share (F n) i < 1 / 2 ∧ |share (F n) i - psi| < ε :=
  ⟨phi_sq, fun n i j => shares_equal n (a n) (b n) i j, fun _ => eventual_witness⟩

end

end Arche.Lessons.Astra.ProbEntropyChanceAndNets1.NearlyClosed
