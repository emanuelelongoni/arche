import Arche.Lessons.AnalyticPrimes.Dirichlet

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtProgressions2.Supply

open Filter Set Arche.Lessons.AnalyticPrimes.Dirichlet
open scoped Topology

/-- A summable majorant at exponent one would also bound the sums at all
larger exponents, contradicting the logarithmic growth in Dirichlet's theorem. -/
theorem supply (a : ℕ) (ha : a = 1 ∨ a = 3) :
    ¬ Summable (fun p : Nat.Primes => if (p:ℕ) % 4 = a then 1/(p:ℝ) else 0) := by
  intro sm
  have cop : IsCoprime (a : ℤ) ((4 : ℕ) : ℤ) := by
    rcases ha with rfl|rfl
    · exact ⟨1,0,by norm_num⟩
    · exact ⟨-1,1,by norm_num⟩
  have ha4 : a < 4 := by omega
  obtain ⟨conv,⟨C,err⟩,_⟩ := dirichlet 4 a cop
  let S := ∑' p : Nat.Primes, if (p:ℕ) % 4 = a then 1/(p:ℝ) else 0
  have L := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-((Nat.totient 4 : ℝ) * (C + S))))
  have tp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',ht''⟩ := (L.and (tp.and
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1) |>.filter_mono nhdsWithin_le_nhds))).exists
  have hs : 1 < 1 + t := lt_add_of_pos_right _ ht'
  have upper := (conv _ hs).tsum_le_tsum (fun p => by
    simp only [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt ha4]
    split
    · have hp : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_le
      simpa only [Real.rpow_neg_one,one_div] using
        Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hs.le)
    · exact le_rfl) sm
  have lower := (abs_le.mp (err _ hs (by linarith))).1
  rw [add_sub_cancel_left,one_div t,Real.log_inv,one_div,inv_mul_eq_div] at lower
  have pos : 0 < (Nat.totient 4 : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 4)
  have hh : C + S < -Real.log t / (Nat.totient 4 : ℝ) :=
    (lt_div_iff₀ pos).mpr (by linarith)
  unfold S at hh
  linarith

end Arche.Lessons.Astra.NtProgressions2.Supply
