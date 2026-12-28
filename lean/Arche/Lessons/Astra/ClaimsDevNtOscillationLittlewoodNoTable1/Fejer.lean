import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Fejer

open ComplexConjugate

/-- Expand the square and collect pairs of indices by their difference,
as in FourierSeries.Fejer.square, here directly for real frequencies. -/
theorem certificate (N : ℕ) (hN : 1 ≤ N) (α u : ℝ) :
    ((1 / (N : ℝ) * ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * j * α * u)‖ ^ 2 : ℝ) : ℂ)
    = ∑ n ∈ Finset.Ioo (-(N : ℤ)) N,
      (1 - (|n| : ℤ) / (N : ℂ)) * Complex.exp (Complex.I * n * α * u) := by
  let wave (n : ℤ) := Complex.exp (Complex.I * n * α * u)
  let s := Finset.range N ×ˢ Finset.range N
  let d (p : ℕ × ℕ) := (p.1 : ℤ) - p.2
  have maps : ∀ p ∈ s, d p ∈ Finset.Ioo (-(N : ℤ)) N := by
    simp only [s,d,Finset.mem_product,Finset.mem_range,Finset.mem_Ioo]
    intro p hp
    omega
  have count (n : ℤ) : (s.filter fun p => d p = n).card = N - n.natAbs := by
    rw [←Finset.card_range (N - n.natAbs)]
    refine Finset.card_bij' (fun p _ => min p.1 p.2)
      (fun i _ => (i+n.toNat,i+(-n).toNat)) ?_ ?_ ?_ ?_
    all_goals
      simp only [s,d,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Prod.ext_iff]
      intros
      omega
  let z := ∑ j ∈ Finset.range N, Complex.exp (Complex.I * j * α * u)
  have expand : z * conj z = ∑ n ∈ Finset.Ioo (-(N : ℤ)) N, (↑(N-n.natAbs) : ℂ) * wave n := by
    calc
      _ = ∑ p ∈ s, wave (d p) := by
        simp only [s,z,Finset.sum_product,map_sum,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [←Complex.exp_conj,←Complex.exp_add]
        unfold wave d
        congr 1
        simp
        ring
      _ = _ := by
        rw [←Finset.sum_fiberwise_of_maps_to maps]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [←count,←nsmul_eq_mul,←Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj',expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioo] at hn
  have bound : n.natAbs ≤ N := by omega
  have pos : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Nat.cast_sub bound,←Int.natCast_natAbs,Int.cast_natCast,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_natCast]
  unfold wave
  field_simp

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Fejer
