import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Pins

open Polynomial Finset

-- Sum over the regular polygon whose vertices satisfy z^n = p(0).
private lemma polygon {n : ℕ} (hn : 0 < n) (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = n) {a ζ : ℂ} (ha : a^n = p.coeff 0) (hz : IsPrimitiveRoot ζ n) :
    ∑ j ∈ range n, p.eval (a * ζ^j) = (n:ℂ) * (2 * p.coeff 0) := by
  have top : p.coeff n = 1 := hd ▸ hm.coeff_natDegree
  simp_rw [eval_eq_sum_range, hd, sum_range_succ, top, one_mul, mul_pow,
    pow_right_comm ζ _ n, hz.pow_eq_one, one_pow, mul_one, ha]
  rw [sum_add_distrib, sum_comm]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp
    ring
  intro i hi hne
  have hζ : ζ^i ≠ 1 := fun e => (Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero hne) (mem_range.mp hi)) (hz.dvd_of_pow_eq_one i e)
  simp_rw [pow_right_comm ζ _ i, ← mul_assoc, ← mul_sum]
  rw [geom_sum_eq hζ, pow_right_comm ζ i n, hz.pow_eq_one]
  simp

private lemma large {n : ℕ} (hn : 0 < n) (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = n) (hc : ‖p.coeff 0‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ ‖p.eval z‖ := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff 0) hn
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hnorm (j : ℕ) : ‖a*ζ^j‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, mul_pow, pow_right_comm, ha, hζ.pow_eq_one, one_pow, mul_one, hc]
  by_contra! h
  have b := (norm_sum_le (range n) (fun j => p.eval (a*ζ^j))).trans_lt
    (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') (fun j _ => h _ (hnorm j)))
  rw [polygon hn p hm hd ha hζ, norm_mul, norm_mul, hc, Complex.norm_natCast] at b
  norm_num at b

theorem certificate {n : ℕ} (hn : 0 < n) (pin : Fin n → ℂ) (hpin : ∀ i, ‖pin i‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 1 < ∏ i, dist z (pin i) ∧ 2 ≤ ∏ i, dist z (pin i) := by
  let p := ∏ i, (X - C (pin i))
  have hd : p.natDegree = n := by
    unfold p
    rw [natDegree_prod_of_monic univ (fun i => X - C (pin i)) (fun i _ => monic_X_sub_C (pin i))]
    simp
  have val (z : ℂ) : ‖p.eval z‖ = ∏ i, dist z (pin i) := by
    simp [p, eval_prod, norm_prod, dist_eq_norm]
  have hc : ‖p.coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero, val]
    simp [hpin]
  obtain ⟨z,hz,h⟩ := large hn p (monic_prod_X_sub_C pin univ) hd hc
  rw [val] at h
  exact ⟨z,hz,lt_of_lt_of_le (by norm_num) h,h⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Pins
