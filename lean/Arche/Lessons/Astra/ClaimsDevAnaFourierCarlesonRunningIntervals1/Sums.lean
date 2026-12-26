import Arche.Lessons.FourierSeries.Heat

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Sums
open Arche.Lessons.FourierSeries Bessel Fejer MeasureTheory Filter Topology
noncomputable section

def S (N : ℕ) (f : F) := poly (band N) (a f)
def P (f : F) (x : T) := ∑' i : ℤ, if 0 ≤ i then a f i * e i x else 0

lemma coeff (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    a (poly s c) n = if n ∈ s then c n else 0 := by
  rw [← coord]
  simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right, orth]
  simp

lemma shift (f : F) (n k : ℤ) : a (e k * f) (n+k) = a f n := by
  simp only [a,AddCircle.fourierCoeff,mul_apply,smul_eq_mul,e,
    ← mul_assoc,← AddCircle.fourier_add,show -(n+k)+k = -n by ring]

lemma cut (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (x : T) :
    e (-k) x * P (e k * poly s c) x =
    ∑ i ∈ s, if 0 ≤ i+k then c i * e i x else 0 := by
  unfold P
  rw [← (Equiv.addRight k).tsum_eq]
  simp only [Equiv.coe_addRight,shift,coeff]
  rw [tsum_eq_sum (s := s) (by intro i hi; simp [hi]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left hi]
  split
  · rw [mul_left_comm]
    simp only [e,← AddCircle.fourier_add,show -k+(i+k) = i by ring]
  · simp

theorem projection (s : Finset ℤ) (c : ℤ → ℂ) (N : ℕ) (x : T) :
    P (poly s c) x = (poly (s.filter (fun i => 0 ≤ i)) c) x ∧
    S N (poly s c) x = e (-(N : ℤ)) x * P (e N * poly s c) x -
      e (N+1 : ℤ) x * P (e (-(N+1 : ℤ)) * poly s c) x := by
  constructor
  · unfold P
    rw [tsum_eq_sum (s := s) (by intro i hi; simp [coeff,hi])]
    simp only [poly, sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← poly, coeff, ite_eq_left hi]
    split <;> rfl
  · have hc := cut s c (-((N:ℤ)+1)) x
    rw [neg_neg] at hc
    rw [cut, hc, ← Finset.sum_sub_distrib]
    unfold S
    simp only [poly,sum_apply,smul_apply,smul_eq_mul]
    calc
      _ = ∑ i ∈ band N, if i ∈ s then c i * e i x else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← poly, coeff]; split <;> simp
      _ = ∑ i ∈ s, if i ∈ band N then c i * e i x else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext i
        simp [and_comm]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [band,Finset.mem_Icc]
        split_ifs <;> first | omega | ring

def dirichlet (N : ℕ) : F := ∑ n ∈ band N, e n

lemma expansion (M : ℕ) (h : 0 < M) :
    K M = ∑ i ∈ (band M).filter (fun i => i.natAbs < M),
      (1 - (i.natAbs : ℂ) / M) • e i := by
  rw [K, poly, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold w
  split
  · next hi =>
      rw [Nat.cast_sub hi.le, sub_div, div_self (by exact_mod_cast h.ne' : (M : ℂ) ≠ 0)]
  · next hi => rw [Nat.sub_eq_zero_of_le (le_of_not_gt hi), Nat.cast_zero, zero_div]; ext x; simp

theorem fejer_limit (N : ℕ) :
    TendstoUniformly (fun M x => S N (K M) x) (dirichlet N) atTop ∧
    ∀ M : ℕ, 0 < M → (∫ x, ‖K M x‖ ∂μ) = 1 := by
  constructor
  · apply ContinuousMap.tendsto_iff_tendstoUniformly.mp
    unfold S dirichlet poly
    apply tendsto_finsetSum
    intro i _
    have h : Tendsto (fun M => a (K M) i) atTop (𝓝 1) := by
      apply (Heat.weights i).congr'
      filter_upwards [eventually_gt_atTop i.natAbs] with M hm
      rw [K, coeff, ite_eq_left (show i ∈ band M by simp only [band, Finset.mem_Icc]; omega)]
    simpa using h.smul (tendsto_const_nhds (x := e i))
  · intro M hm
    have h (x : T) : ‖K M x‖ = W M x := by
      rw [square,Complex.norm_real,Real.norm_of_nonneg (by unfold W; positivity)]
    simp_rw [h]
    exact mass hm

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Sums
