import Arche.Lessons.Astra.AnaEndsTwoEnds3.Spectrum

/-! # The hanging chain, enclosing the first three thread lengths -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Lengths

open Set Filter Topology MeasureTheory Shared Spectrum

def tail (x : ℝ) (n : ℕ) := x^(n+4) / ((n+4).factorial : ℝ)^2

lemma decrease {x : ℝ} (h : x ∈ Icc (0:ℝ) 20) : Antitone (tail x) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  unfold tail
  rw [show i+1+4 = i+4+1 by omega, pow_succ, Nat.factorial_succ]
  push_cast
  rw [mul_pow, div_mul_eq_div_div]
  have hx : x ≤ ((i:ℝ) + 4 + 1)^2 := by nlinarith [h.2,Nat.cast_nonneg (α := ℝ) i]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left hx (pow_nonneg h.1 _))) (sq_nonneg _)

lemma bounds {x : ℝ} (h : x ∈ Icc (0:ℝ) 20) :
    (∑ i ∈ Finset.range 14, term x i) ≤ realB x ∧
    realB x ≤ ∑ i ∈ Finset.range 15, term x i := by
  have e (n : ℕ) : term x (n+4) = (-1)^n * tail x n := by
    unfold term tail
    rw [neg_pow, pow_add (-1 : ℝ)]
    ring
  have t := ((hasSum_nat_add_iff' 4).mpr (realSum x)).tendsto_sum_nat
  simp_rw [e] at t
  have l := Antitone.alternating_series_le_tendsto t (decrease h) 5
  have u := Antitone.tendsto_le_alternating_series t (decrease h) 5
  rw [show 14 = 4+(2*5) by rfl,show 15 = 4+(2*5+1) by rfl, Finset.sum_range_add,
    Finset.sum_range_add (term x) 4 (2*5+1)]
  simp_rw [Nat.add_comm 4,e]
  exact ⟨by linarith only [l],by linarith only [u]⟩

lemma lower {x : ℝ} (h : x ∈ Icc (0:ℝ) 20)
    (b : 0 < ∑ i ∈ Finset.range 14, term x i) : 0 < realB x := b.trans_le (bounds h).1

lemma upper {x : ℝ} (h : x ∈ Icc (0:ℝ) 20)
    (b : (∑ i ∈ Finset.range 15, term x i) < 0) : realB x < 0 := (bounds h).2.trans_lt b

variable {m : ℕ → ℝ} (h : Roots m)
include h

lemma bracket {a b : ℝ} (ha : 0 < a) (ab : a < b)
    (s : (realB a⁻¹ < 0 ∧ 0 < realB b⁻¹) ∨ (realB b⁻¹ < 0 ∧ 0 < realB a⁻¹)) :
    ∃ n, (m n)⁻¹ ∈ Ioo a b := by
  let f (t : ℝ) := realB t⁻¹
  have cf : ContinuousOn f (Icc a b) := by
    have q : Continuous realB :=
      Complex.continuous_re.comp (contB.comp Complex.continuous_ofReal)
    exact q.comp_continuousOn (continuous_id'.continuousOn.inv₀
      (fun x hx ↦ (ha.trans_le hx.1).ne'))
  have z : 0 ∈ f '' Ioo a b :=
    s.elim (fun t ↦ intermediate_value_Ioo ab.le cf t)
      (fun t ↦ intermediate_value_Ioo' ab.le cf t)
  obtain ⟨x,hx,hz⟩ := z
  have hx' : B ↑x⁻¹ = 0 := by
    rw [← coerced, show realB x⁻¹ = 0 from hz,Complex.ofReal_zero]
  obtain ⟨n,hn⟩ := (h.2.2.2 _).mp hx'
  exact ⟨n,by rwa [← Complex.ofReal_injective hn,inv_inv]⟩

set_option maxHeartbeats 1500000 in
lemma first : ∃ n, (m n)⁻¹ ∈ Ioo (0.6915:ℝ) 0.6925 := by
  refine bracket h (by norm_num) (by norm_num) (Or.inl ⟨upper ?_ ?_, lower ?_ ?_⟩)
  all_goals norm_num [term,Finset.sum_range_succ,Nat.factorial,mem_Icc]


set_option maxHeartbeats 1500000 in
lemma second : ∃ n, (m n)⁻¹ ∈ Ioo (0.1305:ℝ) 0.1315 := by
  refine bracket h (by norm_num) (by norm_num) (Or.inr ⟨upper ?_ ?_, lower ?_ ?_⟩)
  all_goals norm_num [term,Finset.sum_range_succ,Nat.factorial,mem_Icc]

set_option maxHeartbeats 1500000 in
lemma third : ∃ n, (m n)⁻¹ ∈ Ioo (0.0525:ℝ) 0.0535 := by
  refine bracket h (by norm_num) (by norm_num) (Or.inl ⟨upper ?_ ?_, lower ?_ ?_⟩)
  all_goals norm_num [term,Finset.sum_range_succ,Nat.factorial,mem_Icc]

/-- The sum of squares rules out an uncounted earlier zero. -/
theorem first_three (q : HasSum (fun n ↦ (m n)⁻¹ ^ 2) (1/2)) :
    (m 0)⁻¹ ∈ Ioo (0.6915:ℝ) 0.6925 ∧
    (m 1)⁻¹ ∈ Ioo (0.1305:ℝ) 0.1315 ∧
    (m 2)⁻¹ ∈ Ioo (0.0525:ℝ) 0.0535 := by
  obtain ⟨i,hi⟩ := first h
  obtain ⟨j,hj⟩ := second h
  obtain ⟨k,hk⟩ := third h
  have a : StrictAnti (fun n ↦ (m n)⁻¹) :=
    fun u v p ↦ (inv_lt_inv₀ (h.1 _) (h.1 _)).mpr (h.2.1 p)
  have ij : i < j := a.lt_iff_gt.mp (hj.2.trans ((by norm_num : (0.1315:ℝ) < 0.6915).trans hi.1))
  have jk : j < k := a.lt_iff_gt.mp (hk.2.trans ((by norm_num : (0.0535:ℝ) < 0.1305).trans hj.1))
  have k2 : k < 3 := by
    by_contra! h3
    have le := sum_le_hasSum (Finset.range 4) (fun _ _ ↦ sq_nonneg _) q
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at le
    have b {x : ℝ} {n p : ℕ} (hx : 0 ≤ x) (bn : x < (m n)⁻¹) (pn : p ≤ n) :
        x ^ 2 ≤ (m p)⁻¹ ^ 2 :=
      pow_le_pow_left₀ hx (bn.le.trans (a.antitone pn)) 2
    have b0 := b (by norm_num) hi.1 (Nat.zero_le i)
    have b1 := b (by norm_num) hj.1 (show 1 ≤ j by omega)
    have b2 := b (by norm_num) hk.1 (show 2 ≤ k by omega)
    have b3 := b (by norm_num) hk.1 h3
    linarith only [b0,b1,b2,b3,le]
  rw [← show i = 0 by omega,← show j = 1 by omega,← show k = 2 by omega]
  exact ⟨hi,hj,hk⟩

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Lengths
