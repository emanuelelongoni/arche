import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Tauberian.Product
noncomputable section

def ps (a : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range (n+1), a k
def conv (a b : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range (n+1), a k * b (n-k)

open PowerSeries in
lemma seriesMul (a b : ℕ → ℂ) : mk (conv a b) = mk a * mk b := by
  ext n
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n).symm

open PowerSeries in
lemma compareCoeff (a b : ℕ → ℂ) : ps (ps (conv a b)) = conv (ps a) (ps b) := by
  have hp (x : ℕ → ℂ) : mk (ps x) = mk x * mk (fun _ => 1) := by
    rw [← seriesMul]
    congr 1
    funext n
    simp [ps, conv]
  have h : mk (ps (ps (conv a b))) = mk (conv (ps a) (ps b)) := by
    rw [hp, hp, seriesMul, seriesMul, hp, hp]
    ring
  funext n
  simpa using congrArg (coeff n) h

def avg (x : ℕ → ℂ) (n : ℕ) := ((n+1 : ℕ) : ℝ)⁻¹ • ps x n

lemma means {x : ℕ → ℂ} {l : ℂ} (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (avg x) atTop (𝓝 l) :=
  h.cesaro_smul.comp (tendsto_add_atTop_nat 1)

/-- x.ana.tauberian.product.solution (a,b). Compare the double partial
sum with the convolution, bound the remainder, then use uniqueness. -/
theorem product (a b : ℕ → ℂ) (A B : ℂ)
    (ha : Tendsto (ps a) atTop (𝓝 A)) (hb : Tendsto (ps b) atTop (𝓝 B)) :
    Tendsto (avg (ps (conv a b))) atTop (𝓝 (A*B)) ∧
    ∀ C, Tendsto (ps (conv a b)) atTop (𝓝 C) → C = A*B := by
  let d := fun k => ps a k - A
  have hd : Tendsto d atTop (𝓝 0) := by simpa using ha.sub_const A
  have split (n : ℕ) : avg (ps (conv a b)) n =
      A * avg (ps b) n + ((n+1 : ℕ) : ℝ)⁻¹ • conv d (ps b) n := by
    unfold avg
    rw [compareCoeff, mul_smul_comm, ← smul_add]
    congr 1
    unfold conv
    rw [show ps (ps b) n = ∑ k ∈ range (n+1), ps b (n-k) by
      simpa [ps] using (sum_range_reflect (ps b) (n+1)).symm]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold d
    ring
  obtain ⟨M,hM⟩ := hb.norm.bddAbove_range
  have rem : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ • conv d (ps b) n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := (hd.norm.cesaro.comp (tendsto_add_atTop_nat 1)).mul_const M
    simp only [norm_zero, zero_mul, Function.comp_def] at H
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) H
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self _)) (norm_nonneg _)
  have lim : Tendsto (avg (ps (conv a b))) atTop (𝓝 (A*B)) := by
    simp_rw [funext split]
    simpa using ((means hb).const_mul A).add rem
  exact ⟨lim, fun _ h => tendsto_nhds_unique (means h) lim⟩

def u (k : ℕ) : ℝ := (Real.sqrt (k+1))⁻¹
def alt (k : ℕ) : ℂ := ↑((-1 : ℝ)^k * u k)

/-- x.ana.tauberian.product.solution (c). The alternating square-root
series converges, but every coefficient of its square has norm at least one. -/
theorem exampleProduct : (∃ L, Tendsto (ps alt) atTop (𝓝 L)) ∧
    ¬ ∃ L, Tendsto (ps (conv alt alt)) atTop (𝓝 L) := by
  have dec : Antitone u := by
    intro i j h
    unfold u
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have lim : Tendsto u atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp
      (by simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).inv_tendsto_atTop
  obtain ⟨L,hL⟩ := dec.tendsto_alternating_series_of_tendsto_zero lim
  constructor
  · refine ⟨L, ?_⟩
    unfold ps
    simpa [alt, Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hL.comp (tendsto_add_atTop_nat 1)))
  have large (n : ℕ) : 1 ≤ ‖conv alt alt n‖ := by
    have eq : conv alt alt n = (-1 : ℂ)^n *
        ↑(∑ k ∈ range (n+1), u k * u (n-k)) := by
      rw [Complex.ofReal_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      unfold alt
      push_cast
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ n)]
    rw [eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    calc
      (1 : ℝ) ≤ ∑ _k ∈ range (n+1), 2 / ((n : ℝ)+2) := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith [(Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        unfold u
        rw [← mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have t := sq_nonneg (Real.sqrt ((k : ℝ)+1) - Real.sqrt (((n-k : ℕ) : ℝ)+1))
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Nat.cast_sub h] at t
        rw [Nat.cast_sub h]
        linarith
  rintro ⟨C,hC⟩
  have zero := (hC.comp (tendsto_add_atTop_nat 1)).sub hC
  rw [sub_self] at zero
  have small := zero.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
  obtain ⟨n,hn⟩ := small.exists
  apply (large (n+1)).not_gt
  simpa [Function.comp_def, ps, sum_range_succ] using hn

/-- x.ana.tauberian.product.solution. All parts together. -/
theorem allParts :
    (∀ (a b : ℕ → ℂ) (A B : ℂ)
    (_ha : Tendsto (ps a) atTop (𝓝 A)) (_hb : Tendsto (ps b) atTop (𝓝 B)),
    Tendsto (avg (ps (conv a b))) atTop (𝓝 (A*B)) ∧
    ∀ C, Tendsto (ps (conv a b)) atTop (𝓝 C) → C = A*B) ∧
    ((∃ L, Tendsto (ps alt) atTop (𝓝 L)) ∧
    ¬ ∃ L, Tendsto (ps (conv alt alt)) atTop (𝓝 L)) :=
  ⟨product, exampleProduct⟩


end
end Arche.Lessons.Tauberian.Product
