import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Discrete

open Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev E (ι : Type*) := EuclideanSpace ℝ ι

def term (A : Matrix ι ι ℝ) (x : E ι) (k : ℕ) : ℝ :=
  ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) x‖ ^ 2

/-- Once one power has norm less than one, split every partial sum into
a fixed prefix and a contracted copy of a partial sum. -/
lemma finiteSum (A : Matrix ι ι ℝ) (h : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0))
    (x : E ι) : Summable (term A x) := by
  obtain ⟨m,hm⟩ := (h.norm.eventually (gt_mem_nhds
    (show ‖(0 : Matrix ι ι ℝ)‖ < 1 by simp))).exists
  change ‖A^m‖ < 1 at hm
  have pos : 0 < 1 - ‖A^m‖^2 := by nlinarith [norm_nonneg (A^m)]
  have nonneg (i : ℕ) : 0 ≤ term A x i := by unfold term; exact sq_nonneg _
  let s (n : ℕ) := ∑ i ∈ Finset.range n, term A x i
  apply summable_of_sum_range_le (c := s m / (1 - ‖A^m‖^2)) nonneg
  intro n
  change s n ≤ _
  have shift (i : ℕ) : term A x (m+i) ≤ ‖A^m‖^2 * term A x i := by
    unfold term
    rw [pow_add,map_mul,← mul_pow,
      ← l2_opNorm_toEuclideanCLM (A^m)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) _
  have hh : s n ≤ s m + ‖A^m‖^2 * s n := by
    calc
      s n ≤ s (m+n) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun i _ _ => nonneg i)
      _ ≤ _ := by
        unfold s
        rw [Finset.sum_range_add,Finset.mul_sum]
        exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => shift i)
  rw [le_div_iff₀ pos]
  linarith

def pair (A : Matrix ι ι ℝ) (x y : E ι) (k : ℕ) :=
  ⟪toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) x, toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) y⟫

lemma mixed (A : Matrix ι ι ℝ) (h : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0))
    (x y : E ι) : Summable (pair A x y) := by
  apply Summable.of_norm_bounded ((finiteSum A h x).add (finiteSum A h y))
  intro k
  simp only [Real.norm_eq_abs,pair,term]
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith [sq_nonneg (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) x‖ - ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) y‖),
    sq_nonneg ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) x‖,sq_nonneg ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) y‖]

def form (A : Matrix ι ι ℝ) (h : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0)) :
    LinearMap.BilinForm ℝ (E ι) :=
  LinearMap.mk₂ ℝ (fun x y => ∑' k, pair A x y k)
    (by
      intro x y z
      rw [← (mixed A h x z).tsum_add (mixed A h y z)]
      exact tsum_congr fun i => by simp [pair,inner_add_left])
    (by
      intro c x y
      rw [smul_eq_mul,← tsum_mul_left]
      exact tsum_congr fun i => by simp [pair,real_inner_smul_left])
    (by
      intro x y z
      rw [← (mixed A h x y).tsum_add (mixed A h x z)]
      exact tsum_congr fun i => by simp [pair,inner_add_right])
    (by
      intro c x y
      rw [smul_eq_mul,← tsum_mul_left]
      exact tsum_congr fun i => by simp [pair,real_inner_smul_right])

theorem certificate (A : Matrix ι ι ℝ) (h : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0)) :
    ∃ W : QuadraticForm ℝ (E ι), (∀ x, HasSum (fun k : ℕ => ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (A^k) x‖^2) (W x)) ∧
      (∀ x, x ≠ 0 → 0 < W x) ∧ (∀ x, W (toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) = W x - ‖x‖^2) := by
  let W := (form A h).toQuadraticMap
  have val (x : E ι) : W x = ∑' k, term A x k := by
    change (∑' k, pair A x x k) = _
    exact tsum_congr fun k => by unfold pair term; exact real_inner_self_eq_norm_sq _
  have zero (x : E ι) : term A x 0 = ‖x‖^2 := by simp [term]
  refine ⟨W,?_,?_,?_⟩
  · intro x
    rw [val]
    exact (finiteSum A h x).hasSum
  · intro x hx
    rw [val]
    have hh := (finiteSum A h x).le_tsum 0 (fun _ _ => by unfold term; exact sq_nonneg _)
    rw [zero] at hh
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) hh
  · intro x
    rw [val,val,(finiteSum A h x).tsum_eq_zero_add,zero,add_sub_cancel_left]
    apply tsum_congr
    intro i
    rw [term,term,pow_succ A i,map_mul]; rfl

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Discrete
