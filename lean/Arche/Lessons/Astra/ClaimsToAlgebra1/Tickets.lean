import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Tickets
open MeasureTheory Filter Set Real Topology
noncomputable section

abbrev μ := volume.restrict (Ioi (0:ℝ))
def price (f : ℝ → ℝ) (p : ℝ) := ∫ t, exp (-p*t) * f t ∂μ

def A (f : ℝ → ℝ) (n j : ℕ) :=
  (n.choose j : ℝ) * ∑ l ∈ Finset.range (n-j+1),
    (-1:ℝ)^l * ((n-j).choose l : ℝ) * price f (j+l)

def prob (n j : ℕ) (t : ℝ) :=
  (n.choose j : ℝ) * (exp (-t))^j * (1-exp (-t))^(n-j)

def allowed (n : ℕ) (T : ℝ) :=
  Finset.univ.filter (fun j : Fin (n+1) => (n:ℝ)*exp (-T) ≤ j.val)

def weight (n : ℕ) (T t : ℝ) := ∑ j ∈ allowed n T, prob n j t

variable {f : ℝ → ℝ} {T t : ℝ}

lemma expand (n j : ℕ) (t : ℝ) :
    prob n j t = (n.choose j : ℝ) * ∑ l ∈ Finset.range (n-j+1),
      (-1:ℝ)^l * ((n-j).choose l : ℝ) * exp (-(j+l:ℝ)*t) := by
  rw [prob,mul_assoc]
  congr 1
  rw [show 1-exp (-t) = -exp (-t)+1 by ring,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [neg_eq_neg_one_mul (exp (-t)),mul_pow,one_pow,show -(j+l:ℝ)*t = j*(-t)+l*(-t) by ring,
    exp_add,exp_natCast_mul,exp_natCast_mul]
  ring

lemma integral_prob (hf : Integrable f μ) (n j : ℕ) :
    (∫ t, prob n j t * f t ∂μ) = A f n j := by
  let g (l : ℕ) (t : ℝ) := exp (-(j+l:ℝ)*t) * f t
  have hi (l : ℕ) : Integrable (g l) μ := by
    apply hf.norm.mono' ((show Continuous (fun t => exp (-(j+l:ℝ)*t)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    simp only [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (le_of_lt ht)))
  have he (t : ℝ) : prob n j t * f t = (n.choose j : ℝ) *
      ∑ l ∈ Finset.range (n-j+1), ((-1:ℝ)^l * ((n-j).choose l : ℝ)) * g l t := by
    rw [expand,mul_assoc,Finset.sum_mul]
    simp only [g,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (f := fun l t => ((-1:ℝ)^l * ((n-j).choose l : ℝ)) * g l t) (fun l _ => (hi l).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

def chance (t : ℝ) (ht : 0 ≤ t) : unitInterval :=
  ⟨exp (-t),(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

lemma total (n : ℕ) (ht : 0 ≤ t) : (∑ j : Fin (n+1), prob n j t) = 1 := by
  simpa only [bernstein_apply,chance,prob] using bernstein.probability n (chance t ht)

lemma pos (n j : ℕ) (ht : 0 ≤ t) : 0 ≤ prob n j t := by
  simpa only [bernstein_apply,chance,prob] using
    (bernstein_nonneg (n := n) (ν := j) (x := chance t ht))

lemma small (n : ℕ) (T : ℝ) (ht : 0 ≤ t) : weight n T t ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => pos n i ht),?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (allowed n T))
    (fun (i : Fin (n+1)) _ _ => pos n i ht)).trans (total n ht).le

lemma cheb (x y z p : ℝ) (hp : 0 ≤ p) :
    |(if y ≤ z then p else 0) - (if y < x then 1 else 0)*p| * (x-y)^2 ≤ (x-z)^2*p := by
  split <;> split <;> simp [abs_of_nonneg hp] <;>
    first | positivity | (rw [mul_comm];apply mul_le_mul_of_nonneg_right _ hp; nlinarith [mul_nonneg (abs_nonneg (y-z)) (abs_nonneg (x-y))])

lemma point (ht : 0 ≤ t) (hne : t ≠ T) :
    Tendsto (fun n => weight n T t) atTop (𝓝 (if t < T then (1:ℝ) else 0)) := by
  let x := exp (-t)
  let y := exp (-T)
  have hd : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by
    unfold x y; simpa using hne))
  have hv : Tendsto (fun n : ℕ => x*(1-x)/n/(x-y)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x*(1-x))).div_atTop
      tendsto_natCast_atTop_atTop).div_const ((x-y)^2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs,le_div_iff₀ hd]
  have he : t < T ↔ y < x := by simp [y,x]
  simp only [he]
  have hvar := bernstein.variance hn.ne' (chance t ht)
  simp only [bernstein.z,bernstein_apply,chance] at hvar
  change _ ≤ exp (-t) * (1-exp (-t)) / n
  rw [← hvar]
  let a : ℝ := if y < x then 1 else 0
  have eq : weight n T t - a = ∑ j : Fin (n+1),
      ((if y ≤ (j.val:ℝ)/n then prob n j t else 0) - a * prob n j t) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,total n ht,mul_one,← Finset.sum_filter]
    unfold weight allowed y
    simp_rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n),mul_comm (exp (-T)) _]
  rw [eq]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hd.le).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => cheb x y _ _ (pos n j ht))

lemma measurable_prob (n j : ℕ) : Continuous (prob n j) := by unfold prob; fun_prop

lemma combine (hf : Integrable f μ) (n : ℕ) (T : ℝ) :
    (∑ j ∈ allowed n T, A f n j) = ∫ t, weight n T t * f t ∂μ := by
  have hi (j : Fin (n+1)) (hj : j ∈ allowed n T) :
      Integrable (fun t => prob n j t * f t) μ := by
    refine hf.norm.mono' ((measurable_prob n j).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have hb := (Finset.single_le_sum (f := fun i : Fin (n+1) => prob n i t)
      (fun i _ => pos n i (le_of_lt ht)) hj).trans (small n T (le_of_lt ht)).2
    rw [norm_mul,Real.norm_of_nonneg (pos n j (le_of_lt ht))]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  simp_rw [weight,Finset.sum_mul]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_prob hf]

theorem certificate (hf : Integrable f μ) (hT : 0 < T) :
    Tendsto (fun n => ∑ j ∈ allowed n T, A f n j) atTop (𝓝 (∫ t in (0:ℝ)..T, f t)) := by
  simp_rw [combine hf]
  have eq : (∫ t in (0:ℝ)..T, f t) = ∫ t, (Iic T).indicator f t ∂μ := by
    rw [intervalIntegral.integral_of_le hT.le,integral_indicator measurableSet_Iic,
      μ,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖) ?_ hf.norm ?_ ?_
  · intro n
    have hc : Continuous (weight n T) := by
      unfold weight
      exact continuous_finsetSum _ fun j _ => measurable_prob n j
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    rw [norm_mul,Real.norm_of_nonneg (small n T (le_of_lt ht)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (small n T (le_of_lt ht)).2
  · have hne : ∀ᵐ t ∂μ, t ≠ T := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [hne,ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t h ht
    have hp := (point (le_of_lt ht) h).mul_const (f t)
    rcases lt_or_gt_of_ne h with he|he
    · simpa [he,indicator_of_mem (mem_Iic.mpr he.le)] using hp
    · simpa [he.not_gt,indicator_of_notMem (show t ∉ Iic T from he.not_ge)] using hp

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Tickets
