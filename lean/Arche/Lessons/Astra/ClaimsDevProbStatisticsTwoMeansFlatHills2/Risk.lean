import Arche.Lessons.Statistics.SteinParadox

open MeasureTheory ProbabilityTheory

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Risk

noncomputable section

open Arche.Lessons.Statistics.SteinParadox

def risk {d : ℕ} (rule : (Fin d → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∫ x, ∑ i, (rule x i - θ i) ^ 2 ∂law θ 1

private theorem centered_mean {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) :
    (∫ x, (x i - θ i) ∂law θ 1) = 0 := by
  rw [integral_comp_eval (μ := fun j => normal (θ j) 1) (i := i)
    (f := fun t => t - θ i) (by fun_prop)]
  have hi : Integrable (fun x : ℝ => x) (normal (θ i) 1) :=
    (memLp_id_gaussianReal (μ := θ i) (v := ((1 : ℝ) ^ 2).toNNReal) 1).integrable le_rfl
  calc
    _ = (∫ x, x ∂normal (θ i) 1) - ∫ _, θ i ∂normal (θ i) 1 :=
      integral_sub hi (integrable_const (θ i))
    _ = 0 := by simp


private theorem centered_square {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) :
    (∫ x, (x i - θ i) ^ 2 ∂law θ 1) = 1 := by
  rw [integral_comp_eval (μ := fun j => normal (θ j) 1) (i := i)
    (f := fun t => (t - θ i) ^ 2) (by fun_prop)]
  have he := variance_id_gaussianReal (μ := θ i) (v := ((1 : ℝ) ^ 2).toNNReal)
  rw [variance_eq_integral (by fun_prop)] at he
  simpa [normal] using he

private theorem affine_risk {d : ℕ} (a : ℝ) (v θ : Fin d → ℝ) :
    risk (fun x i => a * x i + v i) θ = d * a ^ 2 + ∑ i, ((a - 1) * θ i + v i) ^ 2 := by
  let b (i : Fin d) := (a - 1) * θ i + v i
  have sq_i (i : Fin d) : Integrable (fun x => (x i - θ i) ^ 2) (law θ 1) :=
    (dev_memLp θ 1 i).integrable_sq
  have lin_i (i : Fin d) : Integrable (fun x => x i - θ i) (law θ 1) :=
    (dev_memLp θ 1 i).integrable (by norm_num)
  have expand (i : Fin d) :
      (fun x : Fin d → ℝ => (a * x i + v i - θ i) ^ 2) =
      fun x => (a ^ 2 * (x i - θ i) ^ 2 + (2 * a * b i) * (x i - θ i)) + b i ^ 2 := by
    funext x
    dsimp [b]
    ring
  have fint (i : Fin d) : Integrable (fun x => (a * x i + v i - θ i) ^ 2) (law θ 1) := by
    rw [expand]
    exact (((sq_i i).const_mul _).add ((lin_i i).const_mul _)).add (integrable_const _)
  have ev (i : Fin d) :
      (∫ x, (a * x i + v i - θ i) ^ 2 ∂law θ 1) = a ^ 2 + b i ^ 2 := by
    rw [expand]
    let f (x : Fin d → ℝ) := a ^ 2 * (x i - θ i) ^ 2
    let g (x : Fin d → ℝ) := (2 * a * b i) * (x i - θ i)
    let c (_ : Fin d → ℝ) := b i ^ 2
    have hf : Integrable f (law θ 1) := (sq_i i).const_mul _
    have hg : Integrable g (law θ 1) := (lin_i i).const_mul _
    have hc : Integrable c (law θ 1) := integrable_const _
    calc
      _ = (∫ x, f x + g x ∂law θ 1) + ∫ x, c x ∂law θ 1 :=
        integral_add (hf.add hg) hc
      _ = a ^ 2 + b i ^ 2 := by
        rw [integral_add hf hg]
        simp only [f, g, c, integral_const_mul, centered_mean θ i, centered_square θ i, integral_const,
          probReal_univ, smul_eq_mul, one_mul, mul_one, mul_zero, add_zero]
  rw [risk, integral_finsetSum _ (fun i _ => fint i)]
  simp [ev, Finset.sum_add_distrib, b]

def fixedShift : Fin 2 → ℝ := ![1, 2]

theorem three_rules :
    (∀ θ : Fin 2 → ℝ, nsq θ = 6 →
      risk id θ - risk (fun _ _ => 0) θ = -4 ∧
      risk id θ - risk (fun x i => x i + fixedShift i) θ = -5) ∧
    (∀ θ : Fin 2 → ℝ, nsq θ = 2 →
      risk id θ - risk (fun x i => (1 / 2 : ℝ) * x i) θ = 1) := by
  have hid (θ : Fin 2 → ℝ) : risk id θ = 2 := by
    simpa [risk] using (plain θ 1).2
  constructor
  · intro θ hθ
    have zero := affine_risk 0 (0 : Fin 2 → ℝ) θ
    have shift := affine_risk 1 fixedShift θ
    have hzero : risk (fun _ _ => 0) θ = 6 := by
      simpa [nsq, ← hθ] using zero
    have hshift : risk (fun x i => x i + fixedShift i) θ = 7 := by
      norm_num [Fin.sum_univ_two, fixedShift] at shift
      exact shift
    rw [hid, hzero, hshift]
    norm_num
  · intro θ hθ
    have half := affine_risk (1 / 2) (0 : Fin 2 → ℝ) θ
    have hh (i : Fin 2) : (((1 / 2 : ℝ) - 1) * θ i + (0 : Fin 2 → ℝ) i) ^ 2 =
        (1 / 4 : ℝ) * θ i ^ 2 := by
      simp
      ring
    simp only [Pi.zero_apply, add_zero] at half hh
    rw [hid, half]
    rw [Finset.sum_congr rfl (fun i _ => hh i), ← Finset.mul_sum, ← nsq, hθ]
    norm_num

def fourRule (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 - 2 / nsq x) • x

theorem two_pairs :
    Measurable fourRule ∧
    ∀ θ : Fin 4 → ℝ,
      Integrable (fun x => ∑ i, (fourRule x i - θ i) ^ 2) (law θ 1) ∧
      risk fourRule θ < 4 := by
  constructor
  · have hm : Measurable (fun x : Fin 4 → ℝ => (1 : ℝ) - 2 / nsq x) :=
      measurable_const.sub (measurable_const.div (nsq_measurable (d := 4)))
    exact hm.smul measurable_id
  · intro θ
    have eq : fourRule = delta (d := 4) 1 := by
      funext x
      by_cases hx : x = 0
      · simp [fourRule, delta, hx]
      · simp only [fourRule, delta, ite_eq_right hx]
        norm_num
    obtain ⟨_, _, _, hi, hv, hl, _, _⟩ :=
      steinParadox (d := 4) (by decide) (σ := 1) (by norm_num) θ
    rw [eq]
    refine ⟨hi, ?_⟩
    rw [risk, hv]
    simpa using hl

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Risk
