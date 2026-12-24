import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! The bounded differences inequality `prob.concentration.differences` (b), used by
`prob.learning.rademacher.proof`. Auxiliary: the martingale statement (a) of that atom and the route
of its proof are not certified here. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
namespace Arche.Lessons.Learning.McDiarmid
universe u

/-- Hoeffding's lemma for a function whose values differ by at most `c`. -/
lemma one {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (c : ℝ) (hc : ∀ x y, |f x - f y| ≤ c) (s : ℝ) :
    ∫ x, exp (s * (f x - ∫ y, f y ∂μ)) ∂μ ≤ exp (s ^ 2 * c ^ 2 / 8) := by
  obtain ⟨z⟩ := μ.nonempty_of_neZero
  have : Nonempty X := ⟨z⟩
  have bd : BddBelow (Set.range f) := ⟨f z - c, by
    rintro _ ⟨x, rfl⟩; linarith [(abs_le.1 (hc x z)).1]⟩
  have hI (x) : f x ∈ Set.Icc (⨅ y, f y) ((⨅ y, f y) + c) := by
    refine ⟨ciInf_le bd x, ?_⟩
    have : f x - c ≤ ⨅ y, f y := le_ciInf fun y => by linarith [(abs_le.1 (hc x y)).2]
    linarith
  have h := (hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all μ hI)).mgf_le s
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, div_pow, sq_abs]
  ring

/-- The exponential mean. One coordinate is integrated at a time. -/
theorem moment (n : ℕ) (X : Fin n → Type u) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, X i) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) (c : Fin n → ℝ)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) (s : ℝ) :
    ∫ x, exp (s * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤
      exp (s ^ 2 * (∑ i, c i ^ 2) / 8) := by
  induction n with
  | zero =>
    have (x : ∀ i, X i) : ∫ y, f y ∂Measure.pi μ = f x := by
      rw [integral_congr_ae (g := fun _ => f x) (ae_of_all _ fun y => by
        simp only [Subsingleton.elim y x])]; simp
    have k (x : ∀ i, X i) : exp (s * (f x - ∫ y, f y ∂Measure.pi μ)) = 1 := by
      rw [this x]; simp
    simp [k]
  | succ n ih =>
    let ν := Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod ν) := measurePreserving_piFinSuccAbove μ 0
    have : IsProbabilityMeasure ν := by unfold ν; infer_instance
    have e0 (a y) : e.symm (a, y) 0 = a := congrArg Prod.fst (e.apply_symm_apply (a, y))
    have eS (a y) (k : Fin n) : e.symm (a, y) (Fin.succAbove 0 k) = y k :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (a, y))) k
    let F (a : X 0) (y : ∀ j : Fin n, X (Fin.succAbove 0 j)) : ℝ := f (e.symm (a, y))
    have hF : Measurable (Function.uncurry F) := hf.comp e.symm.measurable
    have hFb (a y) : |F a y| ≤ B := hB _
    let g y := ∫ a, F a y ∂μ 0
    have hg : Measurable g := (hF.stronglyMeasurable.integral_prod_left').measurable
    have intF (y) : Integrable (fun a => F a y) (μ 0) :=
      Integrable.of_bound (hF.comp measurable_prodMk_right).aestronglyMeasurable B
        (ae_of_all _ fun a => hFb a y)
    have hgb (y) : |g y| ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun a => F a y) (C := B)
        (ae_of_all _ fun a => hFb a y)
      simpa using this
    have hFc (y) (a b) : |F a y - F b y| ≤ c 0 := by
      refine hc 0 _ _ fun j hj => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [eS, eS]
    have hgc (i : Fin n) (y z : ∀ j : Fin n, X (Fin.succAbove 0 j))
        (h : ∀ j, j ≠ i → y j = z j) : |g y - g z| ≤ c (Fin.succAbove 0 i) := by
      rw [← integral_sub (intF y) (intF z)]
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun a => F a y - F a z)
        (C := c (Fin.succAbove 0 i)) (ae_of_all _ fun a => by
          refine hc _ _ _ fun j hj => ?_
          rcases Fin.eq_self_or_eq_succAbove 0 j with rfl | ⟨k, rfl⟩
          · rw [e0, e0]
          · rw [eS, eS]
            exact h k (by rintro rfl; exact hj rfl))
      simpa using this
    have change (G : (∀ i, X i) → ℝ) : ∫ x, G x ∂Measure.pi μ =
        ∫ q, G (e.symm q) ∂(μ 0).prod ν := by
      rw [← he.integral_comp' (g := fun q => G (e.symm q))]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [e.symm_apply_apply])
    have mean : ∫ x, f x ∂Measure.pi μ = ∫ y, g y ∂ν := by
      rw [change, integral_prod_symm]
      exact Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ fun q => hFb q.1 q.2)
    have h := ih _ (fun j => μ (Fin.succAbove 0 j)) g hg hgb _ hgc
    rw [change, mean]
    set m := ∫ y, g y ∂ν
    have expb (t : ℝ) (ht : |t| ≤ 2 * B) : ‖exp (s * t)‖ ≤ exp (|s| * (2 * B)) := by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; gcongr
    have hm : |m| ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := B) (ae_of_all _ hgb)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    rw [integral_prod_symm (fun q : X 0 × _ => exp (s * (f (e.symm q) - m)))
      (Integrable.of_bound (by
          have : Measurable fun q => f (e.symm q) := hF
          exact (by fun_prop : Measurable fun q => exp (s * (f (e.symm q) - m))).aestronglyMeasurable)
        (exp (|s| * (2 * B))) (ae_of_all _ fun q => expb _
          ((abs_sub _ _).trans (by linarith [hB (e.symm q)]))))]
    have step (y) : ∫ a, exp (s * (f (e.symm (a, y)) - m)) ∂μ 0 ≤
        exp (s ^ 2 * c 0 ^ 2 / 8) * exp (s * (g y - m)) := by
      have h1 := one (μ 0) (fun a => F a y) (hF.comp measurable_prodMk_right) (c 0) (hFc y) s
      have : ∀ a, exp (s * (f (e.symm (a, y)) - m)) =
          exp (s * (F a y - g y)) * exp (s * (g y - m)) := fun a => by
        rw [← exp_add]; congr 1; ring
      simp only [this]
      rw [integral_mul_const]
      gcongr
    have ig : Integrable (fun y => exp (s * (g y - m))) ν :=
      Integrable.of_bound (by fun_prop) (exp (|s| * (2 * B))) (ae_of_all _ fun y => expb _
          ((abs_sub _ _).trans (by linarith [hgb y])))
    calc _ ≤ ∫ y, exp (s ^ 2 * c 0 ^ 2 / 8) * exp (s * (g y - m)) ∂ν :=
          integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun a => (exp_pos _).le)
            (ig.const_mul _) (ae_of_all _ step)
      _ = exp (s ^ 2 * c 0 ^ 2 / 8) * ∫ y, exp (s * (g y - m)) ∂ν := integral_const_mul _ _
      _ ≤ exp (s ^ 2 * c 0 ^ 2 / 8) * exp (s ^ 2 * (∑ i, c (Fin.succAbove 0 i) ^ 2) / 8) := by
          gcongr
      _ = _ := by
          rw [← exp_add, Fin.sum_univ_succAbove _ 0]; congr 1; ring

/-- McDiarmid's inequality for independent points and a bounded measurable function. -/
theorem mcdiarmid {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, X i) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) (c : Fin n → ℝ)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) (hp : 0 < ∑ i, c i ^ 2)
    (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi μ).real {x | r ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      exp (-2 * r ^ 2 / ∑ i, c i ^ 2) := by
  set m := ∫ y, f y ∂Measure.pi μ
  set d := ∑ i, c i ^ 2
  let s := 4 * r / d
  have hs : 0 ≤ s := by positivity
  have hm : |m| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (f := f) (C := B) (ae_of_all _ hB)
    simpa using this
  have i : Integrable (fun x => exp (s * (f x - m))) (Measure.pi μ) :=
    Integrable.of_bound (by fun_prop) (exp (s * (2 * B))) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      have h1 := abs_le.1 (hB x)
      have h2 := abs_le.1 hm
      refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hs)
      linarith)
  refine (measure_ge_le_exp_mul_mgf r hs i).trans ?_
  refine (mul_le_mul_of_nonneg_left (moment n X μ f hf B hB c hc s) (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply le_of_eq
  congr 1
  simp only [s]
  field_simp
  ring

end Arche.Lessons.Learning.McDiarmid
