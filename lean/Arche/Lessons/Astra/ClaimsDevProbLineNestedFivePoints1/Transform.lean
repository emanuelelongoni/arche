import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Fisher

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Transform
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

def tail (j h : ℕ) (x : ℝ) :=
  ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (u^(j-1)/(1+u^2)^h) * (if x < 3*u^2 then 1 else 0)

private lemma cut (j h : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    tail j h x = ∫⁻ u in Ioi (√(x/3)), ENNReal.ofReal (u^(j-1)/(1+u^2)^h) := by
  let f (u : ℝ) := ENNReal.ofReal (u^(j-1)/(1+u^2)^h)
  have ss : Ioi (√(x/3)) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (sqrt_nonneg _)
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), (Ioi (√(x/3))).indicator f u := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have pos : 0 < u := hu
      have e : u ∈ Ioi (√(x/3)) ↔ x < 3*u^2 := by
        rw [mem_Ioi, sqrt_lt (by positivity) pos.le]
        constructor <;> intro he <;> linarith
      simp only [Set.indicator, e, f, mul_ite, mul_one, mul_zero]
    _ = _ := by rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_left ss]

private lemma tailFTC (j h : ℕ) (x : ℝ) (hx : 0 ≤ x) (g : ℝ → ℝ) (l : ℝ)
    (d : ∀ u, HasDerivAt g (u^(j-1)/(1+u^2)^h) u) (lim : Tendsto g atTop (𝓝 l)) :
    tail j h x = ENNReal.ofReal (l - g (√(x/3))) ∧ 0 ≤ l - g (√(x/3)) := by
  have der : ∀ u ∈ Ici (√(x/3)), HasDerivAt g (u^(j-1)/(1+u^2)^h) u := fun u _ => d u
  have nn : ∀ u ∈ Ioi (√(x/3)), 0 ≤ u^(j-1)/(1+u^2)^h := by
    intro u hu
    have := (sqrt_nonneg _).trans (le_of_lt (mem_Ioi.mp hu))
    positivity
  have ig := integrableOn_Ioi_deriv_of_nonneg' der nn lim
  rw [cut j h x hx, ← integral_Ioi_of_hasDerivAt_of_nonneg' der nn lim]
  have ae := (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all volume nn)
  exact ⟨(ofReal_integral_eq_lintegral_ofReal ig ae).symm, integral_nonneg_of_ae ae⟩

private lemma first (x : ℝ) (hx : 0 ≤ x) :
    let p := 1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3))
    tail 1 2 x = ENNReal.ofReal (π/4 * p) ∧ 0 ≤ π/4 * p := by
  let g (u : ℝ) := (arctan u + u/(1+u^2))/2
  have d (u : ℝ) : HasDerivAt g (u^(1-1:ℕ)/(1+u^2)^2) u := by
    have du := hasDerivAt_id' u
    unfold g
    convert (du.arctan.add (du.div ((du.pow 2).const_add 1) (by dsimp; positivity))).div_const 2 using 1
    norm_num
    field_simp
    ring
  have t : Tendsto (fun u : ℝ => u/(1+u^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with u hu
      positivity
    · filter_upwards [eventually_gt_atTop 0] with u hu
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have lim : Tendsto g atTop (𝓝 (π/4)) := by
    have l := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add t).div_const 2
    rw [add_zero, show π/2/2 = π/4 by ring] at l
    exact l
  have eq : π/4 - g (√(x/3)) = π/4 * (1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3))) := by
    unfold g
    rw [sq_sqrt (by positivity)]
    field_simp
    ring
  have a := tailFTC 1 2 x hx g _ d lim
  rw [eq] at a
  exact a

theorem one_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3)) :=
  nonneg_of_mul_nonneg_right (first x hx).2 (by positivity)

theorem one (x : ℝ) (hx : 0 ≤ x) :
    tail 1 2 x = ENNReal.ofReal (π/4) *
      ENNReal.ofReal (1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact (first x hx).1

theorem two_nonneg (x : ℝ) (_hx : 0 ≤ x) : 0 ≤ (1+x/3)⁻¹ ^ 3 := by positivity

theorem two (x : ℝ) (hx : 0 ≤ x) :
    tail 2 4 x = ENNReal.ofReal (1/6) * ENNReal.ofReal ((1+x/3)⁻¹ ^ 3) := by
  let g (u : ℝ) := -((1+u^2)⁻¹ ^ 3)/6
  have d (u : ℝ) : HasDerivAt g (u^(2-1:ℕ)/(1+u^2)^4) u := by
    have du := hasDerivAt_id' u
    unfold g
    convert (((((du.pow 2).const_add 1).inv (by dsimp; positivity)).pow 3).neg).div_const 6 using 1
    norm_num
    field_simp
    ring
  have lim : Tendsto g atTop (𝓝 0) := by
    have t : Tendsto (fun u : ℝ => 1+u^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
    simpa [g] using (((tendsto_inv_atTop_zero.comp t).pow 3).neg).div_const 6
  rw [← ENNReal.ofReal_mul (by positivity), (tailFTC 2 4 x hx g _ d lim).1]
  congr 1
  unfold g
  rw [sq_sqrt (by positivity)]
  ring

theorem pdf_tails (x : ℝ) (hx : 0 < x) :
    tail 1 2 x = ENNReal.ofReal (π/4) * ENNReal.ofReal (∫ t in Ioi x, Fisher.pdf13 t) ∧
    tail 2 4 x = ENNReal.ofReal (1/6) * ENNReal.ofReal (∫ t in Ioi x, Fisher.pdf26 t) := by
  rw [Fisher.tail13 x hx, Fisher.tail26 x hx]
  exact ⟨one x hx.le, two x hx.le⟩

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Transform
