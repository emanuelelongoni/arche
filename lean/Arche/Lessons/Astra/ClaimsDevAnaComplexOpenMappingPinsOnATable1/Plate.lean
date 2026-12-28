import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Plate

open Metric Set Complex

/-- Only the real temperature is assumed continuous on the closed disc. -/
def Profile (u : ℂ → ℝ) :=
  ContinuousOn u (closedBall 0 1) ∧
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re

variable {u v : ℂ → ℝ}

lemma upper (hu : Profile u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → u w ≤ u z := by
  obtain ⟨cu, f, df, re⟩ := hu
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, by simp⟩ cu
  have maxa (w : ℂ) (hw : ‖w‖ ≤ 1) : u w ≤ u a := hmax (by simpa using hw)
  have le : ‖a‖ ≤ 1 := by simpa using ha
  rcases le.eq_or_lt with he | lt
  · exact ⟨a, he, maxa⟩
  have ha' : a ∈ ball (0 : ℂ) 1 := by simpa using lt
  have hm : IsMaxOn (norm ∘ fun z => exp (f z)) (ball 0 1) a := by
    intro w hw
    change ‖exp (f w)‖ ≤ ‖exp (f a)‖
    rw [norm_exp, norm_exp, ← re w hw, ← re a ha', Real.exp_le_exp]
    exact maxa w (by simpa using ball_subset_closedBall hw)
  have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball df.cexp ha' hm
  have inside : EqOn u (fun _ => u a) (ball (0 : ℂ) 1) := by
    intro z hz
    have e : ‖exp (f z)‖ = ‖exp (f a)‖ := he hz
    rwa [norm_exp, norm_exp, ← re z hz, ← re a ha', Real.exp_injective.eq_iff] at e
  have all : EqOn u (fun _ => u a) (closedBall (0 : ℂ) 1) :=
    inside.of_subset_closure cu continuousOn_const ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
  refine ⟨1, norm_one, fun w hw => ?_⟩
  exact (maxa w hw).trans_eq (all (by simp : (1:ℂ) ∈ closedBall 0 1)).symm

lemma lower (hu : Profile u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → u z ≤ u w := by
  obtain ⟨cu, f, df, re⟩ := hu
  have neg : Profile (-u) :=
    ⟨cu.neg, -f, df.neg, fun z hz => by simp [re z hz]⟩
  obtain ⟨z, hz, h⟩ := upper neg
  exact ⟨z, hz, fun w hw => neg_le_neg_iff.mp (h w hw)⟩

lemma unique (hu : Profile u) (hv : Profile v) (edge : ∀ z : ℂ, ‖z‖ = 1 → u z = v z) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → u z = v z := by
  obtain ⟨cu, f, df, h⟩ := hu
  obtain ⟨cv, g, dg, k⟩ := hv
  have diff : Profile (u - v) := ⟨cu.sub cv, f - g, df.sub dg,
    fun z hz => by simp [h z hz, k z hz]⟩
  obtain ⟨a, ha, hi⟩ := upper diff
  obtain ⟨b, hb, lo⟩ := lower diff
  intro z hz
  have e := hi z hz
  have l := lo z hz
  simp only [Pi.sub_apply, edge a ha, edge b hb, sub_self] at e l
  exact sub_eq_zero.mp (le_antisymm e l)

theorem certificate (hu : Profile u) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → u w ≤ u z) ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → u z ≤ u w) ∧
    (∀ v, Profile v → (∀ z : ℂ, ‖z‖ = 1 → u z = v z) → ∀ z : ℂ, ‖z‖ ≤ 1 → u z = v z) ∧
    ((∀ t : ℝ, u (exp (t * I)) = Real.cos (2*t)) →
      (∀ z : ℂ, ‖z‖ ≤ 1 → u z = (z^2).re) ∧ u (1/2) = 1/4 ∧ u 0 = 0) := by
  refine ⟨upper hu, lower hu, fun _ => unique hu, fun edge => ?_⟩
  have square : Profile (fun z => (z^2).re) :=
    ⟨by fun_prop, fun z => z^2, by fun_prop, fun _ _ => rfl⟩
  have values := unique hu square (by
    intro z hz
    have e : exp (arg z * I) = z := by simpa [hz] using norm_mul_exp_arg_mul_I z
    rw [← e, edge, sq, ← exp_add, ← add_mul, ← ofReal_add, exp_ofReal_mul_I_re, two_mul])
  refine ⟨values, ?_, ?_⟩
  · rw [values _ (by norm_num [norm_div])]
    norm_num [sq]
  · rw [values _ (by simp)]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Plate
