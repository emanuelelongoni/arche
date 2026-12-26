import Mathlib
import Arche.Lessons.Degree.BorsukUlam
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Weather

open Complex Set
open scoped Real
noncomputable section
abbrev P : ℂ := 2 * π * I
def u (t : ℝ) := exp (t * P)
lemma norm_u (t) : ‖u t‖ = 1 := by simp [u, P, norm_exp]
lemma half (t : ℝ) : u (t+1/2) = -u t := by
  have h : ((1/2 : ℝ):ℂ) * P = π * I := by unfold P; push_cast; ring
  rw [u,ofReal_add,add_mul,h,exp_add,exp_pi_mul_I,mul_neg_one]
  rfl

lemma exists_angle (h : ℂ → ℂ) (ch : ContinuousOn h {z | ‖z‖ = 1})
    (nz : ∀ z, ‖z‖ = 1 → h z ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, h (u t) = ‖h (u t)‖ * u (θ t) := by
  have cu : Continuous u := Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)
  let f : C(ℝ,ℂ) := ⟨h ∘ u, ch.comp_continuous cu (fun t => norm_u t)⟩
  have ne (t) : f t ≠ 0 := nz _ (norm_u t)
  obtain ⟨w,⟨_,e⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (exp_log (ne 0)) ne
  refine ⟨fun t => (w t).im / (2*π), w.continuous.im.div_const _, fun t => ?_⟩
  have eq : exp (w t) = h (u t) := congrFun e t
  rw [← eq, norm_exp, ofReal_exp, u, ← exp_add]
  congr 1
  unfold P
  apply Complex.ext <;> simp [Complex.div_im,Complex.div_re]
  field_simp

theorem certificate :
    (∀ h : ℂ → ℂ, ContinuousOn h {z | ‖z‖ = 1} →
      (∀ z, ‖z‖ = 1 → h z ≠ 0) → (∀ z, ‖z‖ = 1 → h (-z) = -h z) →
      ∀ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) →
      (∀ t ∈ Icc (0:ℝ) 1, h (u t) = ‖h (u t)‖ * u (θ t)) →
        ∃ n : ℤ, Odd n ∧ θ 1 - θ 0 = n) ∧
    ∀ g : ℂ × ℝ → ℂ, ContinuousOn g {p | ‖p.1‖^2 + p.2^2 = 1} →
      ∃ p : ℂ × ℝ, ‖p.1‖^2 + p.2^2 = 1 ∧ g p = g (-p) := by
  constructor
  · intro h _ nz odd θ ct e
    let J := Icc (0:ℝ) (1/2)
    have a : J ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (by norm_num)
    have b : MapsTo (fun t : ℝ => t+1/2) J (Icc 0 1) := by
      rintro t ⟨ht,ht'⟩; constructor <;> linarith
    let d := fun t => θ (t+1/2) - θ t
    have c : ContinuousOn (fun t => (d t : ℂ) * P) J :=
      (continuous_ofReal.comp_continuousOn ((ct.comp (by fun_prop) b).sub (ct.mono a))).mul
        continuousOn_const
    have f (t) (ht : t ∈ J) : exp (d t * P) = exp (π*I) := by
      have r := e _ (b ht)
      dsimp only at r
      rw [half, odd _ (norm_u t), norm_neg] at r
      have z : (‖h (u t)‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz _ (norm_u t)))
      have v : u (θ (t+1/2)) = -u (θ t) := by
        apply mul_left_cancel₀ z
        rw [mul_neg, ← e _ (a ht)]
        exact r.symm
      change exp (((θ (t+1/2) - θ t : ℝ):ℂ) * P) = _
      rw [ofReal_sub,sub_mul,exp_sub,exp_pi_mul_I]
      change u (θ (t+1/2)) / u (θ t) = -1
      rw [v,neg_div,div_self (show u (θ t) ≠ 0 from exp_ne_zero _)]
    have inj : IsLocalHomeomorph exp := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact isCoveringMapOn_exp.isLocalHomeomorphOn.mono (fun x _ => exp_ne_zero x)
    have hz : (0:ℝ) ∈ J := by unfold J; simp
    have hh : (1/2:ℝ) ∈ J := by unfold J; simp
    have eq := (T2Space.isSeparatedMap exp).constOn_of_comp inj.isLocallyInjective
      isPreconnected_Icc c (fun x hx y hy => (f x hx).trans (f y hy).symm) hh hz
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp (f 0 hz)
    refine ⟨2*k+1, ⟨k,rfl⟩, ofReal_injective ?_⟩
    dsimp [d] at eq hk
    norm_num at eq hk
    push_cast
    apply mul_right_cancel₀ two_pi_I_ne_zero
    unfold P at *
    linear_combination (2 * (π:ℂ) * I) * eq + 2*hk
  · intro g cg
    simpa using Arche.Lessons.Degree.BorsukUlam.borsuk_ulam (by norm_num : (0:ℝ) < 1) g (by simpa)
end

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Weather
