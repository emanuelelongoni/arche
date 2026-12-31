import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shell
import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Split

open MeasureTheory
open scoped FourierTransform

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Shapes

open Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1
open Shared

noncomputable section

def crosses (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ ε > 0, (∃ t, |t-s| < ε ∧ 0 < f t) ∧ (∃ t, |t-s| < ε ∧ f t < 0)

theorem which_may_cross {f : E 8 → ℝ} {C : ℝ} (h : Shell.Perfect f C)
    (e : E 8) (he : ‖e‖ = 1) (m : ℕ) (hm : 1 ≤ m) :
    let s := Real.sqrt (2*m)
    f (s • e) = 0 ∧ 𝓕 (lift f) (s • e) = 0 ∧
      ¬ crosses (fun t => (𝓕 (lift f) (t • e)).re) s ∧
      (crosses (fun t => f (t • e)) s → m = 1) := by
  intro s
  have zeros := Shell.zeroes h m hm (s • e) (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by positivity))
  refine ⟨zeros.1, zeros.2, ?_, ?_⟩
  · intro hc
    obtain ⟨t, _, ht⟩ := (hc 1 zero_lt_one).2
    exact (not_lt_of_ge (h.nonneg (t • e))) ht
  · intro hc
    by_contra hn
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hlt : Real.sqrt 2 < s := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    obtain ⟨t, ht, hpos⟩ := (hc (s - Real.sqrt 2) (sub_pos.mpr hlt)).1
    have hts : Real.sqrt 2 ≤ t := by
      have hh := (abs_lt.mp ht).1
      linarith
    have hn' : Real.sqrt 2 ≤ ‖t • e‖ := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hts.trans (le_abs_self t)
    exact (not_lt_of_ge (h.outside _ hn')) hpos

private theorem Fourier_zero_of_not_integrable {n : ℕ} (u : E n → ℂ)
    (hu : ¬ Integrable u) : 𝓕 u = 0 := by
  funext y
  rw [Real.fourier_eq, integral_undef (by simpa only [Real.fourierIntegral_convergent_iff] using hu)]
  rfl

theorem half_sum {n : ℕ} (f : E n → ℝ) (hc : Continuous f) (hr : Radial f)
    (hf : Integrable (lift f)) (hF : Integrable (𝓕 (lift f))) (x : E n)
    (v : f x = 1) (w : 𝓕 (lift f) x = 7) :
    let g := lift f
    let a := fun y => (g y + 𝓕 g y)/2
    let b := fun y => (g y - 𝓕 g y)/2
    𝓕 a = a ∧ 𝓕 b = -b ∧ g = a + b ∧ a x = 4 ∧ b x = -3 ∧ 𝓕 b x = 3 ∧
    ∀ a' b' : E n → ℂ, 𝓕 a' = a' → 𝓕 b' = -b' → g = a' + b' → a' = a ∧ b' = b := by
  intro g a b
  have cg : Continuous g := by unfold g lift; fun_prop
  have inv : 𝓕 (𝓕 g) = g := by
    funext y
    have eq := hf.fourierInv_fourier_eq hF (cg.continuousAt (x := -y))
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at eq
    exact eq.trans (congrArg Complex.ofReal (hr _ _ (norm_neg y)))
  have ha : 𝓕 a = a := by
    have ea : a = (1/2 : ℂ) • g + (1/2 : ℂ) • 𝓕 g := by
      funext y
      simp [a]
      ring
    rw [ea, Split.linear _ _ _ _ hf hF, inv, add_comm]
  have hb : 𝓕 b = -b := by
    have eb : b = (1/2 : ℂ) • g + (-1/2 : ℂ) • 𝓕 g := by
      funext y
      simp [b]
      ring
    rw [eb, Split.linear _ _ _ _ hf hF, inv]
    funext y
    simp
    ring
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, ?_⟩
  · funext y
    simp [a,b]
    ring
  · norm_num [a,g,lift,v,w]
  · norm_num [b,g,lift,v,w]
  · rw [hb]
    norm_num [b,g,lift,v,w]

  · intro a' b' ha' hb' split
    have ia : Integrable a' := by
      by_contra hn
      have hh := Fourier_zero_of_not_integrable a' hn
      rw [ha'] at hh
      subst a'
      exact hn (integrable_zero _ _ _)
    have ib : Integrable b' := by
      by_contra hn
      have hh := Fourier_zero_of_not_integrable b' hn
      rw [hb', neg_eq_zero] at hh
      subst b'
      exact hn (integrable_zero _ _ _)
    have hf' : 𝓕 g = a' - b' := by
      calc
        𝓕 g = 𝓕 (a' + b') := congrArg FourierTransform.fourier split
        _ = 𝓕 a' + 𝓕 b' := by simpa using Split.linear a' b' 1 1 ia ib
        _ = a' - b' := by rw [ha', hb', sub_eq_add_neg]
    constructor
    · funext y
      change a' y = (g y + 𝓕 g y)/2
      rw [hf', split]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · funext y
      change b' y = (g y - 𝓕 g y)/2
      rw [hf', split]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Shapes
