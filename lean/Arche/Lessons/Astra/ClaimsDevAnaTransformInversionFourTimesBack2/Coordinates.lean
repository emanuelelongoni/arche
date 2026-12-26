import Arche.Lessons.Transform.Hermite

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Coordinates
open Arche.Lessons.Transform.Hermite
open MeasureTheory FourierTransform Real
open scoped FourierTransform
noncomputable section

lemma eigen (n : ℕ) (x : ℝ) : 𝓕 (h n) x = (-Complex.I)^n * h n x :=
  (ladder n).2.2.2.2.1 x

lemma nontrivial (n : ℕ) : ∃ x, h n x ≠ 0 := by
  by_contra! hz
  have eq := (ladder n).2.2.2.2.2.2 n
  have p : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have q : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have r : (↑(√2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [hz,zero_mul,integral_zero,ite_true] at eq
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) p)) q) r) eq.symm

lemma integrable (n : ℕ) : Integrable (h n) := by
  obtain ⟨x,hx⟩ := nontrivial n
  have hn : 𝓕 (h n) x ≠ 0 := by
    rw [eigen]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) hx
  rw [Real.fourier_eq] at hn
  by_contra hh
  exact hn (integral_undef (by rw [Real.fourierIntegral_convergent_iff]; exact hh))

lemma add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g := by
  funext x
  simp only [Pi.add_apply, Real.fourier_eq, smul_add]
  rw [integral_add]
  · rwa [Real.fourierIntegral_convergent_iff]
  · rwa [Real.fourierIntegral_convergent_iff]

lemma scale (a : ℂ) (f : ℝ → ℂ) : 𝓕 (a • f) = a • 𝓕 f := by
  funext x
  simp only [Pi.smul_apply, Real.fourier_eq]
  rw [← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => smul_comm _ _ _

lemma parity (n : ℕ) (x : ℝ) : h n (-x) = (-1 : ℂ)^n * h n x := by
  have en : 𝓕 (h n) = (-Complex.I)^n • h n := funext (eigen n)
  have ci : Continuous (h n) := by
    rw [funext (ladder n).2.2.2.1]
    fun_prop
  have fi : Integrable (𝓕 (h n)) := en.symm ▸ (integrable n).smul ((-Complex.I)^n)
  have inv := (integrable n).fourierInv_fourier_eq fi (ci.continuousAt (x := -x))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, en, scale, Pi.smul_apply, smul_eq_mul,
    eigen, ← mul_assoc, ← mul_pow, neg_mul_neg, ← sq, Complex.I_sq] at inv
  exact inv.symm

def mix (a b c : ℂ) := a • h 0 + b • h 1 + c • h 2

lemma once (a b c : ℂ) : 𝓕 (mix a b c) = mix a (-Complex.I*b) (-c) := by
  unfold mix
  rw [add (((integrable 0).smul a).add ((integrable 1).smul b)) ((integrable 2).smul c),
    add ((integrable 0).smul a) ((integrable 1).smul b),scale,scale,scale]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eigen,neg_sq,Complex.I_sq]
  ring

lemma twice (a b c : ℂ) : 𝓕 (𝓕 (mix a b c)) = mix a (-b) c := by
  rw [once,once,neg_neg,← mul_assoc,neg_mul_neg,← sq,Complex.I_sq,neg_one_mul]

lemma unique {a b c a' b' c' : ℂ} (eq : mix a b c = mix a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have e₁ := (once a b c).symm.trans ((congrArg (fun f : ℝ → ℂ => 𝓕 f) eq).trans (once a' b' c'))
  have e₂ := (twice a b c).symm.trans
    ((congrArg (fun f : ℝ → ℂ => 𝓕 (𝓕 f)) eq).trans (twice a' b' c'))
  have eb : b = b' := by
    obtain ⟨x,hx⟩ := nontrivial 1
    have e := congrFun eq x
    have d := congrFun e₂ x
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e d
    apply mul_right_cancel₀ hx
    linear_combination e / 2 - d / 2
  subst b'
  have ea : a = a' := by
    obtain ⟨x,hx⟩ := nontrivial 0
    have e := congrFun eq x
    have d := congrFun e₁ x
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e d
    apply mul_right_cancel₀ hx
    linear_combination e / 2 + d / 2
  subst a'
  obtain ⟨x,hx⟩ := nontrivial 2
  have e := congrFun eq x
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_right_inj] at e
  exact ⟨rfl,rfl,mul_right_cancel₀ hx e⟩

theorem coordinates (a b c : ℂ) :
    𝓕 (𝓕 (mix 1 2 3)) = mix a b c ↔ a = 1 ∧ b = -2 ∧ c = 3 := by
  rw [twice]
  constructor
  · exact fun eq => unique eq.symm
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Coordinates
