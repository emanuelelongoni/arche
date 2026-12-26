import Arche.Lessons.FourierSeries.Wirtinger
import Arche.Lessons.FourierSeries.Fejer

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Unique

open MeasureTheory ComplexConjugate Real
open Arche.Lessons.FourierSeries Smooth
noncomputable section

def RealValued (f : F) := ∀ x, conj (f x) = f x

def shift (f : F) (t : ℝ) : F := ⟨fun x => f (x + (t : T)), by fun_prop⟩

lemma shifted (f : F) (t : ℝ) (n : ℤ) :
    a (shift f t) n = a f n * e n (t : T) := by
  change (∫ x, e (-n) x * f (x + (t : T)) ∂μ) = (∫ x, e (-n) x * f x ∂μ) * _
  rw [← integral_add_right_eq_self (fun x => e (-n) x * f x) (t : T), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [show e (-n) x = e (-n) (x+(t : T)) * e n (t : T) by
    simpa only [add_sub_cancel_right, neg_neg] using Fejer.charSub (-n) (x+(t : T)) (t : T)]
  ring

lemma symmetry {f : F} (hf : RealValued f) (n : ℤ) : a f (-n) = conj (a f n) := by
  simp only [a,AddCircle.fourierCoeff,smul_eq_mul,← integral_conj,map_mul,hf,
    AddCircle.fourier_neg,starRingEnd_self_apply]

def cosine (n : ℤ) : F := (1/2 : ℂ) • e n + (1/2 : ℂ) • e (-n)
def sine : F := (-Complex.I/2) • e 2 + (Complex.I/2) • e (-2)

lemma cos_eq (n : ℤ) (x : ℝ) :
    cosine n (x : T) = (Real.cos (2 * π * n * x) : ℂ) := by
  simp only [cosine,e,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,Complex.ofReal_cos,Complex.cos]
  push_cast
  ring_nf

lemma sin_eq (x : ℝ) : sine (x : T) = (Real.sin (4 * π * x) : ℂ) := by
  simp only [sine,e,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,Complex.ofReal_sin,Complex.sin]
  push_cast
  ring_nf

lemma cos_real (n) : RealValued (cosine n) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ t => change conj (cosine n (t : T)) = _; rw [cos_eq,Complex.conj_ofReal]; rfl

lemma missing (f : F) (k : ℤ) (hk : k ≠ -k) (u v : ℂ) (hf : f = u • e k + v • e (-k)) :
    ∀ n, n ≠ k → n ≠ -k → a f n = 0 :=
  (Wirtinger.modes f k (-k) hk).mpr ⟨u,v,hf⟩

theorem what_determines_f :
    (∀ f g : F, RealValued f → RealValued g → (∀ n, 0 ≤ n → a f n = a g n) → f = g) ∧
    (RealValued (cosine 5) ∧ cosine 5 ≠ 0 ∧
      ∀ n, n ≠ 5 → n ≠ -5 → a (cosine 5) n = a 0 n) ∧
    ((∀ (f : F) (t : ℝ) (n : ℤ), ‖a (shift f t) n‖ = ‖a f n‖) ∧
      RealValued (cosine 1) ∧ RealValued (shift (cosine 1) (1/4)) ∧
      shift (cosine 1) (1/4) ≠ cosine 1) ∧
    (∀ f g : F, a (shift f (1/3)) = a (shift g (1/3)) → f = g) := by
  refine ⟨?_,⟨cos_real _,?_,?_⟩,⟨?_,cos_real _,?_,?_⟩,?_⟩
  · intro f g hf hg h
    apply Smooth.unique
    funext n
    rcases le_total 0 n with hn|hn
    · exact h n hn
    have e' := congrArg (starRingEnd ℂ) (h (-n) (by omega))
    simpa only [symmetry hf,symmetry hg,starRingEnd_self_apply] using e'
  · intro h
    have p := cos_eq 5 0
    rw [h] at p
    simp at p
  · intro n hn hm
    rw [missing (cosine 5) 5 (by decide) (1/2) (1/2) rfl n hn hm]
    simp [a,AddCircle.fourierCoeff]
  · intro f t n
    rw [shifted,norm_mul,Fejer.waveNorm,mul_one]
  · exact fun x => cos_real _ _
  · intro h
    have p := congrArg (fun f : F => f ((0 : ℝ) : T)) h
    change cosine 1 (((0 : ℝ) : T) + ((1/4 : ℝ) : T)) = cosine 1 ((0 : ℝ) : T) at p
    rw [← QuotientAddGroup.mk_add,cos_eq,cos_eq] at p
    norm_num [show 2 * π * (1/4) = π/2 by ring] at p
  · intro f g h
    apply Smooth.unique
    funext n
    have hn := congrFun h n
    rw [shifted,shifted] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [Fejer.waveNorm]; norm_num)) hn

theorem no_odd_shares :
    (∀ f : F, (∀ n, Odd n → a f n = 0) → ∀ x : T, f (x + ((1/2 : ℝ) : T)) = f x) ∧
    (RealValued sine ∧ (∀ n, Odd n → a sine n = 0) ∧
      (∃ x : T, sine (-x) ≠ sine x) ∧
      (∃ x : T, sine (x + ((1/4 : ℝ) : T)) ≠ sine x)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f h x
    suffices eq : shift f (1/2) = f from congrArg (fun g : F => g x) eq
    apply Smooth.unique
    funext n
    rw [shifted]
    rcases Int.even_or_odd n with ⟨k,hk⟩|hn
    · have hu : e n ((1/2 : ℝ) : T) = 1 := by
        rw [hk,e,AddCircle.fourier_coe_apply,← Complex.exp_int_mul_two_pi_mul_I k]
        congr 1
        push_cast
        ring
      rw [hu,mul_one]
    · rw [h n hn,zero_mul]
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | _ t => change conj (sine (t : T)) = _; rw [sin_eq,Complex.conj_ofReal]; rfl
  · intro n hn
    obtain ⟨k,hk⟩ := hn
    exact missing sine 2 (by decide) (-Complex.I/2) (Complex.I/2) rfl n (by omega) (by omega)
  · refine ⟨((1/8 : ℝ) : T),?_⟩
    rw [← QuotientAddGroup.mk_neg,sin_eq,sin_eq,show 4*π* -(1/8) = -(π/2) by ring,
      show 4*π*(1/8) = π/2 by ring]
    norm_num
  · refine ⟨((1/8 : ℝ) : T),?_⟩
    rw [← QuotientAddGroup.mk_add,sin_eq,sin_eq,show 4*π*(1/8 + 1/4) = π/2 + π by ring,
      show 4*π*(1/8) = π/2 by ring,Real.sin_add_pi]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Unique
