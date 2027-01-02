import Arche.Lessons.FourierSeries.Unique
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Shift
open Arche.Lessons.FourierSeries Arche.Lessons.FourierSeries.Bessel
open Arche.Lessons.FourierSeries.Fejer MeasureTheory
open scoped Real ComplexConjugate
noncomputable section

def rot (f : F) (b : T) : F := ⟨fun x => f (x+b), by fun_prop⟩
def eigen (f : F) (b : ℝ) (c : ℂ) := ∀ x : T, f (x + (b:T)) = c * f x

lemma translate (f : F) (b : T) (n : ℤ) :
    a (rot f b) n = e n b * a f n := by
  simp only [a,AddCircle.fourierCoeff,rot,ContinuousMap.coe_mk,smul_eq_mul]
  rw [← integral_add_right_eq_self _ (-b)]
  simp only [← sub_eq_add_neg,sub_add_cancel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change e (-n) (x-b) * f x = e n b * (e (-n) x * f x)
  rw [charSub,neg_neg]
  ring

lemma criterion (f : F) (b : ℝ) (c : ℂ) :
    eigen f b c ↔ ∀ n, a f n ≠ 0 → e n b = c := by
  have id (n : ℤ) : a (c • f) n = c * a f n :=
    AddCircle.fourierCoeff_const_mul f c n
  constructor
  · intro h n hn
    have eq : rot f b = c • f := ContinuousMap.ext h
    exact mul_right_cancel₀ hn (by rw [← translate,eq,id])
  · intro h
    have eq : rot f b = c • f := by
      apply Unique.averages
      funext n
      rw [translate,id]
      by_cases hn : a f n = 0
      · simp [hn]
      · rw [h n hn]
    exact fun x => DFunLike.congr_fun eq x

lemma same (b : ℝ) (n m : ℤ) : e n b = e m b ↔ ∃ k : ℤ, ((n-m:ℤ):ℝ) * b = k := by
  have hn : e m b ≠ 0 := norm_ne_zero_iff.mp (by rw [waveNorm]; norm_num)
  have iff : e n b = e m b ↔ e (n-m) b = 1 := by
    conv_rhs => rw [← mul_left_inj' hn,one_mul]
    rw [show e (n-m) b * e m b = e n b by
      simp only [e,← AddCircle.fourier_add,sub_add_cancel]]
  rw [iff,e,AddCircle.fourier_coe_apply,Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  conv_rhs => rw [← Complex.ofReal_inj,← mul_right_inj' h]
  push_cast
  constructor <;> intro eq <;> linear_combination eq

theorem certificate (f : F) (hf : f ≠ 0) :
    (∀ (b : ℝ) (c : ℂ), Irrational b → eigen f b c →
      ∃ m : ℤ, c = e m b ∧ f = a f m • e m) ∧
    ((∃ c : ℂ, eigen f (1/3) c) ↔
      ∃ m : ℤ, ∀ n, a f n ≠ 0 → (3 : ℤ) ∣ n-m) := by
  have nz : ∃ m, a f m ≠ 0 := by
    by_contra! h
    exact hf (Unique.averages f 0 (by funext n; rw [h]; simp [a,AddCircle.fourierCoeff]))
  obtain ⟨m,hm⟩ := nz
  constructor
  · intro b c irr eig
    have cond := (criterion f b c).mp eig
    refine ⟨m,(cond m hm).symm,Unique.averages _ _ ?_⟩
    funext n
    change a f n = AddCircle.fourierCoeff (fun x => a f m * e m x) n
    rw [AddCircle.fourierCoeff_const_mul,e,AddCircle.fourierCoeff_fourier]
    by_cases eq : n = m
    · simp [eq]
    have zero : a f n = 0 := by
      by_contra hn
      obtain ⟨k,hk⟩ := (same b n m).mp ((cond n hn).trans (cond m hm).symm)
      exact (irr.intCast_mul (sub_ne_zero.mpr eq)).ne_int k hk
    simp [zero,Pi.single_eq_of_ne eq]
  · have third (n j : ℤ) : e n ((1/3:ℝ):T) = e j ((1/3:ℝ):T) ↔ (3:ℤ) ∣ n-j := by
      rw [same]
      constructor
      · rintro ⟨k,h⟩
        refine ⟨k,?_⟩
        exact_mod_cast (show ((n-j:ℤ):ℝ) = 3*k by linarith)
      · rintro ⟨k,h⟩
        exact ⟨k,by rw [h]; push_cast; ring⟩
    constructor
    · rintro ⟨c,h⟩
      have cond := (criterion _ _ _).mp h
      exact ⟨m,fun n hn => (third n m).mp ((cond n hn).trans (cond m hm).symm)⟩
    · rintro ⟨j,h⟩
      exact ⟨e j ((1/3:ℝ):T),(criterion _ _ _).mpr (fun n hn => (third n j).mpr (h n hn))⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Shift
