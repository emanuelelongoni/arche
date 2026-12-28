import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation2.Waves

open MeasureTheory Real Filter
open scoped ComplexConjugate
noncomputable section

abbrev T := AddCircle (2 * π)
local instance period : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev μ : Measure T := AddCircle.haarAddCircle
abbrev X := Lp ℂ 2 μ

structure Rule where
  h : ℝ
  indices : Finset ℤ
  a : ℤ → ℂ

def shift (b : ℝ) : X →ₗᵢ[ℂ] X :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right μ ((-b : ℝ) : T))

def S (r : Rule) : X →L[ℂ] X :=
  ∑ m ∈ r.indices, r.a m • (shift (m*r.h)).toContinuousLinearMap

def g (r : Rule) (θ : ℝ) : ℂ :=
  ∑ m ∈ r.indices, r.a m * Complex.exp (-Complex.I * m * θ)

abbrev basis : HilbertBasis ℤ ℂ X := AddCircle.fourierBasis

def phase (j : ℤ) (b : ℝ) : ℂ := Complex.exp (-Complex.I * j * b)

/-- Fourier basis functions are the pure waves in the given coordinates. -/
theorem wave (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (x : T) = Complex.exp (Complex.I * j * x) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

lemma wave_ae (j : ℤ) : ⇑(basis j) =ᵐ[μ] ⇑(AddCircle.fourier j) := by
  rw [basis, AddCircle.coe_fourierBasis]
  exact AddCircle.coeFn_fourierLp 2 j

lemma shift_wave (j : ℤ) (b : ℝ) : shift b (basis j) = phase j b • basis j := by
  apply Lp.ext
  have mp := measurePreserving_add_right μ ((-b : ℝ) : T)
  refine (Lp.coeFn_compMeasurePreserving (basis j) mp).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul (phase j b) (basis j)).symm
  filter_upwards [wave_ae j, mp.quasiMeasurePreserving.tendsto_ae.eventually (wave_ae j)]
    with x hx hy
  change basis j (x + ((-b : ℝ) : T)) = phase j b * basis j x
  rw [hy,hx]
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  change AddCircle.fourier j ((t:T) + ((-b : ℝ) : T)) = phase j b * AddCircle.fourier j (t:T)
  rw [← AddCircle.coe_add,wave,wave,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma shift_coeff (j : ℤ) (b : ℝ) (v : X) :
    inner ℂ (basis j) (shift b v) = phase j b * inner ℂ (basis j) v := by
  have e := (shift b).inner_map_map (basis j) v
  rw [shift_wave, inner_smul_left] at e
  have mod : ‖phase j b‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  rw [← e, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,mod]
  simp

lemma apply_S (r : Rule) (v : X) :
    S r v = ∑ m ∈ r.indices, r.a m • shift (m*r.h) v := by
  simp [S]

lemma phase_mul (r : Rule) (m j : ℤ) :
    phase j (m*r.h) = Complex.exp (-Complex.I * m * (↑((j:ℝ)*r.h) : ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem eigen (r : Rule) (j : ℤ) : S r (basis j) = g r (j*r.h) • basis j := by
  rw [apply_S,g,Finset.sum_smul]
  simp only [shift_wave,smul_smul,phase_mul]

lemma power (r : Rule) (n : ℕ) (j : ℤ) :
    (S r ^ n) (basis j) = (g r (j*r.h)) ^ n • basis j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change S r ((S r ^ n) (basis j)) = _
    rw [ih,map_smul,eigen,smul_smul,mul_comm _ (g r (j*r.h))]

lemma coefficients (r : Rule) (n : ℕ) (v : X) (j : ℤ) :
    basis.repr ((S r ^ n) v) j = g r (j*r.h) ^ n * basis.repr v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc, ← ih]
    change basis.repr (S r ((S r ^ n) v)) j = _
    rw [apply_S,HilbertBasis.repr_apply_apply,inner_sum,HilbertBasis.repr_apply_apply,g,Finset.sum_mul]
    simp only [inner_smul_right,shift_coeff,phase_mul,mul_assoc]

lemma parseval (v : X) : HasSum (fun j => ‖basis.repr v j‖ ^ 2) (‖v‖ ^ 2) := by
  have e : HasSum (fun j => ‖basis.repr v j‖ ^ 2) (‖basis.repr v‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (basis.repr v)
    simp
  simpa using e

lemma stencil (r : Rule) (v : X) :
    ∀ᵐ x ∂μ, S r v x = ∑ m ∈ r.indices, r.a m * v (x - (↑((m:ℝ)*r.h) : T)) := by
  rw [apply_S]
  have term (m : ℤ) : ∀ᵐ x ∂μ, (r.a m • shift (m*r.h) v : X) x =
      r.a m * v (x - (↑((m:ℝ)*r.h) : T)) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    have mp := measurePreserving_add_right μ ((-((m:ℝ)*r.h) : ℝ) : T)
    filter_upwards [Lp.coeFn_compMeasurePreserving v mp] with x hx
    change shift (m*r.h) v x = v (x + (↑(-((m:ℝ)*r.h)) : T)) at hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, AddCircle.coe_neg,sub_eq_add_neg]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr term] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => hx m

/-- Parseval after applying the rule n times. -/
theorem sum_squares (r : Rule) (n : ℕ) (v : X) :
    HasSum (fun j : ℤ => (‖g r (j*r.h)‖ ^ n)^2 * ‖basis.repr v j‖^2)
      (‖(S r ^ n) v‖^2) := by
  simpa only [coefficients,norm_mul,norm_pow,mul_pow] using parseval ((S r ^ n) v)

/-- Every wave realizes its own factor. Parseval bounds all inputs by any upper
bound on those factors, even if the supremum is never attained. -/
theorem norm_lub (r : Rule) (n : ℕ) :
    IsLUB (Set.range fun j : ℤ => ‖g r (j*r.h)‖ ^ n) ‖S r ^ n‖ := by
  constructor
  · rintro _ ⟨j,rfl⟩
    have e := (S r ^ n).le_opNorm (basis j)
    rwa [power,norm_smul,norm_pow,basis.orthonormal.norm_eq_one,mul_one,mul_one] at e
  · intro M upper
    have h (j : ℤ) : ‖g r (j*r.h)‖ ^ n ≤ M := upper ⟨j,rfl⟩
    have pos : 0 ≤ M := le_trans (by positivity) (h 0)
    apply ContinuousLinearMap.opNorm_le_bound _ pos
    intro v
    have bound := hasSum_le (fun j => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (h j) 2) (sq_nonneg _))
      (sum_squares r n v) ((parseval v).mul_left (M^2))
    rw [← mul_pow] at bound
    exact le_of_sq_le_sq bound (by positivity)

def PartA : Prop :=
  (∀ (j : ℤ) (x : ℝ), AddCircle.fourier j (x : T) = Complex.exp (Complex.I * j * x)) ∧
  (∀ j, ⇑(basis j) =ᵐ[μ] ⇑(AddCircle.fourier j)) ∧
  ∀ r : Rule,
    (∀ v, ∀ᵐ x ∂μ, S r v x = ∑ m ∈ r.indices, r.a m * v (x - (↑((m:ℝ)*r.h) : T))) ∧
    (∀ j : ℤ, S r (basis j) = g r (j*r.h) • basis j) ∧
    (∀ n : ℕ, IsLUB (Set.range fun j : ℤ => ‖g r (j*r.h)‖ ^ n) ‖S r ^ n‖)

theorem certificate : PartA :=
  ⟨wave, wave_ae, fun r => ⟨stencil r,eigen r,norm_lub r⟩⟩

end
end Arche.Lessons.Astra.AnaGridComputation2.Waves
