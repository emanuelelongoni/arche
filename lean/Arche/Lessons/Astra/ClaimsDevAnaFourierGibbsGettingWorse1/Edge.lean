import Arche.Lessons.FourierPointwise.Gibbs

open Filter Topology MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Edge

structure Square (q : ℝ → ℂ) : Prop where
  per : Function.Periodic q 1
  left : ∀ x ∈ Set.Ioo (0 : ℝ) (1/2), q x = 1
  right : ∀ x ∈ Set.Ioo (1/2 : ℝ) 1, q x = -1

variable {q : ℝ → ℂ}

lemma segment {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℂ} (hg : Continuous g)
    (e : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h]
    exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx => (e x hx).symm) measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo e

lemma splitInt (hq : Square q) (F : ℂ → ℝ → ℂ) (hc : ∀ z, Continuous (F z)) :
    IntervalIntegrable (fun x => F (q x) x) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, F (q x) x) =
      (∫ x in (0:ℝ)..1/2, F 1 x) + ∫ x in (1/2:ℝ)..1, F (-1) x := by
  obtain ⟨a,ea⟩ := segment (f := fun x => F (q x) x) (show (0:ℝ) ≤ 1/2 by norm_num)
    (hc 1) (fun x hx => by rw [hq.left x hx])
  obtain ⟨b,eb⟩ := segment (f := fun x => F (q x) x) (show (1/2:ℝ) ≤ 1 by norm_num)
    (hc (-1)) (fun x hx => by rw [hq.right x hx])
  exact ⟨a.trans b, by rw [← intervalIntegral.integral_add_adjacent_intervals a b,ea,eb]⟩

lemma sqInt (hq : Square q) : IntervalIntegrable (fun x => q x ^ 2) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, q x ^ 2) = 1 := by
  obtain ⟨a,b⟩ := splitInt hq (fun z _ => z^2) (by intro; fun_prop)
  exact ⟨a,by rw [b]; norm_num [intervalIntegral.integral_const]⟩

lemma coef (hq : Square q) (m : ℤ) :
    coeff q m = 2 * (∫ x in (0:ℝ)..1/2, wave (-m) x) - (if m = 0 then 1 else 0) := by
  have a := (splitInt hq (fun z x => z * wave (-m) x) (by intro; fun_prop)).2
  rw [coeff,a]
  have b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((wave_cont (-m)).intervalIntegrable 0 (1/2)) ((wave_cont (-m)).intervalIntegrable (1/2) 1)
  rw [wave_mean] at b
  simp only [one_mul,neg_mul,intervalIntegral.integral_neg,neg_eq_zero] at b ⊢
  rw [← b]; ring

lemma cz (hq : Square q) : coeff q 0 = 0 := by
  rw [coef hq]; norm_num [intervalIntegral.integral_const]

lemma cn (hq : Square q) (m : ℤ) (hm : m ≠ 0) :
    coeff q m = 2 * (Complex.exp (-m * (π * Complex.I)) - 1) /
      (2 * π * Complex.I * (-m)) := by
  have hc : (2 * π * Complex.I * ((-m : ℤ) : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero, hm]
  rw [coef hq]
  unfold wave
  rw [integral_exp_mul_complex hc]
  simp only [hm,ite_false,sub_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    Int.cast_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,mul_div_assoc']
  ring_nf

lemma even (hq : Square q) (i : ℤ) : coeff q (2*i) = 0 := by
  by_cases a : i = 0
  · simpa [a] using cz hq
  rw [cn hq _ (by omega)]
  push_cast
  rw [show -(2*(i:ℂ)) * (π * Complex.I) = (↑(-i : ℤ) : ℂ) * (2 * π * Complex.I) by
    push_cast; ring,Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma odd (hq : Square q) (i : ℤ) :
    coeff q (2*i+1) = 2/(π * Complex.I * (2*i+1)) := by
  rw [cn hq _ (by omega)]
  push_cast
  rw [show -(2*(i:ℂ)+1) * (π * Complex.I) =
    (↑(-i-1 : ℤ) : ℂ) * (2 * π * Complex.I) + (π * Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I]
  have nz : 2*(i:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*i+1 ≠ 0 by omega)
  have np : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma ocoeff (hq : Square q) (i : ℕ) :
    coeff q (2*i+1) = 2/(π * Complex.I * (2*i+1)) ∧
    coeff q (-(2*i+1)) = -(2/(π * Complex.I * (2*i+1))) := by
  refine ⟨by simpa using odd hq i,?_⟩
  rw [show -(2*(i:ℤ)+1) = 2*(-i-1)+1 by ring,odd hq]
  push_cast
  rw [show 2*(-(i:ℂ)-1)+1 = -(2*i+1) by ring,mul_neg,div_neg]

lemma pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), f i =
    ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

lemma odds (f : ℤ → ℂ) (hf : ∀ i : ℤ, f (2*i) = 0) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.Icc (-((2*n-1:ℕ):ℤ)) ((2*n-1:ℕ):ℤ), f i =
      ∑ i ∈ Finset.range n, (f (2*i+1) + f (-(2*i+1))) := by
  let g (k : ℕ) := f (k+1) + f (-(k+1))
  have he (k : ℕ) : g (2*k+1) = 0 := by
    unfold g
    push_cast
    rw [show 2*(k:ℤ)+1+1 = 2*(k+1) by ring,← mul_neg,hf,hf,add_zero]
  have eq : ∑ i ∈ Finset.range (2*n), g i = ∑ i ∈ Finset.range (2*n-1), g i := by
    conv_lhs => rw [show 2*n = (2*n-1)+1 by omega,Finset.sum_range_succ]
    rw [show 2*n-1 = 2*(n-1)+1 by omega,he,add_zero]
  have z : f 0 = 0 := by simpa using hf 0
  rw [pair,z,zero_add]
  change ∑ i ∈ Finset.range (2*n-1), g i = _
  rw [← eq,pairs]
  simp only [he,add_zero]
  simp [g]

def p (n : ℕ) (x : ℝ) : ℝ :=
  4/π * ∑ i ∈ Finset.range n, Real.sin (2*π*(2*i+1)*x)/(2*i+1)

lemma formula (hq : Square q) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    S q (2*n-1) x = p n x := by
  rw [S,odds _ (fun i => by rw [even hq,zero_mul]) _ hn,p,Finset.mul_sum]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ocoeff hq i).1,(ocoeff hq i).2,wave_trig,wave_trig]
  push_cast
  rw [show 2*π*(-(2*(i:ℂ)+1))*x = -(2*π*(2*i+1)*x) by ring,Complex.cos_neg,Complex.sin_neg]
  have nz : 2*(i:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*i+1 ≠ 0 by omega)
  have np : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma scale (n : ℕ) (x : ℝ) : p n x = 4 * s (2*n) x - 2 * s n (2*x) := by
  simp only [p,s,sines,pairs,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [show 2*(i:ℝ)+1+1 = 2*(i+1) by ring,
    show 2*π*(2*(i+1:ℝ))*x = 2*π*(i+1)*(2*x) by ring]
  field_simp
  ring

lemma limit (first : Tendsto (fun N : ℕ => s N (1/(2*N))) atTop (𝓝 G)) :
    Tendsto (fun n : ℕ => p n (1/(4*n))) atTop (𝓝 (2*G)) := by
  have e : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have a := ((first.comp e).const_mul 4).sub (first.const_mul 2)
  rw [show 4*G-2*G = 2*G by ring] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,scale,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2*(2*(n:ℝ)) = 4*n by ring,show 2*(1/(4*(n:ℝ))) = 1/(2*n) by ring]

lemma cont (q : ℝ → ℂ) (N : ℕ) : Continuous (S q N) := by unfold S; fun_prop

lemma product (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (q : ℝ → ℂ) (N : ℕ) :
    (∫ x in (0:ℝ)..1, f x * S q N x) =
      ∑ j ∈ Finset.Icc (-(N:ℤ)) N, coeff q j * coeff f (-j) := by
  simp only [S,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ => hf.mul_continuousOn (by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff,neg_neg,← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

lemma project (q : ℝ → ℂ) (N : ℕ) (j : ℤ) (hj : j ∈ Finset.Icc (-(N:ℤ)) N) :
    coeff (S q N) (-j) = coeff q (-j) := by
  simp only [coeff,S,Finset.sum_mul,neg_neg]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [mul_assoc,wave_mul,intervalIntegral.integral_const_mul,wave_mean]
  rw [Finset.sum_eq_single_of_mem (-j) (by rw [Finset.mem_Icc] at hj ⊢; omega)]
  · simp [coeff]
  · intro i _ ne
    simp [show i+j ≠ 0 by omega]

lemma energy (hq : Square q) (N : ℕ) :
    (∫ x in (0:ℝ)..1, (q x - S q N x)^2) =
      1 - ∑ i ∈ Finset.Icc (-(N:ℤ)) N, coeff q i * coeff q (-i) := by
  have h := (splitInt hq (fun z _ => z) (fun _ => continuous_const)).1
  have sc := cont q N
  have same : (∫ x in (0:ℝ)..1, S q N x * S q N x) =
      ∫ x in (0:ℝ)..1, q x * S q N x := by
    rw [product _ (sc.intervalIntegrable _ _), product _ h]
    exact Finset.sum_congr rfl fun j hj => by rw [project q N j hj]
  have qi := h.mul_continuousOn (g := S q N) sc.continuousOn
  have si := (sc.mul sc).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have e (x : ℝ) : (q x - S q N x)^2 =
      (q x ^ 2 - q x * S q N x) - (q x * S q N x - S q N x * S q N x) := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((sqInt hq).1.sub qi) (qi.sub si),
    intervalIntegral.integral_sub (sqInt hq).1 qi,
    intervalIntegral.integral_sub qi si,same,sub_self,sub_zero,(sqInt hq).2,product q h]

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Edge
end
