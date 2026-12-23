import Mathlib

open Complex Finset
noncomputable section
namespace Arche.Lessons.Conformal.Weierstrass

def exponent (n : ℕ) (z : ℂ) := ∑ k ∈ range n, z^(k+1) / ((k:ℂ)+1)
def E (n : ℕ) (z : ℂ) := (1-z) * exp (exponent n z)

private lemma derivativeExponent (n : ℕ) (z : ℂ) :
    HasDerivAt (exponent n) (∑ k ∈ range n, z^k) z := by
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pow (i+1) z).div_const ((i:ℂ)+1)) using 1
  push_cast
  field_simp [show (i:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i]

/-- ana.conformal.weierstrass.proof, step 1. Derivative of the deviation. -/
theorem derivative (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => 1 - E n w) (z^n * exp (exponent n z)) z := by
  have h := (((hasDerivAt_id' z).const_sub 1).mul (derivativeExponent n z).cexp).const_sub 1
  unfold E
  convert h using 1
  linear_combination exp (exponent n z) * (mul_geom_sum z n).symm

def factor (n : ℕ) (a z : ℂ) := if a = 0 then z else E n (z/a)

private lemma entire (n : ℕ) (a : ℂ) : Differentiable ℂ (factor n a) := by
  by_cases h : a = 0
  · subst a; rw [show factor n 0 = id by ext; simp [factor]]; exact differentiable_id
  have d : Differentiable ℂ (exponent n) := fun z => (derivativeExponent n z).differentiableAt
  unfold factor E
  simp only [h,↓reduceIte]
  fun_prop

private lemma zeros (n : ℕ) (a z : ℂ) : factor n a z = 0 ↔ z = a := by
  by_cases h : a = 0
  · simp [factor,h]
  simp [factor,h,E,Complex.exp_ne_zero,sub_eq_zero,eq_comm (a := (1:ℂ)),div_eq_one_iff_eq h]

private lemma simple (n : ℕ) (a z : ℂ) :
    analyticOrderAt (factor n a) z = if z = a then 1 else 0 := by
  split
  next h =>
    subst z
    by_cases ha : a = 0
    · subst a
      rw [show factor n 0 = id by ext; simp [factor]]; exact analyticOrderAt_id
    apply ((entire n a).analyticAt a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      ((zeros n a a).mpr rfl)
    have de := (derivativeExponent n (a/a)).comp (h := fun w : ℂ => w / a) a ((hasDerivAt_id' a).div_const a)
    have df := (((hasDerivAt_id' a).div_const a).const_sub 1).mul de.cexp
    have e : factor n a = fun z => (1-z/a) * exp (exponent n (z/a)) := by
      ext z; simp [factor,ha,E]
    rw [e]
    have hdf := df.deriv
    simp only [Function.comp_def,div_self ha,sub_self,zero_mul,add_zero] at hdf
    erw [hdf]
    simp [ha,Complex.exp_ne_zero]
  next h => exact analyticOrderAt_eq_zero.mpr (.inr (mt (zeros n a z).mp h))

def F (a : ℕ → ℂ) (N : ℕ) (z : ℂ) := ∏ i ∈ range N, factor i (a i) z

private lemma hol (a : ℕ → ℂ) (N : ℕ) : Differentiable ℂ (F a N) :=
  by unfold F; have := entire; fun_prop

/-- ana.conformal.weierstrass.proof, finite sequences. Each occurrence
of zero contributes a factor z, so these factors together give z^m. -/
theorem finiteSequence (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (F a N) ∧
    (∀ z, F a N z = 0 ↔ ∃ i < N, z = a i) ∧
    (∀ z, analyticOrderAt (F a N) z = ∑ i ∈ range N, if z = a i then 1 else 0) := by
  refine ⟨hol a N,fun z => by simp [F,prod_eq_zero_iff,zeros],?_⟩
  intro z
  induction N with
  | zero => simp [F,analyticOrderAt_eq_zero]
  | succ N ih =>
    have e : F a (N+1) = F a N * factor N (a N) := by
      ext w; simp [F,prod_range_succ]
    rw [e,analyticOrderAt_mul ((hol a N).analyticAt z) ((entire N (a N)).analyticAt z),
      ih,simple,sum_range_succ]

end Arche.Lessons.Conformal.Weierstrass
