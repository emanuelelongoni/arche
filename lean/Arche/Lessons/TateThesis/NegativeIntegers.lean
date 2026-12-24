import Arche.Lessons.TateThesis.RationalField
import Arche.Lessons.ExplicitFormula.Continuation
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Zeros of the zeta function at the negative integers

x.nt.tate.negative-integers.solution. Each pole of a Gamma factor needs a zero of `ζ_K`.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField
open scoped nonZeroDivisors
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.GammaFactors
open Arche.Lessons.TateThesis.Dedekind Arche.Lessons.TateThesis.Shared
open Arche.Lessons.DedekindZeta.Euler (term zeta_eq)
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.NegativeIntegers

variable {K : Type*} [Field K] [NumberField K]

/-! ### Step 1. The completed function -/

lemma mem_Om_neg {m : ℕ} (hm : 1 ≤ m) : (-(m : ℂ)) ∈ Om := by
  refine mem_Om.2 ⟨neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega)), fun h => ?_⟩
  have h1 := congrArg Complex.re h
  simp at h1
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Step 1. The function `Λ_K` is not `0` at `-m`. It is holomorphic there by `diff_W'`. -/
theorem Lam_ne_zero {m : ℕ} (hm : 1 ≤ m) : W' (K := K) (-(m : ℂ)) ≠ 0 := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have h : W' (K := K) (-(m : ℂ)) = _ := W_symm (mem_Om_neg hm)
  have hs : 1 < (1 - -(m : ℂ)).re := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp; linarith
  have hs0 : (0 : ℝ) < (1 - -(m : ℂ)).re := by linarith
  rw [h, W_eq hs]
  refine mul_ne_zero (fun h => h0 ((Complex.cpow_eq_zero_iff _ _).1 h).1)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_))
      (pow_ne_zero _ (mul_ne_zero ?_ ?_))) (Arche.Lessons.DedekindZeta.Euler.ne_zero K hs))
  · exact fun h => pi_ne ((Complex.cpow_eq_zero_iff _ _).1 h).1
  · refine Complex.Gamma_ne_zero_of_re_pos ?_
    rw [Complex.div_ofNat_re]; linarith
  · exact fun h => two_pi_ne ((Complex.cpow_eq_zero_iff _ _).1 h).1
  · exact Complex.Gamma_ne_zero_of_re_pos hs0

/-! ### Step 2. The orders -/

/-- `1 / Γ` has a simple zero at `-n`. -/
lemma order_inv_Gamma (n : ℕ) :
    analyticOrderAt (fun s => (Complex.Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
  have h := Arche.Lessons.ExplicitFormula.Continuation.continuation.1.2.2.1 n
  have a : AnalyticAt ℂ (fun s => (Complex.Gamma s)⁻¹) (-(n : ℂ)) :=
    Complex.differentiable_one_div_Gamma.analyticAt _
  have h1 := a.meromorphicOrderAt_eq
  have h2 : meromorphicOrderAt (fun s => (Complex.Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
    have := meromorphicOrderAt_inv (f := Complex.Gamma) (x := -(n : ℂ))
    rw [h] at this
    exact this
  rw [h2] at h1
  generalize analyticOrderAt (fun s => (Complex.Gamma s)⁻¹) (-(n : ℂ)) = o at h1 ⊢
  cases o with
  | top => exact absurd h1 (by simp)
  | coe k => simpa using h1.symm

/-- `1 / Γ(s/2)` has a simple zero at `-m` for even `m` and no zero there for odd `m`. -/
lemma order_inv_Gamma_half (m : ℕ) :
    analyticOrderAt (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) (-(m : ℂ)) =
      if Even m then 1 else 0 := by
  have hg : AnalyticAt ℂ (fun s : ℂ => s / 2) (-(m : ℂ)) := by fun_prop
  have hg' : deriv (fun s : ℂ => s / 2) (-(m : ℂ)) ≠ 0 := by
    rw [deriv_div_const, deriv_id'']; norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := fun s => (Complex.Gamma s)⁻¹) hg hg'
  have e : (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) =
    (fun s => (Complex.Gamma s)⁻¹) ∘ fun s : ℂ => s / 2 := rfl
  rw [e, h]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [show -((k + k : ℕ) : ℂ) / 2 = -(k : ℂ) by push_cast; ring]
    exact order_inv_Gamma k
  · refine (Complex.differentiable_one_div_Gamma.analyticAt _).analyticOrderAt_eq_zero.2
      (inv_ne_zero (Complex.Gamma_ne_zero fun n hn => hm ⟨n, ?_⟩))
    have h1 : (m : ℂ) = ((n + n : ℕ) : ℂ) := by push_cast; linear_combination -2 * hn
    exact_mod_cast h1

/-- The powers of `|d|`, `π` and `2π`. -/
def C (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (D K : ℂ) ^ (-s / 2) * ((Real.pi : ℂ) ^ (s / 2)) ^ r₁ K * ((2 * Real.pi : ℂ) ^ (s - 1)) ^ r₂ K

lemma C_ne (s : ℂ) : C K s ≠ 0 := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  exact mul_ne_zero (mul_ne_zero (fun h => h0 ((Complex.cpow_eq_zero_iff _ _).1 h).1)
    (pow_ne_zero _ fun h => pi_ne ((Complex.cpow_eq_zero_iff _ _).1 h).1))
    (pow_ne_zero _ fun h => two_pi_ne ((Complex.cpow_eq_zero_iff _ _).1 h).1)

lemma differentiable_C : Differentiable ℂ (C K) := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have h1 : Differentiable ℂ fun s : ℂ => (D K : ℂ) ^ (-s / 2) :=
    (differentiable_id.neg.div_const 2).const_cpow (Or.inl h0)
  have h2 : Differentiable ℂ fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl pi_ne)
  have h3 : Differentiable ℂ fun s : ℂ => (2 * Real.pi : ℂ) ^ (s - 1) :=
    (differentiable_id.sub_const 1).const_cpow (Or.inl two_pi_ne)
  exact (h1.mul (h2.pow _)).mul (h3.pow _)

lemma zK_split {s : ℂ} (hs : s ∈ Om) : zK K s = (W' (K := K) s * C K s) *
    ((Complex.Gamma (s / 2))⁻¹ ^ r₁ K * (Complex.Gamma s)⁻¹ ^ r₂ K) := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have h1 : (D K : ℂ) ^ (s / 2) * (D K : ℂ) ^ (-s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ h0, neg_div, add_neg_cancel, Complex.cpow_zero]
  have h2 : (G₁ s)⁻¹ = (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
    rw [G₁, mul_inv, neg_div, Complex.cpow_neg, inv_inv]
  have h3 : (G₂ s)⁻¹ = (2 * Real.pi : ℂ) ^ (s - 1) * (Complex.Gamma s)⁻¹ := by
    rw [G₂, mul_inv, ← neg_sub s 1, Complex.cpow_neg, inv_inv]
  rw [zK_eq (mem_Om.1 hs).1 (mem_Om.1 hs).2, mul_inv, ← inv_pow, ← inv_pow, h2, h3, mul_pow,
    mul_pow, W', C]
  linear_combination (-(W K s * (((Real.pi : ℂ) ^ (s / 2)) ^ r₁ K * (Complex.Gamma (s / 2))⁻¹ ^ r₁ K *
    (((2 * Real.pi : ℂ) ^ (s - 1)) ^ r₂ K * (Complex.Gamma s)⁻¹ ^ r₂ K)))) * h1

/-- Step 2. The order of `ζ_K` at `-m` is the number of the poles of the Gamma factors. -/
theorem order {m : ℕ} (hm : 1 ≤ m) : analyticOrderAt (zK K) (-(m : ℂ)) =
    (if Even m then r₁ K + r₂ K else r₂ K : ℕ) := by
  have hO := mem_Om_neg hm
  have a1 : AnalyticAt ℂ (W' (K := K)) (-(m : ℂ)) :=
    diff_W'.analyticAt (isOpen_Om.mem_nhds hO)
  have a2 : AnalyticAt ℂ (C K) (-(m : ℂ)) := differentiable_C.analyticAt _
  have a3 : AnalyticAt ℂ (fun s => (Complex.Gamma s)⁻¹) (-(m : ℂ)) :=
    Complex.differentiable_one_div_Gamma.analyticAt _
  have a4 : AnalyticAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) (-(m : ℂ)) :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)).analyticAt _
  have e : zK K =ᶠ[𝓝 (-(m : ℂ))] (W' (K := K) * C K) *
      ((fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) ^ r₁ K * (fun s => (Complex.Gamma s)⁻¹) ^ r₂ K) := by
    filter_upwards [isOpen_Om.mem_nhds hO] with s hs using zK_split hs
  rw [analyticOrderAt_congr e, analyticOrderAt_mul (a1.mul a2) ((a4.pow _).mul (a3.pow _)),
    analyticOrderAt_mul (a4.pow _) (a3.pow _), analyticOrderAt_pow a4, analyticOrderAt_pow a3,
    order_inv_Gamma, order_inv_Gamma_half,
    (a1.mul a2).analyticOrderAt_eq_zero.2 (mul_ne_zero (Lam_ne_zero hm) (C_ne _))]
  split_ifs <;> simp

/-! ### Step 3. The value at `-1` -/

theorem value_ne_zero_iff : zK K (-1) ≠ 0 ↔ r₂ K = 0 := by
  have a : AnalyticAt ℂ (zK K) (-1) := differentiable_zK.analyticAt
    (isOpen_compl_singleton.mem_nhds (by norm_num))
  have h := order (K := K) le_rfl
  rw [Nat.cast_one, ite_eq_right (by decide)] at h
  rw [← a.analyticOrderAt_eq_zero, h]
  exact Nat.cast_eq_zero

/-- `r₂ = 0` means that all homomorphisms to `ℂ` have real values. -/
theorem real_iff : r₂ K = 0 ↔ ∀ φ : K →+* ℂ, ∀ x, (φ x).im = 0 := by
  rw [r₂, nrComplexPlaces_eq_zero_iff]
  constructor
  · intro h φ x
    exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun (h.complexEmbedding_isReal φ) x)
  · intro h
    refine ⟨fun v => ?_⟩
    rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff]
    exact RingHom.ext fun x => Complex.conj_eq_iff_im.2 (h _ x)

/-- The functional equation gives `ζ(-1) = -1/12`. -/
theorem value_rat : zK ℚ (-1) = -1 / 12 := by
  have hO : (-1 : ℂ) ∈ Om := by simpa using mem_Om_neg (m := 1) le_rfl
  have h := W_symm (K := ℚ) hO
  have h1 := RationalField.D_rat
  have h2 : W ℚ (-1) = W ℚ 2 := by
    rw [h1] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    rw [h]; congr 1; norm_num
  have g2 : G₁ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [G₁, div_self two_ne_zero, Complex.Gamma_one, neg_div, div_self two_ne_zero,
      Complex.cpow_neg_one, mul_one]
  have g1 : G₁ (-1) = -2 * Real.pi := by
    have e := Complex.Gamma_add_one (-1 / 2) (by norm_num)
    rw [show (-1 / 2 + 1 : ℂ) = 1 / 2 by norm_num, Complex.Gamma_one_half_eq] at e
    have e2 : Complex.Gamma (-1 / 2) = -2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      linear_combination 2 * e
    have e3 : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
      rw [← Complex.cpow_add _ _ pi_ne]; norm_num
    rw [G₁, e2, neg_neg]
    linear_combination (-2) * e3
  rw [zK_eq (mem_Om.1 hO).1 (mem_Om.1 hO).2, h2, W_eq (by norm_num), RationalField.r₁_rat,
    RationalField.r₂_rat, g1, g2, RationalField.zeta_rat (by norm_num), riemannZeta_two]
  have := pi_ne
  field_simp
  norm_num

/-- x.nt.tate.negative-integers.solution. The order of the zero of `ζ_K` at `-m` is `r₂` for odd
`m ≥ 1` and `r₁ + r₂` for even `m`. The number `ζ_K(-1)` is not `0` if and only if `r₂ = 0`, that
is, if all homomorphisms `K → ℂ` have real values. For the rational numbers it is `-1/12`. -/
theorem negative_integers (K : Type*) [Field K] [NumberField K] :
    (∀ m : ℕ, 1 ≤ m → (Odd m → analyticOrderAt (zK K) (-(m : ℂ)) = r₂ K) ∧
      (Even m → analyticOrderAt (zK K) (-(m : ℂ)) = (r₁ K + r₂ K : ℕ))) ∧
    (zK K (-1) ≠ 0 ↔ r₂ K = 0) ∧ (r₂ K = 0 ↔ ∀ φ : K →+* ℂ, ∀ x, (φ x).im = 0) ∧
    zK ℚ (-1) = -1 / 12 := by
  refine ⟨fun m hm => ⟨fun h => ?_, fun h => ?_⟩, value_ne_zero_iff, real_iff, value_rat⟩
  · rw [order hm, ite_eq_right (Nat.not_even_iff_odd.2 h)]
  · rw [order hm, ite_eq_left h]

end Arche.Lessons.TateThesis.NegativeIntegers
