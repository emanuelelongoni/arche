import Arche.Lessons.TateThesis.GammaFactors
import Arche.Lessons.TateThesis.FunctionalEquation
import Arche.Lessons.DedekindZeta.ClassNumberFormula
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The zeta function of a number field

nt.tate.dedekind.proof. The zeta integral of the function that is a Gaussian at the infinite
places and the characteristic function of `Ô` at the finite ones.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors SchwartzMap
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.FiniteIdeles
open Arche.Lessons.TateThesis.IdeleMeasure Arche.Lessons.TateThesis.Measure
open Arche.Lessons.TateThesis.FunctionalEquation
open Arche.Lessons.TateThesis.Gaussian Arche.Lessons.TateThesis.GammaFactors
open Arche.Lessons.DedekindZeta.Euler (term zeta_eq)
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Dedekind

variable {K : Type*} [Field K] [NumberField K]

/-! ### Step 1. The test function -/

/-- The Gaussian at the infinite places times the characteristic function of `Î`. -/
def fI (I : Frac K) : 𝔸[K] → ℂ := tensor gK (ind 0 I)

lemma fI_mem (I : Frac K) : fI I ∈ S K := tensor_mem (IsLC_ind 0 I)

/-- The absolute value of the discriminant. -/
abbrev D (K : Type*) [Field K] [NumberField K] : ℝ := |(discr K : ℝ)|

lemma D_pos : 0 < D K := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))

/-- Step 1. The transform of the test function: `|d|^{-1/2}` times the same function for the dual
ideal of `𝒪`. -/
theorem hat_fI : hatA (fI (1 : Frac K)) = fun y => ((√(D K))⁻¹ : ℝ) * fI (dualFrac 1) y := by
  funext y
  rw [fI, (hatA_tensor gK (IsLC_ind 0 1) y).2, F_gK, tensor, hatF_ind, N_one, mul_one, zero_mul,
    ← map_zero (algebraMap K 𝔸ᶠ[K]), psi_fin, fI, tensor, map_zero]
  simp only [e, map_zero]
  simp
  ring

/-- Steps 2 and 3. The zeta integral of the test function for an ideal. -/
theorem zeta_fI (I : Frac K) {s : ℂ} (hs : 1 < s.re) :
    ∫ a, zint (fI I) s a ∂muJ K =
      G₁ s ^ r₁ K * G₂ s ^ r₂ K * (((N I)⁻¹ : ℝ) ^ s * dedekindZeta K s) := by
  have h2 := (integral_cut_hat I hs)
  have e : (fun b : Jf K => ind 0 I b.1 * (nF b : ℂ) ^ s) =
      fun b => (if b.1 ∈ hat I then 1 else 0) * (nF b : ℂ) ^ s := by
    funext b; simp only [ind, sub_zero]
  have h := (integral_split (u := fun c => gK c.1 * (nE c : ℂ) ^ s)
      (w := fun b => ind 0 I b.1 * (nF b : ℂ) ^ s) (integrable_inf gK hs)
      (by rw [e]; exact h2.1)).2
  rw [integral_gK hs, e, h2.2] at h
  rw [← h, show zint (fI I) s = _ from funext (zint_tensor gK (ind 0 I) s)]

/-- The continued zeta integral of the test function. -/
abbrev W (K : Type*) [Field K] [NumberField K] : ℂ → ℂ := Zc (fI (1 : Frac K))

/-- Step 2. -/
lemma W_eq {s : ℂ} (hs : 1 < s.re) :
    W K s = G₁ s ^ r₁ K * G₂ s ^ r₂ K * dedekindZeta K s := by
  rw [W, Zc_eq (fI_mem 1) hs, zeta_fI 1 hs, N_one]; simp

/-- Step 3. -/
lemma hat_W_eq {s : ℂ} (hs : 1 < s.re) :
    Zc (hatA (fI (1 : Frac K))) s = (D K : ℂ) ^ (s - 1 / 2) * W K s := by
  rw [Zc_eq (hatA_mem (fI_mem 1)).1 hs, W_eq hs, hat_fI]
  have e : zint (fun y => (((√(D K))⁻¹ : ℝ) : ℂ) * fI (dualFrac (1 : Frac K)) y) s =
      fun a => (((√(D K))⁻¹ : ℝ) : ℂ) * zint (fI (dualFrac 1)) s a := by
    funext a; simp only [zint, mul_assoc]
  have hN : (N (dualFrac (1 : Frac K)))⁻¹ = D K := by
    have := N_dualFrac (1 : Frac K)
    rw [N_one, one_mul] at this
    rw [this, inv_inv]
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  rw [e, integral_const_mul, zeta_fI _ hs, hN, Complex.cpow_sub _ _ h0, Complex.ofReal_inv,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow D_pos.le]
  push_cast
  ring

/-! ### Step 4. The continuation -/

/-- The entire function `1 / (s G₁(s))`. -/
def U₁ (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) * (1 / 2) * (Complex.Gamma (s / 2 + 1))⁻¹

/-- The entire function `1 / (s G₂(s))`. -/
def U₂ (s : ℂ) : ℂ := (2 * Real.pi : ℂ) ^ (s - 1) * (Complex.Gamma (s + 1))⁻¹

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

lemma two_pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero pi_ne

lemma inv_G₁ (s : ℂ) : (G₁ s)⁻¹ = s * U₁ s := by
  rw [G₁, U₁, mul_inv, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s / 2), neg_div,
    Complex.cpow_neg, inv_inv]
  ring

lemma inv_G₂ (s : ℂ) : (G₂ s)⁻¹ = s * U₂ s := by
  rw [G₂, U₂, mul_inv, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s,
    ← neg_sub s 1, Complex.cpow_neg, inv_inv]
  ring

lemma differentiable_U₁ : Differentiable ℂ U₁ := by
  have h1 : Differentiable ℂ fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl pi_ne)
  exact (h1.mul_const _).mul (Complex.differentiable_one_div_Gamma.comp
    ((differentiable_id.div_const 2).add_const 1))

lemma differentiable_U₂ : Differentiable ℂ U₂ := by
  have h1 : Differentiable ℂ fun s : ℂ => (2 * Real.pi : ℂ) ^ (s - 1) :=
    (differentiable_id.sub_const 1).const_cpow (Or.inl two_pi_ne)
  exact h1.mul (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1))

/-- The entire function `s (s - 1) Z(f, s)`. -/
def P (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  kappa K * (hatA (fI (1 : Frac K)) 0 * s - fI (1 : Frac K) 0 * (s - 1)) +
    s * (s - 1) * (E (fI (1 : Frac K)) s + E (hatA (fI (1 : Frac K))) (1 - s))

lemma diff_poly (k a b : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    Differentiable ℂ fun s => k * (a * s - b * (s - 1)) + s * (s - 1) * H s := by fun_prop

lemma differentiable_P : Differentiable ℂ (P K) :=
  diff_poly _ _ _ (differentiable_rest (fI_mem (1 : Frac K)))

lemma P_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : P K s = s * (s - 1) * W K s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [P, W, Zc]; field_simp

/-- The number of infinite places. -/
abbrev R (K : Type*) [Field K] [NumberField K] : ℕ := r₁ K + r₂ K

lemma R_pos : 0 < R K := by
  have h := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  rw [R, r₁, r₂, ← h]; exact Fintype.card_pos

/-- The product of the entire functions that belong to the Gamma factors. -/
def V (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ := U₁ s ^ r₁ K * U₂ s ^ r₂ K

lemma differentiable_V : Differentiable ℂ (V K) :=
  (differentiable_U₁.pow _).mul (differentiable_U₂.pow _)

/-- The continuation of `ζ_K`: the function `Z(f, s) / (G₁(s)^{r₁} G₂(s)^{r₂})`, written such that
it has the right value at `0`, too. -/
def zK (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  P K s / (s - 1) * s ^ (R K - 1) * V K s

lemma inv_G (s : ℂ) : (G₁ s ^ r₁ K * G₂ s ^ r₂ K)⁻¹ = s ^ R K * V K s := by
  rw [mul_inv, ← inv_pow, ← inv_pow, inv_G₁, inv_G₂, V, R, mul_pow, mul_pow, pow_add]; ring

lemma zK_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    zK K s = W K s * (G₁ s ^ r₁ K * G₂ s ^ r₂ K)⁻¹ := by
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [inv_G, zK, P_eq h0 h1]
  conv_rhs => rw [← Nat.sub_add_cancel (R_pos (K := K)), pow_succ]
  field_simp

lemma G₁_ne {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -m) : G₁ s ≠ 0 :=
  mul_ne_zero (fun h => pi_ne (Complex.cpow_eq_zero_iff _ _ |>.1 h).1) (Complex.Gamma_ne_zero h)

lemma G₂_ne {s : ℂ} (h : ∀ m : ℕ, s ≠ -m) : G₂ s ≠ 0 :=
  mul_ne_zero (fun h => two_pi_ne (Complex.cpow_eq_zero_iff _ _ |>.1 h).1) (Complex.Gamma_ne_zero h)

lemma G_ne {s : ℂ} (h : ∀ n : ℤ, s ≠ n) : G₁ s ^ r₁ K * G₂ s ^ r₂ K ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (G₁_ne fun m hm => h (-(2 * m)) ?_))
    (pow_ne_zero _ (G₂_ne fun m hm => h (-m) ?_))
  · push_cast; rw [div_eq_iff two_ne_zero] at hm; rw [hm]; ring
  · push_cast; exact hm

/-- The function continues `ζ_K`. -/
theorem zK_continues {s : ℂ} (hs : 1 < s.re) : zK K s = dedekindZeta K s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hG : G₁ s ^ r₁ K * G₂ s ^ r₂ K ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos ?_)))
      (pow_ne_zero _ (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by linarith))))
    · exact fun h => pi_ne (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    · simp; linarith
    · exact fun h => two_pi_ne (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
  rw [zK_eq h0 h1, W_eq hs, mul_right_comm, mul_inv_cancel₀ hG, one_mul]

theorem differentiable_zK : DifferentiableOn ℂ (zK K) {1}ᶜ := by
  have h : DifferentiableOn ℂ (fun s : ℂ => P K s / (s - 1)) {1}ᶜ :=
    differentiable_P.differentiableOn.div (differentiable_id.sub_const 1).differentiableOn
      fun s hs => sub_ne_zero.2 hs
  exact (h.mul (differentiable_id.pow _).differentiableOn).mul differentiable_V.differentiableOn

/-- The set `ℂ \ {0, 1}`. -/
def Om : Set ℂ := {0, 1}ᶜ

lemma isOpen_Om : IsOpen Om := (Set.toFinite _).isClosed.isOpen_compl

lemma isPreconnected_Om : IsPreconnected Om :=
  ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected

lemma mem_Om {s : ℂ} : s ∈ Om ↔ s ≠ 0 ∧ s ≠ 1 := by simp [Om, not_or]

lemma diff_frac (k a b : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    DifferentiableOn ℂ (fun s => k * (a / (s - 1) - b / s) + H s) Om := by
  intro s hs
  have h0 := (mem_Om.1 hs).1
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 (mem_Om.1 hs).2
  have hs' := hH s
  refine DifferentiableAt.differentiableWithinAt ?_
  fun_prop (disch := assumption)

lemma diff_Zc {f : 𝔸[K] → ℂ} (hf : f ∈ S K) : DifferentiableOn ℂ (Zc f) Om :=
  diff_frac _ _ _ (differentiable_rest hf)

/-- The equation of Step 3 holds for all `s`. -/
lemma hat_W {s : ℂ} (hs : s ∈ Om) :
    Zc (hatA (fI (1 : Frac K))) s = (D K : ℂ) ^ (s - 1 / 2) * W K s := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have d2 : DifferentiableOn ℂ (fun s => (D K : ℂ) ^ (s - 1 / 2) * W K s) Om :=
    (((differentiable_id.sub_const _).const_cpow (Or.inl h0)).differentiableOn).mul
      (diff_Zc (fI_mem 1))
  have h2 : (2 : ℂ) ∈ Om := mem_Om.2 ⟨two_ne_zero, by norm_num⟩
  refine ((diff_Zc (hatA_mem (fI_mem 1)).1).analyticOnNhd isOpen_Om).eqOn_of_preconnected_of_eventuallyEq
    (d2.analyticOnNhd isOpen_Om) isPreconnected_Om h2 ?_ hs
  have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [this] with s hs using hat_W_eq hs

/-- The function `Λ_K`. -/
def Lam (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (D K : ℂ) ^ (s / 2) * G₁ s ^ r₁ K * G₂ s ^ r₂ K * zK K s

lemma Lam_eq {s : ℂ} (hs : s ∈ Om) (hG : G₁ s ^ r₁ K * G₂ s ^ r₂ K ≠ 0) :
    Lam K s = (D K : ℂ) ^ (s / 2) * W K s := by
  rw [Lam, zK_eq (mem_Om.1 hs).1 (mem_Om.1 hs).2, mul_assoc ((D K : ℂ) ^ (s / 2)),
    mul_assoc ((D K : ℂ) ^ (s / 2)), mul_left_comm (_ * _), mul_inv_cancel₀ hG, mul_one]

lemma W_symm {s : ℂ} (hs : s ∈ Om) :
    (D K : ℂ) ^ (s / 2) * W K s = (D K : ℂ) ^ ((1 - s) / 2) * W K (1 - s) := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have hs' : 1 - s ∈ Om := mem_Om.2 ⟨sub_ne_zero.2 (mem_Om.1 hs).2.symm, fun h =>
    (mem_Om.1 hs).1 (by linear_combination -h)⟩
  rw [show W K s = _ from Zc_symm (fI_mem 1) s, hat_W hs', ← mul_assoc, ← Complex.cpow_add _ _ h0]
  congr 2; ring

/-- The function `Λ_K` with its values at the poles of the Gamma factors. -/
def W' (s : ℂ) : ℂ := (D K : ℂ) ^ (s / 2) * W K s

lemma diff_W' : DifferentiableOn ℂ (W' (K := K)) Om := by
  have h0 : (D K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D_pos.ne'
  have h1 : Differentiable ℂ fun s : ℂ => (D K : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl h0)
  exact h1.differentiableOn.mul (diff_Zc (fI_mem 1))

/-- Step 4. The symmetry. -/
theorem Lam_symm {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : Lam K s = Lam K (1 - s) := by
  have o : ∀ {s : ℂ}, (∀ n : ℤ, s ≠ n) → s ∈ Om := fun h =>
    mem_Om.2 ⟨by simpa using h 0, by simpa using h 1⟩
  have hs' : ∀ n : ℤ, 1 - s ≠ n := fun n hn => hs (1 - n) (by push_cast; rw [← hn]; ring)
  rw [Lam_eq (o hs) (G_ne hs), Lam_eq (o hs') (G_ne hs'), W_symm (o hs)]

/-! ### Steps 5 and 6. The pole and the zero -/

lemma ind_zero (I : Frac K) : ind 0 I 0 = 1 := by simp [ind, zero_mem]

lemma fI_zero (I : Frac K) : fI I 0 = 1 := by
  change gK (inf 0) * ind 0 I 0 = 1
  rw [ind_zero, map_zero, gK_apply]; simp

lemma P_one : P K 1 = (kappa K / √(D K) : ℝ) := by
  rw [P, hat_fI, fI_zero]; simp only [fI_zero]; push_cast; ring

lemma P_zero : P K 0 = kappa K := by rw [P, fI_zero]; ring

lemma V_one : V K 1 = 1 := by
  have h1 : U₁ 1 = 1 := by
    have := inv_G₁ 1
    rw [one_mul] at this
    rw [← this, G₁, Complex.Gamma_one_half_eq, neg_div, ← Complex.cpow_add _ _ pi_ne]
    simp
  have h2 : U₂ 1 = 1 := by
    have := inv_G₂ 1
    rw [one_mul] at this
    rw [← this, G₂, Complex.Gamma_one]; simp
  rw [V, h1, h2]; simp

lemma V_zero : V K 0 ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
  · rw [U₁]; simp [Complex.Gamma_one]
  · rw [U₂, zero_add, Complex.Gamma_one, inv_one, mul_one]
    exact fun h => two_pi_ne (Complex.cpow_eq_zero_iff _ _ |>.1 h).1

lemma residue_ne : ((kappa K / √(D K) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (div_pos kappa_pos (Real.sqrt_pos.2 D_pos)).ne'

/-- The function `(s - 1) ζ_K(s)`. -/
def Q (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ := P K s * s ^ (R K - 1) * V K s

lemma differentiable_Q : Differentiable ℂ (Q K) :=
  (differentiable_P.mul (differentiable_id.pow _)).mul differentiable_V

lemma Q_one : Q K 1 = (kappa K / √(D K) : ℝ) := by rw [Q, P_one, V_one]; simp

lemma zK_Q (s : ℂ) : zK K s = (s - 1)⁻¹ * Q K s := by rw [zK, Q]; ring

lemma simple_pole {f q : ℂ → ℂ} (hq : Differentiable ℂ q) (h : ∀ s, f s = (s - 1)⁻¹ * q s)
    (h1 : q 1 ≠ 0) : meromorphicOrderAt f 1 = (-1 : ℤ) ∧
      Tendsto (fun s => (s - 1) * f s) (𝓝[≠] 1) (𝓝 (q 1)) := by
  have a : AnalyticAt ℂ q 1 := hq.analyticAt 1
  constructor
  · have m : MeromorphicAt f 1 := by
      have e : f = (fun s : ℂ => s - 1)⁻¹ * q := funext h
      have b : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := by fun_prop
      rw [e]
      exact b.meromorphicAt.inv.mul a.meromorphicAt
    refine (meromorphicOrderAt_eq_int_iff m).2 ⟨q, a, h1, Eventually.of_forall fun s => ?_⟩
    rw [h, zpow_neg_one, smul_eq_mul]
  · refine (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]

/-- Step 5. The pole at `1` is simple and has the residue `κ / √|d|`. -/
theorem pole : meromorphicOrderAt (zK K) 1 = (-1 : ℤ) ∧
    Tendsto (fun s => (s - 1) * zK K s) (𝓝[≠] 1) (𝓝 ((kappa K / √(D K) : ℝ) : ℂ)) := by
  have h := simple_pole differentiable_Q (zK_Q (K := K)) (by rw [Q_one]; exact residue_ne)
  rwa [Q_one] at h

lemma order_zero {f p v : ℂ → ℂ} {n : ℕ} (hp : Differentiable ℂ p) (hv : Differentiable ℂ v)
    (h : ∀ s, f s = p s / (s - 1) * s ^ n * v s) (hp0 : p 0 ≠ 0) (hv0 : v 0 ≠ 0) :
    analyticOrderAt f 0 = n := by
  have a1 : AnalyticAt ℂ (fun s => p s / (s - 1) * v s) 0 :=
    ((hp.analyticAt 0).div (analyticAt_id.sub analyticAt_const) (by simp)).mul (hv.analyticAt 0)
  have e : f = fun s => s ^ n * (p s / (s - 1) * v s) := funext fun s => by rw [h]; ring
  have a : AnalyticAt ℂ f 0 := by rw [e]; exact (analyticAt_id.pow n).mul a1
  refine a.analyticOrderAt_eq_natCast.2 ⟨_, a1, ?_, Eventually.of_forall fun s => ?_⟩
  · exact mul_ne_zero (div_ne_zero hp0 (by simp)) hv0
  · rw [e, sub_zero, smul_eq_mul]

/-- Step 6. The order of the zero at `0`. -/
theorem zero : analyticOrderAt (zK K) 0 = (r₁ K + r₂ K - 1 : ℕ) :=
  order_zero differentiable_P differentiable_V (fun _ => rfl)
    (by rw [P_zero]; exact Complex.ofReal_ne_zero.2 kappa_pos.ne') V_zero

/-- The continuation is unique. -/
theorem unique {Z : ℂ → ℂ} (h1 : DifferentiableOn ℂ Z {1}ᶜ)
    (h2 : ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) : EqOn Z (zK K) {1}ᶜ := by
  have c : IsPreconnected ({1}ᶜ : Set ℂ) :=
    ((Set.countable_singleton _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected
  refine (h1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_zK.analyticOnNhd isOpen_compl_singleton) c
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) ?_
  have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [this] with s hs using (h2 s hs).trans (zK_continues hs).symm

/-- The remark: the comparison with the class number formula gives the volume. -/
theorem kappa_eq : kappa K = 2 ^ r₁ K * (2 * Real.pi) ^ r₂ K * classNumber K * Units.regulator K /
    Units.torsionOrder K := by
  have h1 := (Arche.Lessons.DedekindZeta.ClassNumberFormula.classNumberFormula K).1
  have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (1 : ℝ) < s := hs
      exact fun h => hs'.ne' (Complex.ofReal_injective (h.trans Complex.ofReal_one.symm))
  have h2 := (pole (K := K)).2.comp t
  have h3 := tendsto_nhds_unique (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < (s : ℂ).re := hs
    rw [Function.comp, zK_continues hs'])) h1
  have h4 := Complex.ofReal_injective h3
  have h5 : √(D K) ≠ 0 := (Real.sqrt_pos.2 D_pos).ne'
  rw [← div_div] at h4
  exact (div_left_inj₀ h5).1 h4

/-- nt.tate.dedekind.proof. The function `zK` is the only function that is holomorphic on `ℂ`
without the point `1` and is `∑ N(A)^{-s}` for `Re s > 1`. (a) `Λ_K(s) = Λ_K(1 - s)`; Lean gives
`Γ` the value `0` at its poles, so the points `s ∈ ℤ` are left out, and the values of `Λ_K` there are
those of the holomorphic function `L` on `ℂ` without `0` and `1`. (b) At `1` it has a simple
pole with the residue `κ / √|d|`. (c) At `0` it has a zero of the order `r₁ + r₂ - 1`. The last line is
the remark on the volume `κ`. -/
theorem dedekind (K : Type*) [Field K] [NumberField K] :
    (DifferentiableOn ℂ (zK K) {1}ᶜ ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun A : (Ideal (𝓞 K))⁰ => (Ideal.absNorm A.1 : ℂ) ^ (-s)) (zK K s)) ∧
      (∀ Z : ℂ → ℂ, DifferentiableOn ℂ Z {1}ᶜ → (∀ s : ℂ, 1 < s.re → HasSum
        (fun A : (Ideal (𝓞 K))⁰ => (Ideal.absNorm A.1 : ℂ) ^ (-s)) (Z s)) → EqOn Z (zK K) {1}ᶜ)) ∧
    (∀ s : ℂ, Lam K s = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) ^ r₁ K *
        ((2 * Real.pi : ℂ) ^ (1 - s) * Complex.Gamma s) ^ r₂ K * zK K s) ∧
    ((∀ s : ℂ, (∀ n : ℤ, s ≠ n) → Lam K s = Lam K (1 - s)) ∧
      ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {0, 1}ᶜ ∧ (∀ s : ℂ, (∀ n : ℤ, s ≠ n) → L s = Lam K s) ∧
        ∀ s : ℂ, s ≠ 0 → s ≠ 1 → L s = L (1 - s)) ∧
    (meromorphicOrderAt (zK K) 1 = (-1 : ℤ) ∧
      Tendsto (fun s => (s - 1) * zK K s) (𝓝[≠] 1)
        (𝓝 ((kappa K / √|(discr K : ℝ)| : ℝ) : ℂ))) ∧
    analyticOrderAt (zK K) 0 = (r₁ K + r₂ K - 1 : ℕ) ∧ (r₁ K + r₂ K = 1 → zK K 0 ≠ 0) ∧
    kappa K = 2 ^ r₁ K * (2 * Real.pi) ^ r₂ K * classNumber K * Units.regulator K /
      Units.torsionOrder K := by
  have hz {s : ℂ} (hs : 1 < s.re) := (zeta_eq K hs).1
  refine ⟨⟨differentiable_zK, fun s hs => ?_, fun Z h1 h2 => unique h1 fun s hs =>
    (h2 s hs).unique (hz hs)⟩, fun s => rfl, ⟨fun s hs => Lam_symm hs, W', diff_W', fun s hs =>
    (Lam_eq (mem_Om.2 ⟨by simpa using hs 0, by simpa using hs 1⟩) (G_ne hs)).symm,
    fun s h0 h1 => W_symm (mem_Om.2 ⟨h0, h1⟩)⟩, pole, zero, fun h => ?_, kappa_eq⟩
  · rw [zK_continues hs]; exact hz hs
  · have h0 := zero (K := K)
    rw [h, Nat.sub_self, Nat.cast_zero] at h0
    exact (differentiable_zK.analyticAt
      (isOpen_compl_singleton.mem_nhds zero_ne_one)).analyticOrderAt_eq_zero.1 h0

end Arche.Lessons.TateThesis.Dedekind
