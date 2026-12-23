import Arche.Lessons.Distributions.Smoothing
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.Smoothing
namespace Arche.Lessons.Distributions.FundamentalLine

/-!
# Fundamental solutions, parts (a) and (b)

Steps 1 and 2 of `ana.distributions.fundamental.proof`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- `P(∂)T = ∑_{|α| ≤ m} a_α ∂^α T` for a distribution `T`. -/
noncomputable def opD (m : ℕ) (a : (Fin n → ℕ) → ℂ) (T : Distr U) : Distr U :=
  ∑ α : {α : Fin n → ℕ // order α ≤ m}, a α.1 • DD α.1 T

/-- `P(∂)f = ∑_{|α| ≤ m} a_α ∂^α f` for a function `f`. -/
noncomputable def opF (m : ℕ) (a : (Fin n → ℕ) → ℂ) (f : E → ℂ) (x : E) : ℂ :=
  ∑ α : {α : Fin n → ℕ // order α ≤ m}, a α.1 * D α.1 f x

/-- A fundamental solution of `P(∂)` is a distribution `T` on `ℝⁿ` with `P(∂)T = δ`. -/
def IsFundamental (m : ℕ) (a : (Fin n → ℕ) → ℂ) (T : Distr (⊤ : Opens E)) : Prop :=
  opD m a T = delta 0

section average
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- The average `u(x) = ∫ k(y) f(x - y) dy`. -/
noncomputable def conv (k f : E → ℂ) (x : E) : ℂ := ∫ y, k y * f (x - y)

omit [Coord n E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma locallyIntegrable {k : E → ℂ} (hk : LocInt (⊤ : Opens E) k) : LocallyIntegrable k := by
  have := FiniteDimensional.proper_real E
  exact locallyIntegrable_iff.2 fun K hK => hk K hK fun _ _ => trivial

/-- Differentiation under the integral: `∂_i u(x) = ∫ k(y) (∂_i f)(x - y) dy`. -/
lemma W_conv {k f : E → ℂ} (hk : LocInt (⊤ : Opens E) k) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (w : List (Fin n)) : W w (conv k f) = conv k (W w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hs := W_smooth hf w
    have cs : HasCompactSupport (W w f) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (W_support _ _)
    rw [W_cons, ih]
    ext x
    have h := cs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (locallyIntegrable hk) (hs.of_le (by simp)) x
    refine (congrArg (· (e i)) h.fderiv).trans ?_
    exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) (locallyIntegrable hk)
      (cs.fderiv ℝ) (hs.continuous_fderiv (by simp)) x (e i)

omit [Coord n E] [(volume : Measure E).IsAddHaarMeasure] in
lemma conv_smooth {k f : E → ℂ} (hk : LocInt (⊤ : Opens E) k) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (conv k f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) (locallyIntegrable hk) hf

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The test function `y ↦ f(x - y)`. -/
lemma reflect_mem (f : Test (⊤ : Opens E)) (x : E) :
    (fun y => f (x - y)) ∈ testSpace (⊤ : Opens E) :=
  ⟨f.smooth.comp (contDiff_const.sub contDiff_id),
    f.compact.comp_homeomorph (Homeomorph.subLeft x), fun _ _ => trivial⟩

/-- Step 1. If a fundamental solution of `P(∂)` is given by the locally integrable function `k`, and
`f` is a test function, then `u(x) = ∫ k(y) f(x - y) dy` is smooth and `P(∂)u = f`. -/
theorem average (m : ℕ) (a : (Fin n → ℕ) → ℂ) {k : E → ℂ} (hk : LocInt (⊤ : Opens E) k)
    (h : IsFundamental m a (ofFun k hk)) (f : Test (⊤ : Opens E)) :
    ContDiff ℝ ∞ (fun x => ∫ y, k y * f (x - y)) ∧
      ∀ x, opF m a (fun x => ∫ y, k y * f (x - y)) x = f x := by
  refine ⟨conv_smooth hk f.smooth f.compact, fun x => ?_⟩
  -- `φ(y) = f(x - y)`, and `(P(-∂)φ)(y) = (P(∂)f)(x - y)`.
  let φ : Test (⊤ : Opens E) := ⟨_, reflect_mem f x⟩
  have key (α : Fin n → ℕ) : D α (conv k f) x = DD α (ofFun k hk) φ := by
    rw [DD_apply, ofFun_eq, D, W_conv hk f.smooth f.compact, ← integral_const_mul, conv]
    congr 1; ext y
    rw [DT_coe, D]
    change _ = _ * (k y * W (word α) (fun y => f (x - y)) y)
    rw [W_reflect f.smooth, length_word, mul_left_comm, ← mul_assoc ((-1 : ℂ) ^ _), ← mul_pow]
    simp
  have h0 : opD m a (ofFun k hk) φ = φ 0 := by rw [show opD m a (ofFun k hk) = delta 0 from h]; rfl
  have h1 : φ 0 = f x := by change f (x - 0) = f x; rw [sub_zero]
  rw [← h1, ← h0, opD, Distr.sum_apply]
  exact Finset.sum_congr rfl fun α _ => congrArg _ (key α.1)

end average

/-! ### Ordinary operators -/

lemma order_line (α : Fin 1 → ℕ) : order α = α 0 := by simp [order]

/-- For `n = 1` the multi-indices are the numbers `k ≤ m`. -/
lemma sum_line {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M) :
    ∑ α : {α : Fin 1 → ℕ // order α ≤ m}, F (α.1 0) = ∑ k ∈ Finset.range (m + 1), F k := by
  refine Finset.sum_bij (fun α _ => α.1 0) (fun α _ => ?_) (fun α _ β _ h => ?_) (fun k hk => ?_)
    fun _ _ => rfl
  · have := α.2; rw [order_line] at this; exact Finset.mem_range.2 (by omega)
  · apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]; exact h
  · exact ⟨⟨fun _ => k, by rw [order_line]; have := Finset.mem_range.1 hk; omega⟩,
      Finset.mem_univ _, rfl⟩

lemma iteratedDeriv_mem {φ : ℝ → ℂ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k φ) ∧ HasCompactSupport (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using ⟨hs, hc⟩
  | succ k ih => rw [iteratedDeriv_succ]; exact ⟨(contDiff_infty_iff_deriv.1 ih.1).2, ih.2.deriv⟩

lemma integrable_mul {u φ : ℝ → ℂ} (hu : Continuous u) (hs : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable fun x => u x * φ x :=
  (hu.mul hs).integrable_of_hasCompactSupport hc.mul_left

/-- One partial integration on `[0, ∞)`. -/
lemma ibp {u φ : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    -∫ x in Ioi (0 : ℝ), u x * deriv φ x =
      u 0 * φ 0 + ∫ x in Ioi (0 : ℝ), deriv u x * φ x := by
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (u := u) (v := φ) (u' := deriv u)
    (v' := deriv φ) (a' := u 0 * φ 0) (b' := 0)
    (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hs.differentiable (by simp) x).hasDerivAt)
    (integrable_mul hu.continuous (hs.continuous_deriv (by simp)) hc.deriv).integrableOn
    (integrable_mul (hu.continuous_deriv le_rfl) hs.continuous hc).integrableOn
    ((hu.continuous.mul hs.continuous).continuousAt.continuousWithinAt.tendsto) ?_
  · rw [h]; ring
  · have := (hc.mul_left (f := u)).is_zero_at_infty
    exact this.mono_left atTop_le_cocompact

/-- Step 2, the formula for repeated partial integration. -/
theorem repeated {v : ℝ → ℂ} (k : ℕ) (hv : ContDiff ℝ k v) {φ : ℝ → ℂ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (-1) ^ k * ∫ x in Ioi (0 : ℝ), v x * iteratedDeriv k φ x =
      (∫ x in Ioi (0 : ℝ), iteratedDeriv k v x * φ x) +
        ∑ j ∈ Finset.range k, (-1) ^ (k - 1 - j) * iteratedDeriv j v 0 *
          iteratedDeriv (k - 1 - j) φ 0 := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have hd := ih (hv.of_le (by norm_cast; omega)) (φ := deriv φ) (contDiff_infty_iff_deriv.1 hs).2 hc.deriv
    have cu : ContDiff ℝ 1 (iteratedDeriv k v) := contDiff_one_iff_deriv.2
      ⟨hv.differentiable_iteratedDeriv k (by norm_cast; omega), by
        rw [← iteratedDeriv_succ]; exact hv.continuous_iteratedDeriv (k + 1) le_rfl⟩
    have h1 := ibp cu hs hc
    rw [← iteratedDeriv_succ] at h1
    rw [iteratedDeriv_succ', pow_succ, mul_assoc, mul_comm (-1 : ℂ), ← mul_assoc, hd,
      Finset.sum_range_succ, add_mul, mul_neg_one, h1, Finset.sum_mul]
    have e : ∑ j ∈ Finset.range k, (-1 : ℂ) ^ (k - 1 - j) * iteratedDeriv j v 0 *
        iteratedDeriv (k - 1 - j) (deriv φ) 0 * -1 =
        ∑ j ∈ Finset.range k, (-1) ^ (k + 1 - 1 - j) * iteratedDeriv j v 0 *
          iteratedDeriv (k + 1 - 1 - j) φ 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, iteratedDeriv_succ', pow_succ]
      ring
    rw [e]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero]
    ring

/-- The function `v(x)` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def cut (v : ℝ → ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator v

lemma cut_locInt {v : ℝ → ℂ} (hv : Continuous v) : LocInt (⊤ : Opens ℝ) (cut v) := fun _ hK _ =>
  (hv.continuousOn.integrableOn_compact hK).indicator measurableSet_Ioi

/-- Step 2. Part (b): let `P(∂) = a_m ∂^m + ⋯ + a_0` with `a_m ≠ 0`, `m ≥ 1`, and let `v` be the
solution of `P(∂)v = 0` with `v(0) = ⋯ = v^{(m-2)}(0) = 0` and `v^{(m-1)}(0) = 1/a_m`. Then
`v(x)` for `x > 0` and `0` for `x ≤ 0` is a fundamental solution. -/
theorem ordinary {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℂ) (ha : a m ≠ 0) {v : ℝ → ℂ} (hv : ContDiff ℝ m v)
    (h0 : ∀ x, ∑ k ∈ Finset.range (m + 1), a k * iteratedDeriv k v x = 0)
    (hz : ∀ j, j + 1 < m → iteratedDeriv j v 0 = 0) (h1 : iteratedDeriv (m - 1) v 0 = 1 / a m) :
    IsFundamental m (fun α : Fin 1 → ℕ => a (α 0)) (ofFun (cut v) (cut_locInt hv.continuous)) := by
  unfold IsFundamental
  ext φ
  have hs := φ.smooth
  have hc := φ.compact
  have e1 : opD m (fun α : Fin 1 → ℕ => a (α 0)) (ofFun (cut v) (cut_locInt hv.continuous)) φ =
      ∑ k ∈ Finset.range (m + 1), a k * ((-1) ^ k * ∫ x in Ioi (0 : ℝ), v x * iteratedDeriv k φ x) := by
    rw [opD, Distr.sum_apply, ← sum_line m fun k =>
      a k * ((-1) ^ k * ∫ x in Ioi (0 : ℝ), v x * iteratedDeriv k φ x)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Distr.smul_apply, DD_apply, ofFun_eq, order_line, DT_coe, D_line,
      ← integral_indicator measurableSet_Ioi]
    congr 3; ext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [cut, hx]
  have ck (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : ContDiff ℝ k v :=
    hv.of_le (by have := Finset.mem_range.1 hk; norm_cast; omega)
  rw [e1, Finset.sum_congr rfl fun k hk => by rw [repeated k (ck k hk) hs hc, mul_add],
    Finset.sum_add_distrib]
  -- The integrals add up to `0`.
  have e2 : ∑ k ∈ Finset.range (m + 1), a k * ∫ x in Ioi (0 : ℝ), iteratedDeriv k v x * φ x = 0 := by
    have hi (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        IntegrableOn (fun x => a k * (iteratedDeriv k v x * φ x)) (Ioi 0) :=
      ((integrable_mul ((ck k hk).continuous_iteratedDeriv k le_rfl) hs.continuous hc).const_mul
        _).integrableOn
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ hi]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, h0, zero_mul]; rfl
  -- The sums at `0` are `0` for `k < m`.
  have e3 (k : ℕ) (hk : k < m) : ∑ j ∈ Finset.range k, (-1) ^ (k - 1 - j) * iteratedDeriv j v 0 *
      iteratedDeriv (k - 1 - j) φ 0 = 0 := Finset.sum_eq_zero fun j hj => by
    rw [hz j (by have := Finset.mem_range.1 hj; omega)]; simp
  have e4 : ∑ j ∈ Finset.range m, (-1) ^ (m - 1 - j) * iteratedDeriv j v 0 *
      iteratedDeriv (m - 1 - j) φ 0 = 1 / a m * φ 0 := by
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hz j (by have := Finset.mem_range.1 hj; omega)]; simp]
    rw [Nat.add_sub_cancel] at h1
    simp [h1]
  rw [e2, zero_add, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
    rw [e3 k (Finset.mem_range.1 hk), mul_zero], e4, zero_add, ← mul_assoc, mul_one_div_cancel ha,
    one_mul, delta_apply]

end Arche.Lessons.Distributions.FundamentalLine
