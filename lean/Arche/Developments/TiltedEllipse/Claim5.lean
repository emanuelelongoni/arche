import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim5

open Polynomial
open AddMonoidAlgebra (coeff_smul_apply)

/-!
Certificate for the claim `m5` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the problem
"The polynomials that nobody has to calculate". The space of the real polynomials of degree at most
`n` is `degreeLT ℝ (n + 1)`, the polynomials of degree less than `n + 1` (0 included).
-/

/-- The operator `f ↦ -((1 - x²) f')'` on all real polynomials. -/
noncomputable def op : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun f := -derivative ((1 - X ^ 2) * derivative f)
  map_add' f g := by simp only [derivative_add, mul_add, neg_add]
  map_smul' c f := by simp only [derivative_smul, mul_smul_comm, smul_neg, RingHom.id_apply]

/-- The integral of the product from `-1` to `1`. -/
noncomputable def ip (f g : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, f.eval x * g.eval x

/-- The coefficients of `Tf`. -/
theorem coeff_op (f : ℝ[X]) (m : ℕ) :
    (op f).coeff m = m * (m + 1) * f.coeff m - (m + 1) * (m + 2) * f.coeff (m + 2) := by
  change (-derivative ((1 - X ^ 2) * derivative f)).coeff m = _
  rw [coeff_neg, coeff_derivative, sub_mul, one_mul, coeff_sub, coeff_derivative,
    coeff_X_pow_mul']
  rcases m with _ | m
  · simp; ring
  · rw [ite_eq_left (by omega), show m + 1 + 1 - 2 = m by omega, coeff_derivative]
    push_cast
    ring

/-- `T` does not raise the degree. -/
theorem op_mem {n : ℕ} {f : ℝ[X]} (hf : f ∈ degreeLT ℝ n) : op f ∈ degreeLT ℝ n := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hf ⊢
  intro m hm
  rw [coeff_op, hf m hm, hf (m + 2) (by omega)]
  ring

/-- The operator `T` on the polynomials of degree at most `n`. -/
noncomputable def T (n : ℕ) : degreeLT ℝ (n + 1) →ₗ[ℝ] degreeLT ℝ (n + 1) :=
  op.restrict fun _ hf => op_mem hf

/-- Integration by parts: `⟨Tf, g⟩` is the integral of `(1 - x²) f' g'`. -/
theorem ip_op (f g : ℝ[X]) :
    ip (op f) g
      = ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * ((derivative f).eval x * (derivative g).eval x) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (fun x _ => g.hasDerivAt x) (fun x _ => ((1 - X ^ 2) * derivative f).hasDerivAt x)
    ((Polynomial.continuous (derivative g)).intervalIntegrable _ _)
    ((Polynomial.continuous (derivative ((1 - X ^ 2) * derivative f))).intervalIntegrable _ _)
  have h1 : ip (op f) g = -∫ x in (-1 : ℝ)..1,
      g.eval x * (derivative ((1 - X ^ 2) * derivative f)).eval x := by
    rw [ip, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change (-derivative ((1 - X ^ 2) * derivative f)).eval x * g.eval x = _
    rw [eval_neg]
    ring
  rw [h1, h]
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  norm_num
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- `T` is self-adjoint, already on all polynomials. -/
theorem selfAdjoint (f g : ℝ[X]) : ip (op f) g = ip f (op g) := by
  have h : ip f (op g) = ip (op g) f := by simp only [ip, mul_comm]
  rw [h, ip_op, ip_op]
  simp only [mul_comm ((derivative f).eval _)]

/-- A sum in the second place of the integral of the product. -/
theorem ip_add_right (f g h : ℝ[X]) : ip f (g + h) = ip f g + ip f h := by
  unfold ip
  have hf := Polynomial.continuous f
  rw [← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [eval_add, mul_add]

/-- A constant factor in the second place of the integral of the product. -/
theorem ip_smul_right (c : ℝ) (f g : ℝ[X]) : ip f (c • g) = c * ip f g := by
  unfold ip
  rw [← intervalIntegral.integral_const_mul]
  simp only [eval_smul, smul_eq_mul, mul_left_comm]

/-- A constant factor in the first place of the integral of the product. -/
theorem ip_smul_left (c : ℝ) (f g : ℝ[X]) : ip (c • f) g = c * ip f g := by
  unfold ip
  rw [← intervalIntegral.integral_const_mul]
  simp only [eval_smul, smul_eq_mul, mul_assoc]

/-- `T(x^k) = k(k+1) x^k - k(k-1) x^(k-2)`. For `k = 0` and `k = 1` the second factor is 0. -/
theorem op_X_pow (k : ℕ) :
    op (X ^ k) = ((k : ℝ) * (k + 1)) • X ^ k - ((k : ℝ) * (k - 1)) • X ^ (k - 2) := by
  ext m
  rw [coeff_op, coeff_sub, coeff_smul_apply, coeff_smul_apply, coeff_X_pow, coeff_X_pow,
    coeff_X_pow, smul_eq_mul, smul_eq_mul]
  rcases k with _ | _ | k
  · by_cases h : m = 0 <;> simp [h]
  · by_cases h : m = 1 <;> simp [h]
  · rw [show k + 1 + 1 - 2 = k by omega]
    by_cases h : m = k
    · subst h
      have h1 : m ≠ m + 1 + 1 := by omega
      simp [h1]
      ring
    · by_cases h' : m = k + 1 + 1
      · subst h'
        simp [h]
      · simp [h, h']

/-- The numbers `k(k+1)` are different for different `k`. -/
theorem index_inj {k m : ℕ} (h : (k : ℝ) * (k + 1) = m * (m + 1)) : k = m := by
  have h' : k * (k + 1) = m * (m + 1) := by exact_mod_cast h
  rcases lt_trichotomy k m with h1 | h1 | h1
  · nlinarith
  · exact h1
  · nlinarith

/-- If `f ≠ 0` and `Tf = μ f`, then `μ = m(m+1)` for the degree `m` of `f`. -/
theorem eigenvalue_eq {f : ℝ[X]} (hf : f ≠ 0) {μ : ℝ} (h : op f = μ • f) :
    μ = (f.natDegree : ℝ) * (f.natDegree + 1) := by
  have h1 := congrArg (fun p => p.coeff f.natDegree) h
  simp only [coeff_op, coeff_smul_apply, smul_eq_mul] at h1
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < f.natDegree + 2 by omega), mul_zero,
    sub_zero] at h1
  exact (mul_right_cancel₀ (leadingCoeff_ne_zero.2 hf) h1).symm

/-- For each `k` there is a polynomial `f ≠ 0` of degree at most `k` with `Tf = k(k+1) f`. -/
theorem exists_eigenvector (k : ℕ) :
    ∃ f : ℝ[X], f ∈ degreeLT ℝ (k + 1) ∧ f ≠ 0 ∧ op f = ((k : ℝ) * (k + 1)) • f := by
  -- `T - k(k+1)` takes away the coefficient of `x^k`, so it maps into a smaller space
  have hmem : ∀ f : degreeLT ℝ (k + 1),
      (op - ((k : ℝ) * (k + 1)) • (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X])) (f : ℝ[X]) ∈ degreeLT ℝ k := by
    intro f
    have hf := f.2
    rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hf ⊢
    intro m hm
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, coeff_sub,
      coeff_smul_apply, smul_eq_mul, coeff_op]
    rw [hf (m + 2) (by omega)]
    rcases hm.eq_or_lt with rfl | hm
    · ring
    · rw [hf m hm]; ring
  let S : degreeLT ℝ (k + 1) →ₗ[ℝ] degreeLT ℝ k :=
    ((op - ((k : ℝ) * (k + 1)) • (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X])).domRestrict _).codRestrict _ hmem
  have : FiniteDimensional ℝ (degreeLT ℝ (k + 1)) :=
    (degreeLTEquiv ℝ (k + 1)).symm.finiteDimensional
  have : FiniteDimensional ℝ (degreeLT ℝ k) := (degreeLTEquiv ℝ k).symm.finiteDimensional
  have hker : LinearMap.ker S ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [(degreeLTEquiv ℝ (k + 1)).finrank_eq, (degreeLTEquiv ℝ k).finrank_eq]
    simp
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨f, f.2, fun h => hf0 (Subtype.ext h), ?_⟩
  have h : (op - ((k : ℝ) * (k + 1)) • (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X])) (f : ℝ[X]) = 0 :=
    congrArg Subtype.val hf
  exact sub_eq_zero.1 h

/-- Two eigenvectors for `k(k+1)` are multiples of each other. -/
theorem unique {k : ℕ} {f g : ℝ[X]} (hf : f ≠ 0) (h : op f = ((k : ℝ) * (k + 1)) • f)
    (hg : op g = ((k : ℝ) * (k + 1)) • g) : ∃ c : ℝ, g = c • f := by
  have hk : k = f.natDegree := index_inj (eigenvalue_eq hf h)
  have hc : f.coeff k ≠ 0 := by rw [hk]; exact leadingCoeff_ne_zero.2 hf
  refine ⟨g.coeff k / f.coeff k, ?_⟩
  by_contra hne
  have h0 : g - (g.coeff k / f.coeff k) • f ≠ 0 := sub_ne_zero.2 hne
  have h1 : op (g - (g.coeff k / f.coeff k) • f)
      = ((k : ℝ) * (k + 1)) • (g - (g.coeff k / f.coeff k) • f) := by
    rw [map_sub, map_smul, h, hg, smul_sub, smul_comm]
  have hk' := index_inj (eigenvalue_eq h0 h1)
  have h2 := leadingCoeff_ne_zero.2 h0
  rw [leadingCoeff, ← hk', coeff_sub, coeff_smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc] at h2
  exact h2 (sub_self _)

/-- An eigenvector for `k(k+1)` is perpendicular to `x^m` for `m < k`. -/
theorem ip_X_pow {k : ℕ} {f : ℝ[X]} (h : op f = ((k : ℝ) * (k + 1)) • f) (m : ℕ) (hm : m < k) :
    ip f (X ^ m) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := selfAdjoint f (X ^ m)
    have h2 : ((m : ℝ) * (m - 1)) * ip f (X ^ (m - 2)) = 0 := by
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [ih (m + 1 + 1 - 2) (by omega) (by omega), mul_zero]
    rw [h, op_X_pow, ip_smul_left, sub_eq_add_neg, ← neg_smul, ip_add_right, ip_smul_right,
      ip_smul_right, neg_mul, h2, neg_zero, add_zero, ← sub_eq_zero, ← sub_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h0 => ?_
    exact hm.ne' (index_inj (sub_eq_zero.1 h0))

/-- An eigenvector for `k(k+1)` is perpendicular to all polynomials of degree less than `k`. -/
theorem ip_eq_zero {k : ℕ} {f : ℝ[X]} (h : op f = ((k : ℝ) * (k + 1)) • f) {q : ℝ[X]}
    (hq : q ∈ degreeLT ℝ k) : ip f q = 0 := by
  classical
  rw [degreeLT_eq_span_X_pow] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    exact ip_X_pow h m hm
  | zero => simp [ip]
  | add p q _ _ hp hq => rw [ip_add_right, hp, hq, add_zero]
  | smul c q _ hq => rw [ip_smul_right, hq, mul_zero]

/-- The claim `m5`. -/
theorem certificate (n : ℕ) :
    -- the space is that of the polynomials of degree at most `n`; `T n` maps it into itself
    -- (this is its type) and it is `f ↦ -((1 - x²) f')'`
    (∀ f : ℝ[X], f ∈ degreeLT ℝ (n + 1) ↔ f.natDegree ≤ n) ∧
    (∀ f : degreeLT ℝ (n + 1),
      (T n f : ℝ[X]) = -derivative ((1 - X ^ 2) * derivative (f : ℝ[X]))) ∧
    -- it is self-adjoint for the integral of the product from `-1` to `1`
    (∀ f g : degreeLT ℝ (n + 1), ip (T n f) g = ip f (T n g)) ∧
    -- the values on the powers of `x` (for `k = 0, 1` the last factor `k(k-1)` is 0)
    (∀ (k : ℕ) (hk : (X ^ k : ℝ[X]) ∈ degreeLT ℝ (n + 1)),
      (T n ⟨X ^ k, hk⟩ : ℝ[X])
        = ((k : ℝ) * (k + 1)) • X ^ k - ((k : ℝ) * (k - 1)) • X ^ (k - 2)) ∧
    -- the eigenvalues are exactly the numbers `k(k+1)` for `k = 0, ..., n`
    (∀ μ : ℝ, Module.End.HasEigenvalue (T n) μ ↔ ∃ k ≤ n, μ = (k : ℝ) * (k + 1)) ∧
    -- each has exactly one eigenvector up to a factor
    (∀ k ≤ n, ∃ f, Module.End.HasEigenvector (T n) ((k : ℝ) * (k + 1)) f ∧
      ∀ g, Module.End.HasEigenvector (T n) ((k : ℝ) * (k + 1)) g → ∃ c : ℝ, g = c • f) ∧
    -- it has degree `k` and is perpendicular to all polynomials of smaller degree
    (∀ k ≤ n, ∀ f, Module.End.HasEigenvector (T n) ((k : ℝ) * (k + 1)) f →
      (f : ℝ[X]).degree = k ∧ ∀ q : ℝ[X], q.degree < k → ip f q = 0) := by
  -- an eigenvector of `T n` is a polynomial of the space with `Tf = μ f`, not 0
  have hiff : ∀ (μ : ℝ) (f : degreeLT ℝ (n + 1)), Module.End.HasEigenvector (T n) μ f ↔
      op (f : ℝ[X]) = μ • (f : ℝ[X]) ∧ (f : ℝ[X]) ≠ 0 := by
    intro μ f
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, ← Subtype.coe_inj, Ne,
      ← Subtype.coe_inj]
    rfl
  have hdeg : ∀ f : ℝ[X], f ∈ degreeLT ℝ (n + 1) ↔ f.natDegree ≤ n := by
    intro f
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]
  have hex : ∀ k ≤ n, ∃ f, Module.End.HasEigenvector (T n) ((k : ℝ) * (k + 1)) f := by
    intro k hk
    obtain ⟨f, hf, hf0, h⟩ := exists_eigenvector k
    exact ⟨⟨f, degreeLT_mono (by omega) hf⟩, (hiff _ _).2 ⟨h, hf0⟩⟩
  refine ⟨hdeg, fun f => rfl, fun f g => selfAdjoint f g, fun k _ => op_X_pow k,
    fun μ => ⟨fun h => ?_, ?_⟩, fun k hk => ?_, fun k _ f hf => ?_⟩
  · obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    obtain ⟨h1, h2⟩ := (hiff _ _).1 hf
    exact ⟨(f : ℝ[X]).natDegree, (hdeg _).1 f.2, eigenvalue_eq h2 h1⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨f, hf⟩ := hex k hk
    exact Module.End.hasEigenvalue_of_hasEigenvector hf
  · obtain ⟨f, hf⟩ := hex k hk
    refine ⟨f, hf, fun g hg => ?_⟩
    obtain ⟨c, hc⟩ := unique ((hiff _ _).1 hf).2 ((hiff _ _).1 hf).1 ((hiff _ _).1 hg).1
    exact ⟨c, Subtype.ext hc⟩
  · obtain ⟨h1, h2⟩ := (hiff _ _).1 hf
    refine ⟨?_, fun q hq => ip_eq_zero h1 (mem_degreeLT.2 hq)⟩
    rw [degree_eq_natDegree h2, ← index_inj (eigenvalue_eq h2 h1)]

end Arche.Developments.TiltedEllipse.Claim5
