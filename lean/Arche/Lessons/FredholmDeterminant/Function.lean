import Arche.Lessons.FredholmDeterminant.Zero
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open Filter Topology Asymptotics
open scoped InnerProductSpace Nat

namespace Arche.Lessons.FredholmDeterminant.Function
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace
open Determinant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- The function `D(z) = det(1+zT)`. -/
def D (T : H →L[ℂ] H) (z : ℂ) : ℂ := det (z • T)

/-! ### Step 1 -/

omit [CompleteSpace H] in
lemma smul_finite {F : H →L[ℂ] H} (hF : FiniteRank F) (z : ℂ) : FiniteRank (z • F) := by
  simpa using hF.mul_left (z • 1)

/-- For `F` of finite rank `D(z) = det(1+zM)` is a polynomial whose coefficient of `z` is
`tr M = tr F`. -/
lemma finite_polynomial {F : H →L[ℂ] H} (hF : FiniteRank F) :
    ∃ q : Polynomial ℂ, ∀ z, D F z = 1 + trace F * z + q.eval z * z ^ 2 := by
  have : FiniteDimensional ℂ F.range := hF
  let W := F.range
  have hW (x) : F x ∈ W := ⟨x, rfl⟩
  let b := stdOrthonormalBasis ℂ W
  let M := Matrix.of fun i j => ⟪(b i : H), F (b j)⟫_ℂ
  have tr : M.trace = trace F := by
    rw [trace_eq F W hW, LinearMap.trace_eq_sum_inner _ b]
    rfl
  refine ⟨(1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det.divX.divX, fun z => ?_⟩
  rw [D, det_finite (smul_finite hF z),
    detFin_matrix (z • F) W b fun x => W.smul_mem z (hW x), ← tr]
  refine Eq.trans ?_ (Matrix.det_one_add_smul z M)
  congr 1
  ext i j
  simp [M, Matrix.one_apply, inner_smul_right]

lemma finite_deriv {F : H →L[ℂ] H} (hF : FiniteRank F) :
    Differentiable ℂ (D F) ∧ deriv (D F) 0 = trace F := by
  obtain ⟨q, hq⟩ := finite_polynomial hF
  have e : D F = fun z => 1 + trace F * z + q.eval z * z ^ 2 := funext hq
  have dq : Differentiable ℂ fun z => q.eval z := q.differentiable
  refine ⟨by rw [e]; fun_prop, ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => 1 + trace F * z) (trace F) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (trace F)).const_add 1
  have h2 := (dq 0).hasDerivAt.mul ((hasDerivAt_id (0 : ℂ)).pow 2)
  rw [e]
  simpa using! (h1.add h2).deriv

/-- `D_n → D` uniformly on every disc, by part (e) of the theorem on determinants. -/
lemma locally_uniform {T : H →L[ℂ] H} (hT : TraceClass T) {F : ℕ → H →L[ℂ] H}
    (hF : ∀ n, FiniteRank (F n)) (f : Tendsto (fun n => traceNorm (F n - T)) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n => D (F n)) (D T) atTop Set.univ := by
  have tF (n) := TraceClass.of_finiteRank (hF n)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R', hR'⟩ := hK.isBounded.exists_norm_le
  let R := max R' 0
  have R0 : 0 ≤ R := le_max_right _ _
  obtain ⟨c', hc'⟩ := (norm_tendsto tF hT f).bddAbove_range
  let c := max c' (traceNorm T)
  have cF (n) : traceNorm (F n) ≤ c := (hc' ⟨n, rfl⟩).trans (le_max_left _ _)
  have cT : traceNorm T ≤ c := le_max_right _ _
  have lim := (f.const_mul R).mul_const (Real.exp ((2 + 2 * R * c) ^ 2 / 2))
  rw [mul_zero, zero_mul] at lim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [lim.eventually_lt_const hε] with n hn z hz
  have zR : ‖z‖ ≤ R := (hR' z hz).trans (le_max_left _ _)
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((estimate ((tF n).smul z) (hT.smul z)).trans ?_) hn
  rw [← smul_sub, TraceNorm.smul ((tF n).sub hT), TraceNorm.smul (tF n), TraceNorm.smul hT]
  have a := mul_le_mul zR (cF n) (TraceNorm.nonneg _) R0
  have b := mul_le_mul zR cT (TraceNorm.nonneg _) R0
  have a0 := mul_nonneg (norm_nonneg z) (TraceNorm.nonneg (F n))
  have b0 := mul_nonneg (norm_nonneg z) (TraceNorm.nonneg T)
  have sq := pow_le_pow_left₀ (show 0 ≤ 2 + ‖z‖ * traceNorm (F n) + ‖z‖ * traceNorm T by linarith)
    (show _ ≤ 2 + 2 * R * c by linarith) 2
  refine mul_le_mul (mul_le_mul_of_nonneg_right zR (TraceNorm.nonneg _))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (mul_nonneg R0 (TraceNorm.nonneg _))

/-- Part (a): `D` is holomorphic, `D(0) = 1`, `D'(0) = tr T`. -/
theorem holomorphic {T : H →L[ℂ] H} (hT : TraceClass T) :
    Differentiable ℂ (D T) ∧ D T 0 = 1 ∧ deriv (D T) 0 = trace T := by
  obtain ⟨F, hF, f⟩ := exists_seq hT
  have tF (n) := TraceClass.of_finiteRank (hF n)
  have u := locally_uniform hT hF f
  have dF : ∀ᶠ n in atTop, DifferentiableOn ℂ (D (F n)) Set.univ :=
    .of_forall fun n => (finite_deriv (hF n)).1.differentiableOn
  refine ⟨differentiableOn_univ.mp (u.differentiableOn dF isOpen_univ),
    by rw [D, zero_smul, Zero.det_zero], ?_⟩
  have l1 := (u.deriv dF isOpen_univ).tendsto_at (Set.mem_univ 0)
  have l2 : Tendsto (fun n => trace (F n)) atTop (𝓝 (trace T)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) f
    rw [← trace_sub (tF n) hT]
    exact TraceNorm.trace_le ((tF n).sub hT)
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  exact (finite_deriv (hF n)).2.symm

/-- Part (a): the zeros are the numbers `-1/λ` for the eigenvalues `λ ≠ 0` of `T`. -/
theorem zeros {T : H →L[ℂ] H} (hT : TraceClass T) (z : ℂ) :
    D T z = 0 ↔ ∃ l : ℂ, l ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap l ∧ z = -(1 / l) := by
  constructor
  · intro h
    have z0 : z ≠ 0 := by
      rintro rfl
      rw [(holomorphic hT).2.1] at h
      exact one_ne_zero h
    obtain ⟨x, hx, kx⟩ := Zero.kernel (hT.smul z) fun u =>
      (Zero.unit_iff (hT.smul z)).mp u h
    refine ⟨-(1 / z), by simpa using z0, ?_, by simp⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)⟩
    have k : x + z • T x = 0 := kx
    change T x = -(1 / z) • x
    have k' : x = -(z • T x) := eq_neg_of_add_eq_zero_left k
    calc T x = (1 / z * z) • T x := by rw [one_div_mul_cancel z0, one_smul]
      _ = -(1 / z) • -(z • T x) := by module
      _ = _ := by rw [← k']
  · rintro ⟨l, l0, he, rfl⟩
    by_contra h
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have e : T x = l • x := Module.End.mem_eigenspace_iff.mp hx.1
    refine hx.2 ((bijective_of_isUnit ((Zero.unit_iff (hT.smul _)).mpr h)).1 ?_)
    rw [map_zero]
    change x + -(1 / l) • T x = 0
    rw [e, smul_smul, neg_mul, one_div_mul_cancel l0, neg_one_smul, add_neg_cancel]

/-! ### Step 2 -/

omit [CompleteSpace H] in
lemma pow_norm (T : H →L[ℂ] H) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  rcases n.eq_zero_or_pos with rfl | h
  · simpa using! ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
  · exact norm_pow_le' T h

/-- `e^{tT} - 1 = T Q` for `Q = ∑_{n ≥ 1} tⁿ Tⁿ⁻¹ / n!`, and `‖Q - t‖ ≤ |t|² e^{‖T‖}`. -/
theorem exp_factor (T : H →L[ℂ] H) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ∃ Q : H →L[ℂ] H, NormedSpace.exp (t • T) - 1 = T * Q ∧
      ‖Q - t • (1 : H →L[ℂ] H)‖ ≤ ‖t‖ ^ 2 * Real.exp ‖T‖ := by
  let q := fun n : ℕ => (t ^ (n + 1) * (((n + 1)! : ℂ))⁻¹) • T ^ n
  have real : HasSum (fun n : ℕ => ‖T‖ ^ (n + 1) / (n + 1)!) (Real.exp ‖T‖ - 1) := by
    have h : HasSum (fun n : ℕ => ‖T‖ ^ n / n !) (Real.exp ‖T‖) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖T‖
    simpa using (hasSum_nat_add_iff' 1).mpr h
  have b (n) : ‖q (n + 1)‖ ≤ ‖t‖ ^ 2 * (‖T‖ ^ (n + 1) / (n + 1)!) := by
    simp only [q, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have h1 : ‖t‖ ^ (n + 1 + 1) ≤ ‖t‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) ht (by omega)
    have h2 : (((n + 1 + 1)! : ℝ))⁻¹ ≤ ((n + 1)! : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
    calc _ ≤ ‖t‖ ^ 2 * ((n + 1)! : ℝ)⁻¹ * ‖T‖ ^ (n + 1) := by
          refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
            (pow_norm T _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have s1 : Summable fun n => q (n + 1) := .of_norm_bounded (real.summable.mul_left _) b
  have s : HasSum q (∑' n, q n) := ((summable_nat_add_iff 1).mp s1).hasSum
  refine ⟨∑' n, q n, ?_, ?_⟩
  · have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • T)
    have h' := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul] at h'
    refine h'.unique ((s.mul_left T).congr_fun fun n => ?_)
    simp only [q]
    rw [smul_pow, smul_smul, mul_smul_comm, ← pow_succ', mul_comm]
  · have h := (hasSum_nat_add_iff' 1).mpr s
    have q0 : q 0 = t • 1 := by simp [q]
    rw [Finset.sum_range_one, q0] at h
    refine (h.norm_le_of_bounded (real.mul_left (‖t‖ ^ 2)) b).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `e^T - 1` is a trace class operator. -/
theorem exp_traceClass {T : H →L[ℂ] H} (hT : TraceClass T) :
    TraceClass (NormedSpace.exp T - 1) := by
  obtain ⟨Q, h, _⟩ := exp_factor T (t := 1) (by simp)
  rw [one_smul] at h
  exact h ▸ hT.mul_right Q

/-- The function `φ(t) = det(e^{tT})` of a real variable. -/
def phi (T : H →L[ℂ] H) (t : ℝ) : ℂ := det (NormedSpace.exp ((t : ℂ) • T) - 1)

/-- `φ(s+t) = φ(s) φ(t)`. -/
theorem phi_add {T : H →L[ℂ] H} (hT : TraceClass T) (s t : ℝ) :
    phi T (s + t) = phi T s * phi T t := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [phi, phi, phi, ← (multiplicative (exp_traceClass (hT.smul s))
    (exp_traceClass (hT.smul t))).2, add_sub_cancel, add_sub_cancel, Complex.ofReal_add, add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left _).smul_right _)]

/-- `|φ(t) - D(t)| ≤ C t²` for `|t| ≤ 1`. -/
theorem phi_near {T : H →L[ℂ] H} (hT : TraceClass T) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 → ‖phi T t - D T t‖ ≤ C * t ^ 2 := by
  let n := traceNorm T
  let E := Real.exp ‖T‖
  have n0 : 0 ≤ n := TraceNorm.nonneg T
  have E0 : 0 < E := Real.exp_pos _
  refine ⟨n * E * Real.exp ((2 + (n * E + n) + n) ^ 2 / 2), fun t ht => ?_⟩
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by simpa using ht
  obtain ⟨Q, h, hQ⟩ := exp_factor T ht'
  have tE := exp_traceClass (hT.smul (t : ℂ))
  have tt := hT.smul (t : ℂ)
  have sq : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by simp
  rw [sq] at hQ
  have t2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  have d : traceNorm (NormedSpace.exp ((t : ℂ) • T) - 1 - (t : ℂ) • T) ≤ n * (t ^ 2 * E) := by
    have : NormedSpace.exp ((t : ℂ) • T) - 1 - (t : ℂ) • T = T * (Q - (t : ℂ) • 1) := by
      rw [h, mul_sub, mul_smul_comm, mul_one]
    rw [this]
    exact (TraceNorm.mul_right hT _).trans (mul_le_mul_of_nonneg_left hQ n0)
  have d1 : n * (t ^ 2 * E) ≤ n * E :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left E0.le t2) n0
  have b : traceNorm ((t : ℂ) • T) ≤ n := by
    rw [TraceNorm.smul hT]; exact mul_le_of_le_one_left n0 ht'
  have a : traceNorm (NormedSpace.exp ((t : ℂ) • T) - 1) ≤ n * E + n := by
    have := TraceNorm.add (tE.sub tt) tt
    rw [sub_add_cancel] at this
    linarith
  have a0 := TraceNorm.nonneg (NormedSpace.exp ((t : ℂ) • T) - 1)
  have b0 := TraceNorm.nonneg ((t : ℂ) • T)
  refine (estimate tE tt).trans ?_
  have p := pow_le_pow_left₀ (show 0 ≤ 2 + traceNorm (NormedSpace.exp ((t : ℂ) • T) - 1) +
    traceNorm ((t : ℂ) • T) by linarith) (show _ ≤ 2 + (n * E + n) + n by linarith) 2
  calc _ ≤ (n * (t ^ 2 * E)) * Real.exp ((2 + (n * E + n) + n) ^ 2 / 2) :=
        mul_le_mul d (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `φ` is differentiable at `0` with `φ'(0) = D'(0) = tr T`. -/
theorem phi_deriv_zero {T : H →L[ℂ] H} (hT : TraceClass T) :
    HasDerivAt (phi T) (trace T) 0 := by
  obtain ⟨C, hC⟩ := phi_near hT
  have small : HasDerivAt (fun t : ℝ => phi T t - D T t) 0 0 := by
    have O : (fun t : ℝ => phi T t - D T t) =O[𝓝 0] fun t : ℝ => ‖t - 0‖ ^ 2 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
      simpa using hC t (by simpa using ht)
    simpa using (O.hasFDerivAt (𝕜 := ℝ) one_lt_two).hasDerivAt
  obtain ⟨dD, _, d0⟩ := holomorphic hT
  have hD : HasDerivAt (fun t : ℝ => D T t) (trace T) 0 := by
    have h := (dD ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
    rwa [Complex.ofReal_zero, d0] at h
  exact ((small.add hD).congr_deriv (zero_add _)).congr_of_eventuallyEq
    (.of_forall fun t => (sub_add_cancel (phi T t) (D T t)).symm)

/-- Part (b): `φ' = φ · tr T`, so `φ(s) e^{-s tr T}` is constant. -/
theorem exp_det {T : H →L[ℂ] H} (hT : TraceClass T) :
    det (NormedSpace.exp T - 1) = Complex.exp (trace T) := by
  have d (s : ℝ) : HasDerivAt (phi T) (phi T s * trace T) s := by
    have h : HasDerivAt (fun u : ℝ => phi T s * phi T (u - s)) (phi T s * trace T) s := by
      have h0 : HasDerivAt (phi T) (trace T) (s - s) := by rw [sub_self]; exact phi_deriv_zero hT
      exact (h0.comp_sub_const s s).const_mul _
    refine h.congr_of_eventuallyEq (.of_forall fun u => ?_)
    beta_reduce
    rw [← phi_add hT, add_sub_cancel]
  have e (s : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (-(s * trace T)))
      (Complex.exp (-(s * trace T)) * -trace T) s := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (trace T)).neg.cexp
    simpa using! this
  have p (s : ℝ) : HasDerivAt (fun s : ℝ => phi T s * Complex.exp (-(s * trace T))) 0 s := by
    convert (d s).mul (e s) using 1
    ring
  have c := is_const_of_deriv_eq_zero (fun s => (p s).differentiableAt) (fun s => (p s).deriv) 1 0
  have p0 : phi T 0 = 1 := by simp [phi, Zero.det_zero]
  simp only [p0, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, neg_zero,
    Complex.exp_zero, mul_one] at c
  have p1 : phi T 1 = det (NormedSpace.exp T - 1) := by simp [phi]
  rw [← p1, ← mul_one (phi T 1), ← Complex.exp_zero, ← neg_add_cancel (trace T), Complex.exp_add,
    ← mul_assoc, c, one_mul]

/-! ### Step 3 -/

/-- Part (c): the finite sections have diagonal matrices. The product runs over the finite sets
of basis vectors, so it does not depend on an order; the basis may be finite or infinite. -/
theorem product (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : TraceClass T) {l : ι → ℂ}
    (hl : ∀ j, T (e j) = l j • e j) :
    (Summable fun j => ‖l j‖) ∧ ∀ z, HasProd (fun j => 1 + z * l j) (D T z) := by
  classical
  have diag (i j) : ⟪e i, T (e j)⟫_ℂ = if i = j then l j else 0 := by
    rw [hl, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]; simp
  refine ⟨by simpa [diag] using (trace_hasSum e hT).1, fun z => ?_⟩
  have h := det_tendsto (l := atTop) (hT.smul z) (fun s => by
    rw [mul_assoc]; exact TraceNorm.finiteRank_proj_mul e s _) (TraceNorm.compress e (hT.smul z))
  refine h.congr fun s => ?_
  rw [section_det e (z • T) (Subtype.val : s → ι) Subtype.val_injective s fun i => by simp]
  have m : (Matrix.of fun i j : s => (if i = j then 1 else 0) + ⟪e i, (z • T) (e j)⟫_ℂ) =
      Matrix.diagonal fun j : s => 1 + z * l j := by
    ext i j
    rw [Matrix.of_apply, smul_apply, inner_smul_right, diag, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Subtype.val_injective.ne hij]
  rw [m, Matrix.det_diagonal]
  exact Finset.prod_coe_sort s fun j => 1 + z * l j

/-- ana.fredholm.determinant-function.proof, all parts, with `D T z = det(1+zT)` and `det(e^T)`
written `det (e^T - 1)`. -/
theorem determinantFunction (T : H →L[ℂ] H) (hT : T ∈ Trace.space H) :
    (Differentiable ℂ (D T) ∧ D T 0 = 1 ∧ deriv (D T) 0 = trace T ∧
      ∀ z, D T z = 0 ↔
        ∃ l : ℂ, l ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap l ∧ z = -(1 / l)) ∧
    (NormedSpace.exp T - 1 ∈ Trace.space H ∧
      det (NormedSpace.exp T - 1) = Complex.exp (trace T)) ∧
    (∀ (w : Set H) (e : HilbertBasis w ℂ H) (l : w → ℂ), (∀ j, T (e j) = l j • e j) →
      (Summable fun j => ‖l j‖) ∧ ∀ z, HasProd (fun j => 1 + z * l j) (D T z)) ∧
    (∀ (e : HilbertBasis ℕ ℂ H) (l : ℕ → ℂ), (∀ j, T (e j) = l j • e j) →
      (Summable fun j => ‖l j‖) ∧
        ∀ z, Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + z * l j)) atTop (𝓝 (D T z))) ∧
    (∀ (n : ℕ) (e : HilbertBasis (Fin n) ℂ H) (l : Fin n → ℂ), (∀ j, T (e j) = l j • e j) →
      ∀ z, D T z = ∏ j, (1 + z * l j)) := by
  obtain ⟨a, b, c⟩ := holomorphic hT
  refine ⟨⟨a, b, c, zeros hT⟩, ⟨exp_traceClass hT, exp_det hT⟩,
    fun w e l hl => product e hT hl, fun e l hl => ?_, fun n e l hl z => ?_⟩
  · exact ⟨(product e hT hl).1, fun z => ((product e hT hl).2 z).tendsto_prod_nat⟩
  · exact ((product e hT hl).2 z).unique (hasProd_fintype _)

end Arche.Lessons.FredholmDeterminant.Function
