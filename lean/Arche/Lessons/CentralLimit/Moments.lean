import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.Levy

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.Moments

open Arche.Lessons.LimitTheorems
open scoped Real NNReal Nat

/-- The normal law with mean `0` and variance `1`. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

lemma density (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * Real.exp (-x^2/2) := by
  simp [gaussianPDFReal]

lemma densityDeriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => (√(2*π))⁻¹ * Real.exp (-y^2/2))
      ((√(2*π))⁻¹ * (Real.exp (-x^2/2) * (-(2*x)/2))) x := by
    have := (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp).const_mul (√(2*π))⁻¹
    simpa using this
  rw [show gaussianPDFReal 0 1 = fun y : ℝ => (√(2*π))⁻¹ * Real.exp (-y^2/2) from
    funext density]
  convert h using 1
  ring

lemma normalIntegrable (f : ℝ → ℝ) :
    Integrable f γ ↔ Integrable (fun x => f x * gaussianPDFReal 0 1 x) := by
  rw [γ, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

lemma normalMean (f : ℝ → ℝ) : (∫ x, f x ∂γ) = ∫ x, f x * gaussianPDFReal 0 1 x := by
  rw [γ, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [mul_comm]

/-- Integration by parts for the normal law: the derivative of `k` times the density has
the integral zero. -/
lemma parts {k k' : ℝ → ℝ} (d : ∀ x, HasDerivAt k (k' x) x) (i : Integrable k γ)
    (i' : Integrable k' γ) (ix : Integrable (fun x => x * k x) γ) :
    (∫ x, x * k x ∂γ) = ∫ x, k' x ∂γ := by
  have j := (normalIntegrable _).mp i
  have j' := (normalIntegrable _).mp i'
  have jx := (normalIntegrable _).mp ix
  have z := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => k x * gaussianPDFReal 0 1 x)
    (f' := fun x => k' x * gaussianPDFReal 0 1 x - x * k x * gaussianPDFReal 0 1 x)
    (fun x => by convert (d x).mul (densityDeriv x) using 1; ring) (j'.sub jx) j
  rw [integral_sub j' jx, ← normalMean, ← normalMean] at z
  linarith

lemma powInt (k : ℕ) : Integrable (fun x : ℝ => x^k) γ :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) k

/-- Step 1, the recursion. -/
lemma recursion (k : ℕ) (_ : 1 ≤ k) : (∫ x, x^(k+1) ∂γ) = k * ∫ x, x^(k-1) ∂γ := by
  have h := parts (k := fun x => x^k) (k' := fun x => k * x^(k-1)) (fun x => hasDerivAt_pow k x)
    (powInt k) ((powInt (k-1)).const_mul _)
    ((powInt (k+1)).congr (Eventually.of_forall fun x => pow_succ' x k))
  rw [integral_const_mul] at h
  simpa only [pow_succ'] using h

lemma first : (∫ x, x ∂γ) = 0 := by
  have h := parts (k := fun _ => 1) (k' := fun _ => 0) (fun x => hasDerivAt_const x 1)
    (integrable_const _) (integrable_const _) (by simpa using powInt 1)
  simpa only [mul_one, integral_zero] using h

lemma odd (j : ℕ) : (∫ x, x^(2*j+1) ∂γ) = 0 := by
  induction j with
  | zero => simpa only [mul_zero, zero_add, pow_one] using first
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+2)+1 by ring, recursion _ (by omega),
      show 2*j+2-1 = 2*j+1 by omega, ih, mul_zero]

lemma even (j : ℕ) : (∫ x, x^(2*j) ∂γ) = (2*j)! / (2^j * j !) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by ring, recursion _ (by omega),
      show 2*j+1-1 = 2*j by omega, ih, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The rest of the exponential series at `ix`. -/
def rest (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (x*Complex.I) - ∑ k ∈ Finset.range m, (x*Complex.I)^k / k !

lemma restDeriv (m : ℕ) (x : ℝ) :
    HasDerivAt (rest (m+1)) (Complex.I * rest m x) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)*Complex.I) Complex.I x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.mul_const Complex.I
  have hs : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (m+1), ((y:ℂ)*Complex.I)^k / (k ! : ℂ))
      (Complex.I * ∑ k ∈ Finset.range m, ((x:ℂ)*Complex.I)^k / (k ! : ℂ)) x := by
    have h := HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun k _ =>
      (hx.fun_pow k).div_const (k ! : ℂ))
    convert h using 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := Nat.cast_ne_zero (R := ℂ).mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ]
    push_cast
    have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  convert hx.cexp.sub hs using 1
  · rfl
  · rw [rest, mul_sub, mul_comm Complex.I]

/-- Taylor's formula for the rotating number. -/
lemma taylor (m : ℕ) (x : ℝ) : ‖rest m x‖ ≤ |x|^m / m ! := by
  induction m generalizing x with
  | zero => simp [rest, Complex.norm_exp]
  | succ m ih =>
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => rest (m+1) (t*x)) (x • (Complex.I * rest m (t*x))) t :=
      HasDerivAt.scomp (h := fun t : ℝ => t*x) t (restDeriv m (t*x)) (by simpa using (hasDerivAt_id' t).mul_const x)
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (f := fun t : ℝ => rest (m+1) (t*x)) (f' := fun t => x • (Complex.I * rest m (t*x)))
      (B := fun t => t^(m+1) * (|x|^(m+1) / (m+1)!)) (B' := fun t => t^m * (|x|^(m+1) / m !))
      (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
      (by simp [rest, Finset.sum_range_succ']) (fun t => by
        convert (hasDerivAt_pow (m+1) t).mul_const (|x|^(m+1) / (m+1)!) using 1
        rw [Nat.factorial_succ]
        push_cast
        have : (m:ℝ)+1 ≠ 0 := by positivity
        field_simp) (fun t ht => by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (ih (t*x)) (abs_nonneg x)).trans_eq ?_
        rw [abs_mul, abs_of_nonneg ht.1]
        ring) (right_mem_Icc.mpr zero_le_one)
    simpa using h

/-- Step 2: the moments below `2j` give the characteristic function up to a small error. -/
lemma error (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (fin : ∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) ρ) (t : ℝ) (j : ℕ) :
    ‖charFun ρ t - ∑ k ∈ Finset.range (2*j), (t*Complex.I)^k / k ! * ((∫ x, x^k ∂ρ : ℝ) : ℂ)‖
      ≤ t^(2*j) / (2*j)! * ∫ x, x^(2*j) ∂ρ := by
  have ip (k : ℕ) : Integrable (fun x : ℝ => x^k) ρ :=
    (fin k).mono (by fun_prop) (Eventually.of_forall fun x => by simp)
  have ic (k : ℕ) : Integrable (fun x : ℝ => (t*Complex.I)^k / k ! * ((x^k : ℝ) : ℂ)) ρ :=
    (ip k).ofReal.const_mul _
  have ie : Integrable (fun x : ℝ => Complex.exp (t*x*Complex.I)) ρ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
      simp [Complex.norm_exp])
  have eq : charFun ρ t - ∑ k ∈ Finset.range (2*j), (t*Complex.I)^k / k ! *
      ((∫ x, x^k ∂ρ : ℝ) : ℂ) = ∫ x, rest (2*j) (t*x) ∂ρ := by
    simp_rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [charFun_apply_real, ← integral_finsetSum _ (fun k _ => ic k),
      ← integral_sub ie (integrable_finsetSum _ fun k _ => ic k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rest]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ip (2*j)).const_mul _) (Eventually.of_forall fun x => ?_)
  refine (taylor (2*j) (t*x)).trans_eq ?_
  rw [(even_two_mul j).pow_abs, mul_pow]
  ring

/-- Step 3: the characteristic functions converge. -/
lemma converge (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (fin : ∀ n, ∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) (ρ n))
    (lim : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ x, x^k ∂ρ n) atTop (𝓝 (∫ x, x^k ∂γ)))
    (t : ℝ) : Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (charFun γ t)) := by
  have lim' (k : ℕ) : Tendsto (fun n => ∫ x, x^k ∂ρ n) atTop (𝓝 (∫ x, x^k ∂γ)) := by
    rcases k.eq_zero_or_pos with rfl | h
    · simp
    · exact lim k h
  have value (j : ℕ) : t^(2*j) / (2*j)! * (∫ x, x^(2*j) ∂γ) = (t^2/2)^j / j ! := by
    rw [even, div_pow, ← pow_mul]
    have := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero (2*j))
    field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨j, hj⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (t^2/2)).eventually
    (gt_mem_nhds (half_pos he))).exists
  let A (σ : Measure ℝ) := ∑ k ∈ Finset.range (2*j), (t*Complex.I)^k / k ! *
    ((∫ x, x^k ∂σ : ℝ) : ℂ)
  have hA : Tendsto (fun n => ‖A (ρ n) - A γ‖) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mp
    exact tendsto_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (lim' k)).const_mul _
  have hr := (hA.add ((lim' (2*j)).const_mul (t^(2*j) / (2*j)!))).add_const
    (t^(2*j) / (2*j)! * ∫ x, x^(2*j) ∂γ)
  rw [value, zero_add] at hr
  filter_upwards [hr.eventually (gt_mem_nhds (show _ < ε by linarith))] with n hn
  have e := error (ρ n) (fin n) t j
  have f := error γ (fun k => (powInt k).abs.congr (Eventually.of_forall fun x => abs_pow x k)) t j
  rw [value] at f
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  rw [show charFun (ρ n) t - charFun γ t = (A (ρ n) - A γ) + (charFun (ρ n) t - A (ρ n))
    - (charFun γ t - A γ) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right e _)) f)

/-- Convergence of the characteristic functions to that of the normal law gives convergence in
distribution, by the theorem of Lévy. -/
lemma byChar (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ t, Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (charFun γ t))) :
    Weak.CdfConv ρ γ := by
  obtain ⟨σ, pr, eq, conv⟩ := Levy.continuity ρ h (Levy.basic γ).1.continuousAt
  have same := Levy.uniqueness eq
  unfold Weak.CdfConv at conv ⊢
  rwa [same] at conv

/-- Step 4: part (b) for laws. -/
lemma laws (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (fin : ∀ n, ∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) (ρ n))
    (lim : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ x, x^k ∂ρ n) atTop (𝓝 (∫ x, x^k ∂γ))) :
    Weak.CdfConv ρ γ := byChar ρ (converge ρ fin lim)

/-- prob.central-limit.moments.proof. The normal moments, and convergence in distribution
from the convergence of all moments. -/
theorem moments :
    ((∫ x, x^0 ∂γ) = 1 ∧ (∫ x, x ∂γ) = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) γ) ∧
      (∀ k : ℕ, 1 ≤ k → (∫ x, x^(k+1) ∂γ) = k * ∫ x, x^(k-1) ∂γ) ∧
      (∀ k : ℕ, Odd k → (∫ x, x^k ∂γ) = 0) ∧
      ∀ j : ℕ, (∫ x, x^(2*j) ∂γ) = (2*j)! / (2^j * j !)) ∧
    ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ), (∀ n, Measurable (X n)) →
      (∀ n, ∀ k : ℕ, Integrable (fun ω => |X n ω|^k) (P n)) →
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ ω, X n ω^k ∂P n) atTop (𝓝 (∫ x, x^k ∂γ))) →
      Weak.CdfConv (fun n => (P n).map (X n)) γ := by
  refine ⟨⟨by simp, first, fun k => (powInt k).abs.congr (Eventually.of_forall fun x =>
    abs_pow x k), recursion, ?_, even⟩, ?_⟩
  · rintro k ⟨j, rfl⟩
    exact odd j
  · intro Ω _ P _ X m fin lim
    have pr (n : ℕ) : IsProbabilityMeasure ((P n).map (X n)) :=
      ⟨by rw [Measure.map_apply (m n) MeasurableSet.univ]; simp⟩
    refine laws _ (fun n k => ?_) (fun k hk => ?_)
    · exact (integrable_map_measure (by fun_prop) (m n).aemeasurable).mpr (fin n k)
    · refine (lim k hk).congr fun n => ?_
      rw [integral_map (m n).aemeasurable (by fun_prop)]

end Arche.Lessons.CentralLimit.Moments
