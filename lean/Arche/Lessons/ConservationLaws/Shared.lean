import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic

/-!
# Conservation laws: definitions and test functions

A point of the plane is `p = (x,t)`. The definitions are those of `ana.conservation.weak` and
`ana.conservation.entropy`. Then follow the partition of a test function and the remark on initial values
in `ana.conservation.weak`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws
noncomputable section

/-! ### Definitions -/

/-- `φ ∈ 𝓓(V)`: a real smooth function on the plane with compact support in `V`. -/
structure Test (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ V

/-- The partial derivative `h_x`. -/
def dx (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ h p (1, 0)

/-- The partial derivative `h_t`. -/
def dt (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ h p (0, 1)

/-- The half plane `t > 0`. -/
def Upper : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- `∫∫_V (U φ_t + F φ_x) dx dt`. -/
def pair (V : Set (ℝ × ℝ)) (U F φ : ℝ × ℝ → ℝ) : ℝ := ∫ p in V, (U p * dt φ p + F p * dx φ p)

/-- `q(a,b) = sgn(a-b)(f(a)-f(b))`. -/
def q (f : ℝ → ℝ) (a b : ℝ) : ℝ := Real.sign (a - b) * (f a - f b)

/-- A weak solution of `u_t + f(u)_x = 0` with the initial values `u₀`. Only the values of `u` for `t > 0`
matter. -/
structure IsWeakSolution (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable u
  bdd : ∃ M, ∀ p ∈ Upper, |u p| ≤ M
  weak : ∀ φ, Test univ φ → pair Upper u (fun p => f (u p)) φ + ∫ x, u₀ x * φ (x, 0) = 0

/-- An entropy solution of `u_t + f(u)_x = 0` with the initial values `u₀`. -/
structure IsEntropySolution (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable u
  bdd : ∃ M, ∀ p ∈ Upper, |u p| ≤ M
  entropy : ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) →
    0 ≤ pair Upper (fun p => |u p - k|) (fun p => q f (u p) k) φ
  initial : ∃ N : Set ℝ, volume N = 0 ∧ ∀ R > 0,
    Tendsto (fun t => ∫ x in -R..R, |u (x, t) - u₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0)

/-! ### The function `q` -/

section Q
variable {f : ℝ → ℝ} {a k : ℝ}

lemma q_of_ge (h : k ≤ a) : q f a k = f a - f k := by
  rcases h.eq_or_lt with rfl | h
  · simp [q]
  · rw [q, Real.sign_of_pos (sub_pos.mpr h), one_mul]

lemma q_of_le (h : a ≤ k) : q f a k = f k - f a := by
  rcases h.eq_or_lt with rfl | h
  · simp [q]
  · rw [q, Real.sign_of_neg (sub_neg.mpr h)]; ring

lemma q_symm (f : ℝ → ℝ) (a k : ℝ) : q f a k = q f k a := by
  rcases le_total a k with h | h
  · rw [q_of_le h, q_of_ge h]
  · rw [q_of_ge h, q_of_le h]

lemma q_continuous (hf : Continuous f) : Continuous fun p : ℝ × ℝ => q f p.1 p.2 := by
  have : (fun p : ℝ × ℝ => q f p.1 p.2) =
      fun p => if p.1 ≤ p.2 then f p.2 - f p.1 else f p.1 - f p.2 := by
    funext p
    split_ifs with h
    · exact q_of_le h
    · exact q_of_ge (not_le.mp h).le
  rw [this]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_snd
    fun p h => by rw [h]

end Q

/-! ### Test functions -/

section Basic
variable {V : Set (ℝ × ℝ)} {φ h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma Test.zero (hφ : Test V φ) (hp : p ∉ V) : φ p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hp (hφ.sub h)

lemma dx_zero (hp : p ∉ tsupport φ) : dx φ p = 0 := by
  rw [dx, image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl

lemma dt_zero (hp : p ∉ tsupport φ) : dt φ p = 0 := by
  rw [dt, image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)]; rfl

lemma Test.continuous_dx (hφ : Test V φ) : Continuous (dx φ) :=
  (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

lemma Test.continuous_dt (hφ : Test V φ) : Continuous (dt φ) :=
  (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

lemma Test.mono {W : Set (ℝ × ℝ)} (hφ : Test V φ) (h : V ⊆ W) : Test W φ :=
  ⟨hφ.smooth, hφ.compact, hφ.sub.trans h⟩

lemma continuousOn_dx {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) :
    ContinuousOn (dx h) W :=
  (hh.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const

lemma continuousOn_dt {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) :
    ContinuousOn (dt h) W :=
  (hh.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const

/-- A function that is continuous on `W ∩ S`, `W` open, and `0` outside a closed subset of `W` is
continuous on `S`. -/
lemma glue {W S K : Set (ℝ × ℝ)} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    (hc : ContinuousOn h (W ∩ S)) (hz : ∀ p ∉ K, h p = 0) : ContinuousOn h S := by
  intro p hp
  by_cases hpW : p ∈ W
  · exact (hc p ⟨hpW, hp⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hpW)) self_mem_nhdsWithin)
  · have : h =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hpW (hKW h)] with z hz' using hz z hz'
    exact (continuousAt_const.congr this.symm).continuousWithinAt

/-- A function continuous on a closed set `S` and `0` outside a compact set is integrable over `S`. -/
lemma integrableOn_of_zero {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {g : E → ℝ} {S K : Set E} (hS : IsClosed S) (hK : IsCompact K)
    (hc : ContinuousOn g S) (hz : ∀ p ∉ K, g p = 0) : IntegrableOn g S μ := by
  have h1 : IntegrableOn g (K ∩ S) μ :=
    (hc.mono inter_subset_right).integrableOn_compact' (hK.inter_right hS)
      (hK.measurableSet.inter hS.measurableSet)
  refine h1.of_forall_sdiff_eq_zero hS.measurableSet fun p hp => hz p fun h => hp.2 ⟨h, hp.1⟩

end Basic

/-! ### From local to global -/

section Global
variable {V : Set (ℝ × ℝ)} {U F φ : ℝ × ℝ → ℝ} {M C : ℝ}

/-- Two bounded measurable functions pair with every test function. -/
lemma pair_integrable (hV : MeasurableSet V) (hU : AEStronglyMeasurable U (volume.restrict V))
    (hF : AEStronglyMeasurable F (volume.restrict V)) (bU : ∀ p ∈ V, |U p| ≤ M) (bF : ∀ p ∈ V, |F p| ≤ C)
    (hφ : Test univ φ) :
    IntegrableOn (fun p => U p * dt φ p) V ∧ IntegrableOn (fun p => F p * dx φ p) V := by
  have cs : ∀ {h : ℝ × ℝ → ℝ}, (∀ p ∉ tsupport φ, h p = 0) → HasCompactSupport h := fun hh =>
    HasCompactSupport.intro hφ.compact.isCompact hh
  constructor
  · refine ((hφ.continuous_dt.integrable_of_hasCompactSupport
      (cs fun p hp => dt_zero hp)).integrableOn (s := V)).bdd_mul hU (c := M)
      ((ae_restrict_iff' hV).mpr (Eventually.of_forall bU))
  · refine ((hφ.continuous_dx.integrable_of_hasCompactSupport
      (cs fun p hp => dx_zero hp)).integrableOn (s := V)).bdd_mul hF (c := C)
      ((ae_restrict_iff' hV).mpr (Eventually.of_forall bF))

lemma dx_mul {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    dx (fun p => g p * h p) p = g p * dx h p + dx g p * h p := by
  simp only [dx]; rw [fderiv_fun_mul hg hh]; simp [mul_comm]

lemma dt_mul {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    dt (fun p => g p * h p) p = g p * dt h p + dt g p * h p := by
  simp only [dt]; rw [fderiv_fun_mul hg hh]; simp [mul_comm]

/-- The product of a smooth function with a test function. -/
lemma Test.mul_left {W : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hφ : Test V φ) (hρ : ContDiff ℝ ∞ ρ)
    (h : tsupport ρ ∩ V ⊆ W) : Test W fun p => ρ p * φ p :=
  ⟨hρ.mul hφ.smooth, hφ.compact.mul_left, fun _ hp =>
    h ⟨tsupport_mul_subset_left hp, hφ.sub (tsupport_mul_subset_right hp)⟩⟩

/-- A test function is a finite sum of test functions, each with its support in one set of an open cover. -/
lemma Test.split {ι : Type*} {O : ι → Set (ℝ × ℝ)} (hO : ∀ i, IsOpen (O i)) (hφ : Test V φ)
    (hc : V ⊆ ⋃ i, O i) : ∃ (J : Finset ι) (ψ : ι → ℝ × ℝ → ℝ), (∀ i, Test (O i ∩ V) (ψ i)) ∧
      (∀ p, φ p = ∑ i ∈ J, ψ i p) ∧ ((∀ p, 0 ≤ φ p) → ∀ i p, 0 ≤ ψ i p) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := modelWithCornersSelf ℝ (ℝ × ℝ))
    (isClosed_tsupport φ) O hO (hφ.sub.trans hc)
  have fin : {i | (Function.support (ρ i) ∩ tsupport φ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hφ.compact.isCompact
  refine ⟨fin.toFinset, fun i p => ρ i p * φ p, fun i => hφ.mul_left (ρ i).contMDiff.contDiff
    (inter_subset_inter_left _ (hρ i)), fun p => ?_, fun h i p => mul_nonneg (ρ.nonneg i p) (h p)⟩
  by_cases hp : p ∈ tsupport φ
  · have h1 := ρ.sum_eq_one hp
    rw [finsum_eq_sum_of_support_subset (s := fin.toFinset) _ (fun i hi => by
      simpa using ⟨p, hi, hp⟩)] at h1
    rw [← Finset.sum_mul, h1, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hp]

lemma pair_sum {ι : Type*} {J : Finset ι} {ψ : ι → ℝ × ℝ → ℝ}
    (hi : ∀ i ∈ J, IntegrableOn (fun p => U p * dt (ψ i) p + F p * dx (ψ i) p) V)
    (hψ : ∀ i ∈ J, ContDiff ℝ ∞ (ψ i)) (e : ∀ p, φ p = ∑ i ∈ J, ψ i p) :
    pair V U F φ = ∑ i ∈ J, pair V U F (ψ i) := by
  have ef : φ = fun p => ∑ i ∈ J, ψ i p := funext e
  simp only [pair]
  rw [← integral_finsetSum J hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have d : fderiv ℝ φ p = ∑ i ∈ J, fderiv ℝ (ψ i) p := by
    rw [ef]
    exact fderiv_fun_sum fun i hi => (hψ i hi).differentiable (by simp) p
  simp only [dt, dx, d, _root_.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- If the inequality holds for the test functions `≥ 0` of each set of an open cover, it holds for all
test functions `≥ 0`. -/
theorem local_global {ι : Type*} {O : ι → Set (ℝ × ℝ)} (hO : ∀ i, IsOpen (O i)) (hc : V ⊆ ⋃ i, O i)
    (hi : ∀ φ, Test univ φ → IntegrableOn (fun p => U p * dt φ p + F p * dx φ p) V)
    (h : ∀ i φ, Test (O i ∩ V) φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair V U F φ)
    (hφ : Test V φ) (h0 : ∀ p, 0 ≤ φ p) : 0 ≤ pair V U F φ := by
  obtain ⟨J, ψ, h1, h2, h3⟩ := hφ.split hO hc
  rw [pair_sum (fun i _ => hi _ ((h1 i).mono (subset_univ _))) (fun i _ => (h1 i).smooth) h2]
  exact Finset.sum_nonneg fun i _ => h i _ (h1 i) (h3 h0 i)

/-- The same for the equation. -/
theorem local_global_eq {ι : Type*} {O : ι → Set (ℝ × ℝ)} (hO : ∀ i, IsOpen (O i)) (hc : V ⊆ ⋃ i, O i)
    (hi : ∀ φ, Test univ φ → IntegrableOn (fun p => U p * dt φ p + F p * dx φ p) V)
    (h : ∀ i φ, Test (O i ∩ V) φ → pair V U F φ = 0) (hφ : Test V φ) : pair V U F φ = 0 := by
  obtain ⟨J, ψ, h1, h2, -⟩ := hφ.split hO hc
  rw [pair_sum (fun i _ => hi _ ((h1 i).mono (subset_univ _))) (fun i _ => (h1 i).smooth) h2]
  exact Finset.sum_eq_zero fun i _ => h i _ (h1 i)

/-- Only the part of `V` that contains the support matters. -/
lemma pair_restrict {W : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hWV : W ⊆ V) (hφ : Test W φ) :
    pair V U F φ = pair W U F φ := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hWV fun p hp => ?_
  rw [dx_zero fun h => hp.2 (hφ.sub h), dt_zero fun h => hp.2 (hφ.sub h)]; ring

/-- The cut-off `η(t/ε)`: `0` for `t ≤ ε` and `1` for `t ≥ 2ε`. -/
def eta (r : ℝ) : ℝ := Real.smoothTransition (r - 1)

lemma eta_smooth : ContDiff ℝ ∞ eta := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma eta_zero {r : ℝ} (h : r ≤ 1) : eta r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma eta_one {r : ℝ} (h : 2 ≤ r) : eta r = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma eta_abs (r : ℝ) : |eta r| ≤ 1 := by
  rw [eta, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

lemma eta_deriv {r : ℝ} : HasDerivAt eta (deriv eta r) r :=
  (eta_smooth.differentiable (by simp) r).hasDerivAt

lemma eta_deriv_zero {r : ℝ} (h : r ∉ Icc (1:ℝ) 2) : deriv eta r = 0 := by
  rcases not_and_or.mp h with h | h
  · have : eta =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (not_le.mp h)] with x hx using eta_zero hx.le
    rw [this.deriv_eq, deriv_const]
  · have : eta =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (not_le.mp h)] with x hx using eta_one hx.le
    rw [this.deriv_eq, deriv_const]

lemma eta_deriv_continuous : Continuous (deriv eta) := eta_smooth.continuous_deriv (by simp)

lemma eta_deriv_compact : HasCompactSupport (deriv eta) :=
  HasCompactSupport.intro isCompact_Icc fun _ h => eta_deriv_zero h

/-- `∫ η' = 1`. -/
lemma eta_integral : ∫ r in Ioi 0, deriv eta r = 1 := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (f := eta) (m := 1)
    (fun x _ => eta_deriv)
    (eta_deriv_continuous.integrable_of_hasCompactSupport eta_deriv_compact).integrableOn
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with x hx using (eta_one hx).symm))
  rwa [eta_zero (by norm_num), sub_zero] at this

/-- The slices of a test function have their support in one compact interval. -/
lemma Test.slab (hφ : Test univ φ) : ∃ R > 0, ∃ C ≥ 0, (∀ p, |φ p| ≤ C) ∧ ∀ x t, R < |x| → φ (x, t) = 0 := by
  obtain ⟨R, hR⟩ := hφ.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hφ.compact.exists_bound_of_continuous hφ.smooth.continuous
  refine ⟨|R| + 1, by positivity, C, (norm_nonneg _).trans (hC 0), hC, fun x t hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := (norm_fst_le (x, t)).trans (hR _ h)
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self R]

/-- For `t → 0` outside a null set `∫ u(x,t) φ(x,t) dx → ∫ u₀(x) φ(x,0) dx`. -/
lemma slice_tendsto {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} (hu : Measurable u) (bu : ∀ p ∈ Upper, |u p| ≤ M)
    (hu₀ : Measurable u₀) (bu₀ : ∀ x, |u₀ x| ≤ C) {N : Set ℝ}
    (hN : ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |u (x, t) - u₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0))
    (hφ : Test univ φ) :
    Tendsto (fun t => ∫ x, u (x, t) * φ (x, t)) (𝓝[Ioi 0 \ N] 0) (𝓝 (∫ x, u₀ x * φ (x, 0))) := by
  obtain ⟨R, hR, D, hD, bφ, zφ⟩ := hφ.slab
  have cφ := hφ.smooth.continuous
  have iB : ∀ c : ℝ, Integrable ((Icc (-R) R).indicator fun _ => c) := fun c =>
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have bd : ∀ {h : ℝ → ℝ} {c : ℝ} (t : ℝ), 0 ≤ c → (∀ x, |h x| ≤ c) →
      ∀ x, ‖h x * φ (x, t)‖ ≤ (Icc (-R) R).indicator (fun _ => c * D) x := by
    intro h c t hc hh x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hh x) (bφ _) (norm_nonneg _) hc
    · rw [indicator_of_notMem hx, zφ x t (not_le.mp fun h => hx (abs_le.mp h))]; simp
  have hC : 0 ≤ C := (abs_nonneg _).trans (bu₀ 0)
  have mφ : ∀ t, Measurable fun x => φ (x, t) := fun t => (cφ.comp (by fun_prop)).measurable
  have mu : ∀ t, Measurable fun x => u (x, t) - u₀ x := fun t =>
    (hu.comp (measurable_id.prodMk measurable_const)).sub hu₀
  -- `∫ u₀ φ(x,t) dx → ∫ u₀ φ(x,0) dx`
  have T2 : Tendsto (fun t => ∫ x, u₀ x * φ (x, t)) (𝓝[Ioi 0 \ N] 0) (𝓝 (∫ x, u₀ x * φ (x, 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence ((Icc (-R) R).indicator fun _ => C * D)
      (Eventually.of_forall fun t => (hu₀.mul (mφ t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall (bd t hC bu₀)) (iB _)
      (Eventually.of_forall fun x => ?_)
    have : Continuous fun t : ℝ => u₀ x * φ (x, t) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  -- `∫ (u - u₀) φ(x,t) dx → 0`
  have T1 : Tendsto (fun t => ∫ x, (u (x, t) - u₀ x) * φ (x, t)) (𝓝[Ioi 0 \ N] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hN R hR).mul_const D)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ii : Integrable fun x => (Icc (-R) R).indicator (fun x => |u (x, t) - u₀ x| * D) x := by
      refine (iB ((M + C) * D)).mono'
        (((mu t).norm.mul_const D).indicator measurableSet_Icc).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact (abs_sub _ _).trans (add_le_add (bu (x, t) ht.1) (bu₀ x))
      · simp [indicator_of_notMem hx]
    calc ‖∫ x, (u (x, t) - u₀ x) * φ (x, t)‖ ≤ ∫ x, ‖(u (x, t) - u₀ x) * φ (x, t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (Icc (-R) R).indicator (fun x => |u (x, t) - u₀ x| * D) x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ii
            (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Icc (-R) R
          · simp only [indicator_of_mem hx, norm_mul]
            exact mul_le_mul_of_nonneg_left (bφ _) (norm_nonneg _)
          · simp [indicator_of_notMem hx, zφ x t (not_le.mp fun h => hx (abs_le.mp h))]
      _ = (∫ x in -R..R, |u (x, t) - u₀ x|) * D := by
          rw [integral_indicator measurableSet_Icc, integral_mul_const,
            intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have := T1.add T2
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have i2 : Integrable fun x => u₀ x * φ (x, t) := (iB (C * D)).mono'
    (hu₀.mul (mφ t)).aestronglyMeasurable (Eventually.of_forall (bd t hC bu₀))
  have i1 : Integrable fun x => (u (x, t) - u₀ x) * φ (x, t) := (iB ((M + C) * D)).mono'
    ((mu t).mul (mφ t)).aestronglyMeasurable (Eventually.of_forall (bd t
      (add_nonneg ((abs_nonneg _).trans (bu (0, t) ht.1)) hC)
      fun x => (abs_sub _ _).trans (add_le_add (bu (x, t) ht.1) (bu₀ x))))
  rw [← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The remark on initial values in `ana.conservation.weak`: if the condition holds for the test functions
with support in `t > 0` and `u(·,t) → u₀` in the mean on bounded intervals, then `u` is a weak solution. -/
theorem weak_of_initial {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} (hf : Continuous f) (hu : Measurable u)
    (bu : ∀ p ∈ Upper, |u p| ≤ M) (hu₀ : Measurable u₀) (bu₀ : ∀ x, |u₀ x| ≤ C)
    (h : ∀ φ, Test Upper φ → pair Upper u (fun p => f (u p)) φ = 0)
    (hN : ∃ N : Set ℝ, volume N = 0 ∧
      ∀ R > 0, Tendsto (fun t => ∫ x in -R..R, |u (x, t) - u₀ x|) (𝓝[Ioi 0 \ N] 0) (𝓝 0)) :
    IsWeakSolution f u₀ u := by
  refine ⟨hu, ⟨M, bu⟩, fun φ hφ => ?_⟩
  obtain ⟨N, N0, hN⟩ := hN
  have A0 := slice_tendsto hu bu hu₀ bu₀ hN hφ
  have mU : MeasurableSet Upper := measurableSet_lt measurable_const measurable_snd
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf.continuousOn
  have hfu : Measurable fun p => f (u p) := hf.measurable.comp hu
  obtain ⟨i1, i2⟩ := pair_integrable mU hu.aestronglyMeasurable hfu.aestronglyMeasurable bu
    (fun p hp => hB _ (abs_le.mp (bu p hp))) hφ
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have εl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G : ℝ × ℝ → ℝ := fun p => u p * dt φ p + f (u p) * dx φ p
  let A : ℝ → ℝ := fun t => ∫ x, u (x, t) * φ (x, t)
  -- the test function `φ(x,t) η(t/ε)`
  have cut : ∀ n, (∫ p in Upper, G p * eta ((ε n)⁻¹ * p.2)) + ∫ r in Ioi 0, deriv eta r * A (ε n * r) = 0 := by
    intro n
    have hε := ε0 n
    let ρ : ℝ × ℝ → ℝ := fun p => eta ((ε n)⁻¹ * p.2)
    have sρ : ContDiff ℝ ∞ ρ := eta_smooth.comp (contDiff_const.mul contDiff_snd)
    have hsub : tsupport ρ ⊆ {p | ε n ≤ p.2} := by
      refine closure_minimal (fun p hp => ?_) (isClosed_le continuous_const continuous_snd)
      by_contra hc
      refine hp (eta_zero ?_)
      rw [inv_mul_le_iff₀ hε, mul_one]; exact (not_le.mp hc).le
    have ht : Test Upper fun p => ρ p * φ p :=
      hφ.mul_left sρ fun p hp => lt_of_lt_of_le hε (hsub hp.1)
    have dρ : ∀ p, HasFDerivAt ρ (deriv eta ((ε n)⁻¹ * p.2) • ((ε n)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      fun p => eta_deriv.comp_hasFDerivAt p (hasFDerivAt_snd.const_mul _)
    have xρ : ∀ p, dx ρ p = 0 := fun p => by rw [dx, (dρ p).fderiv]; simp
    have tρ : ∀ p, dt ρ p = deriv eta ((ε n)⁻¹ * p.2) * (ε n)⁻¹ := fun p => by
      rw [dt, (dρ p).fderiv]; simp
    have dφ : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
    have e := h _ ht
    have ig : IntegrableOn (fun p => G p * eta ((ε n)⁻¹ * p.2)) Upper :=
      (i1.add i2).mul_bdd (c := 1) sρ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p => eta_abs _)
    let H : ℝ × ℝ → ℝ := fun p => u p * φ p * (deriv eta ((ε n)⁻¹ * p.2) * (ε n)⁻¹)
    have iH : IntegrableOn H Upper := by
      have c : Continuous fun p : ℝ × ℝ => φ p * (deriv eta ((ε n)⁻¹ * p.2) * (ε n)⁻¹) :=
        hφ.smooth.continuous.mul ((eta_deriv_continuous.comp (by fun_prop)).mul continuous_const)
      have := (c.integrable_of_hasCompactSupport (μ := volume) hφ.compact.mul_right).integrableOn
        (s := Upper) |>.bdd_mul hu.aestronglyMeasurable (c := M)
        ((ae_restrict_iff' mU).mpr (Eventually.of_forall bu))
      exact this.congr (Eventually.of_forall fun p => by simp only [H]; ring)
    have split : pair Upper u (fun p => f (u p)) (fun p => ρ p * φ p)
        = (∫ p in Upper, G p * eta ((ε n)⁻¹ * p.2)) + ∫ p in Upper, H p := by
      rw [pair, ← integral_add ig iH]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have d1 := (dρ p).differentiableAt
      simp only [dx_mul d1 (dφ p), dt_mul d1 (dφ p), xρ, tρ, G, H, ρ]
      ring
    rw [split] at e
    -- the additional term, first in `x`, then with `t = ε r`
    have eU : Upper = univ ×ˢ Ioi 0 := by ext p; simp [Upper]
    have f1 : ∫ p in Upper, H p = ∫ r in Ioi 0, deriv eta r * A (ε n * r) := by
      rw [IntegrableOn, eU, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at iH
      rw [eU, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [integral_prod_symm _ iH]
      have := integral_comp_mul_left_Ioi (fun r => deriv eta r * A (ε n * r)) 0 (inv_pos.mpr hε)
      rw [mul_zero, inv_inv] at this
      rw [← inv_mul_cancel_left₀ hε.ne' (∫ r in Ioi 0, deriv eta r * A (ε n * r)),
        show ε n * _ = _ from this.symm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [H, mul_inv_cancel_left₀ hε.ne', A]
      rw [integral_mul_const]
      ring
    rwa [f1] at e
  -- the first term
  have L1 : Tendsto (fun n => ∫ p in Upper, G p * eta ((ε n)⁻¹ * p.2)) atTop (𝓝 (∫ p in Upper, G p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖G p‖)
      (fun n => ((i1.add i2).aestronglyMeasurable.mul
        (eta_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable))
      (i1.add i2).norm (fun n => Eventually.of_forall fun p => ?_)
      ((ae_restrict_iff' mU).mpr (Eventually.of_forall fun p hp => ?_))
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (eta_abs _)
    · refine tendsto_const_nhds.congr' ?_
      have hp0 : 0 < p.2 := hp
      filter_upwards [εl.eventually (gt_mem_nhds (half_pos hp0))] with n hn
      rw [eta_one, mul_one]
      rw [← div_eq_inv_mul, le_div_iff₀ (ε0 n)]; linarith
  -- the additional term
  obtain ⟨R, hR, D, hD, bφ, zφ⟩ := hφ.slab
  have mA : StronglyMeasurable A := by
    have : StronglyMeasurable fun p : ℝ × ℝ => u (p.2, p.1) * φ (p.2, p.1) :=
      ((hu.mul hφ.smooth.continuous.measurable).comp measurable_swap).stronglyMeasurable
    exact this.integral_prod_right
  have bA : ∀ t > 0, |A t| ≤ M * D * (2 * R) := by
    intro t ht
    have e : A t = ∫ x in Icc (-R) R, u (x, t) * φ (x, t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [zφ x t (not_le.mp fun h => hx (abs_le.mp h)), mul_zero]).symm
    rw [e]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-R) R)
      (f := fun x => u (x, t) * φ (x, t)) (C := M * D) (by simp)
      fun x _ => by
        rw [norm_mul]
        exact mul_le_mul (bu (x, t) ht) (bφ _) (norm_nonneg _) ((abs_nonneg _).trans (bu (x, t) ht))
    refine this.trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have L2 : Tendsto (fun n => ∫ r in Ioi 0, deriv eta r * A (ε n * r)) atTop
      (𝓝 (∫ r in Ioi 0, deriv eta r * ∫ x, u₀ x * φ (x, 0))) := by
    refine tendsto_integral_of_dominated_convergence (fun r => ‖deriv eta r‖ * (M * D * (2 * R)))
      (fun n => (eta_deriv_continuous.stronglyMeasurable.mul
        (mA.comp_measurable (measurable_const_mul _))).aestronglyMeasurable)
      ((eta_deriv_continuous.integrable_of_hasCompactSupport eta_deriv_compact).norm.mul_const _).integrableOn
      (fun n => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bA _ (mul_pos (ε0 n) hr)) (norm_nonneg _)
    · have good : ∀ᵐ r : ℝ, ∀ n, ε n * r ∉ N := ae_all_iff.mpr fun n => by
        have := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (ε0 n).ne').ae
          (measure_eq_zero_iff_ae_notMem.mp N0)
        simpa using this
      filter_upwards [ae_restrict_of_ae good, ae_restrict_mem measurableSet_Ioi] with r hr hr0
      refine tendsto_const_nhds.mul (A0.comp (tendsto_nhdsWithin_iff.mpr
        ⟨?_, Eventually.of_forall fun n => ⟨mul_pos (ε0 n) hr0, hr n⟩⟩))
      simpa using εl.mul_const r
  rw [integral_mul_const, eta_integral, one_mul] at L2
  exact tendsto_nhds_unique ((L1.add L2).congr cut) tendsto_const_nhds

end Global


end
end Arche.Lessons.ConservationLaws
