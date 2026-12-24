import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Arche.Lessons.ManifoldForms.Descend

/-! Lowering a function near its critical points: Steps 2 and 3 of `top.morse.handle.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Lower
open Arche.Lessons.Manifolds.ChartFields Descend

/-- The auxiliary function `μ` of Step 2. -/
theorem exists_mu {ε : ℝ} (hε : 0 < ε) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ε < μ 0 ∧
    (∀ r, 2 * ε ≤ r → μ r = 0) ∧ ∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0 := by
  let θ (r : ℝ) : ℝ := (9 / 10) * Real.smoothTransition ((19 / 10 * ε - r) / (4 / 10 * ε))
  have cθ : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h0 (r) : 0 ≤ θ r := mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
  have h1 (r) : θ r ≤ 9 / 10 := by have := Real.smoothTransition.le_one ((19 / 10 * ε - r) / (4 / 10 * ε)); change 9 / 10 * _ ≤ _; linarith
  let μ (r : ℝ) : ℝ := -∫ t in (2 * ε)..r, θ t
  have dμ (r) : HasDerivAt μ (-θ r) r :=
    (cθ.continuous.integral_hasStrictDerivAt (2 * ε) r).hasDerivAt.neg
  have dd : deriv μ = fun r => -θ r := funext fun r => (dμ r).deriv
  refine ⟨μ, ?_, ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [contDiff_infty_iff_deriv, dd]
    exact ⟨fun r => (dμ r).differentiableAt, cθ.neg⟩
  · have e : μ 0 = ∫ t in (0 : ℝ)..(2 * ε), θ t := by
      change -∫ t in (2 * ε)..0, θ t = _; rw [intervalIntegral.integral_symm, neg_neg]
    have i (a b : ℝ) : IntervalIntegrable θ MeasureTheory.volume a b := cθ.continuous.intervalIntegrable _ _
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (i 0 (3 / 2 * ε)) (i _ _)]
    have e1 : ∫ t in (0 : ℝ)..(3 / 2 * ε), θ t = ∫ t in (0 : ℝ)..(3 / 2 * ε), (9 / 10 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by positivity)] at ht
      change _ * _ = _
      rw [Real.smoothTransition.one_of_one_le, mul_one]
      rw [le_div_iff₀ (by positivity)]; linarith [ht.2]
    have e2 : 0 ≤ ∫ t in (3 / 2 * ε)..(2 * ε), θ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
    rw [e1, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  · change -∫ t in (2 * ε)..r, θ t = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hr] at ht
      change _ * _ = _
      rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by positivity)
  · rw [dd]; constructor <;> linarith [h0 r, h1 r]

abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)
/-- The coordinates `(x, y)`. -/
abbrev P (k l : ℕ) := V k × V l

variable {E : Type*} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M]

/-- Coordinates around `p` with `p` at the origin, in which `f = c - |x|² + |y|²`. -/
structure Form (I : ModelWithCorners ℝ E H) (f : M → ℝ) (c : ℝ) (p : M) (k l : ℕ) where
  φ : Chart I M (P k l)
  mem : p ∈ φ.source
  zero : φ p = 0
  eq : ∀ q ∈ φ.source, f q = c - ‖(φ q).1‖ ^ 2 + ‖(φ q).2‖ ^ 2

/-- `ξ + 2η`. -/
def N {k l : ℕ} (z : P k l) : ℝ := ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2

lemma N_smooth {k l : ℕ} : ContDiff ℝ ∞ (N : P k l → ℝ) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))

/-- The situation of Step 2: disjoint charts that contain the balls `ξ + η ≤ 3ε`. -/
structure Setup (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (J : Type) where
  f : M → ℝ
  smooth : ContMDiff I 𝓘(ℝ) ∞ f
  c : ℝ
  ε : ℝ
  pos : 0 < ε
  p : J → M
  k : J → ℕ
  l : J → ℕ
  F : ∀ j, Form I f c (p j) (k j) (l j)
  disj : ∀ i j q, q ∈ (F i).φ.source → q ∈ (F j).φ.source → i = j
  ball : ∀ j, ∀ z : P (k j) (l j), ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 3 * ε → z ∈ (F j).φ.target
  comp : IsCompact (f ⁻¹' Icc (c - ε) (c + ε))
  crit : ∀ q ∈ f ⁻¹' Icc (c - ε) (c + ε), Crit I f q → ∃ j, q = p j
  μ : ℝ → ℝ
  μ_smooth : ContDiff ℝ ∞ μ
  μ0 : ε < μ 0
  μz : ∀ r, 2 * ε ≤ r → μ r = 0
  dμ : ∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0

namespace Setup
variable {J : Type} [Fintype J] (S : Setup I M J)

lemma anti : Antitone S.μ :=
  antitone_of_deriv_nonpos (S.μ_smooth.differentiable (by simp)) fun r => (S.dμ r).2
lemma mono : Monotone fun r => S.μ r + r :=
  monotone_of_deriv_nonneg ((S.μ_smooth.differentiable (by simp)).add differentiable_id) fun r => by
    have h : HasDerivAt (fun r => S.μ r + r) (deriv S.μ r + 1) r :=
      ((S.μ_smooth.differentiable (by simp)) r).hasDerivAt.add (hasDerivAt_id r)
    rw [h.deriv]; linarith [(S.dμ r).1]
lemma μ_nonneg (r : ℝ) : 0 ≤ S.μ r := by
  have := S.anti (le_max_left r (2 * S.ε))
  rwa [S.μz _ (le_max_right _ _)] at this

open Classical in
/-- What is subtracted in the `j`-th chart. -/
def τ (j : J) (q : M) : ℝ := if q ∈ (S.F j).φ.source then S.μ (N ((S.F j).φ q)) else 0

/-- The function `G`. -/
def G (q : M) : ℝ := S.f q - ∑ j, S.τ j q

/-- The part of the chart where `G` and `f` may differ. -/
def core (j : J) : Set M := (S.F j).φ.symm '' {z | N z ≤ 2 * S.ε}

lemma N_target {j : J} {z : P (S.k j) (S.l j)} (h : N z ≤ 2 * S.ε) : z ∈ (S.F j).φ.target := by
  refine S.ball j z ?_
  unfold N at h
  nlinarith [S.pos, sq_nonneg ‖z.2‖]

lemma core_compact (j : J) : IsCompact (S.core j) := by
  have h : IsCompact {z : P (S.k j) (S.l j) | N z ≤ 2 * S.ε} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le N_smooth.continuous continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : P (S.k j) (S.l j))) (r := 2 * S.ε + 1)).subset fun z hz => ?_
    have hz' : ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 ≤ 2 * S.ε := hz
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_ <;> nlinarith [norm_nonneg z.1, norm_nonneg z.2, sq_nonneg (‖z.1‖ - 1), sq_nonneg (‖z.2‖ - 1)]
  exact h.image_of_continuousOn (((S.F j).φ.contMDiffOn_invFun.continuousOn).mono fun z hz => S.N_target hz)

lemma mem_core {j : J} {q : M} (hq : q ∈ (S.F j).φ.source) (h : N ((S.F j).φ q) ≤ 2 * S.ε) : q ∈ S.core j :=
  ⟨_, h, left_inv _ hq⟩

lemma core_source (j : J) : S.core j ⊆ (S.F j).φ.source := by
  rintro _ ⟨z, hz, rfl⟩; exact mem_source _ (S.N_target hz)

lemma τ_out {j : J} {q : M} (h : q ∉ S.core j) : S.τ j q = 0 := by
  unfold τ
  split_ifs with h1
  · exact S.μz _ (by by_contra h2; exact h (S.mem_core h1 (not_le.1 h2).le))
  · rfl

lemma τ_smooth (j : J) : ContMDiff I 𝓘(ℝ) ∞ (S.τ j) := by
  intro q
  by_cases hq : q ∈ (S.F j).φ.source
  · have h := (S.μ_smooth.comp N_smooth).contMDiff.contMDiffAt.comp q
      ((S.F j).φ.contMDiffOn.contMDiffAt ((S.F j).φ.open_source.mem_nhds hq))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(S.F j).φ.open_source.mem_nhds hq] with r hr using ite_eq_left hr
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(S.core_compact j).isClosed.isOpen_compl.mem_nhds fun h => hq (S.core_source j h)] with r hr
      using S.τ_out hr

lemma G_smooth : ContMDiff I 𝓘(ℝ) ∞ S.G :=
  S.smooth.sub (contMDiff_finsetSum fun j _ => S.τ_smooth j)

lemma G_in {j : J} {q : M} (hq : q ∈ (S.F j).φ.source) : S.G q = S.f q - S.μ (N ((S.F j).φ q)) := by
  unfold G
  have h1 : ∑ i, S.τ i q = S.τ j q := Finset.sum_eq_single j
    (fun i _ hi => ite_eq_right fun h => hi (S.disj i j q h hq)) fun h => (h (Finset.mem_univ j)).elim
  rw [h1]
  exact congrArg _ (ite_eq_left hq)

lemma G_out {q : M} (hq : ∀ j, q ∉ S.core j) : S.G q = S.f q := by
  unfold G; rw [Finset.sum_eq_zero fun j _ => S.τ_out (hq j), sub_zero]

lemma G_le (q : M) : S.G q ≤ S.f q := by
  refine sub_le_self _ (Finset.sum_nonneg fun j _ => ?_)
  unfold τ; split_ifs; exacts [S.μ_nonneg _, le_rfl]

/-- The two functions have the same set below the level `c + ε`. -/
lemma same_top : {q | S.G q ≤ S.c + S.ε} = {q | S.f q ≤ S.c + S.ε} := by
  ext q
  refine ⟨fun h => ?_, fun h => (S.G_le q).trans h⟩
  by_cases h1 : ∃ j, q ∈ S.core j
  · obtain ⟨j, h1⟩ := h1
    have h2 := S.core_source j h1
    have h3 : N ((S.F j).φ q) ≤ 2 * S.ε := by
      obtain ⟨z, hz, rfl⟩ := h1
      rw [right_inv _ (S.N_target hz)]; exact hz
    change S.f q ≤ _
    rw [(S.F j).eq q h2]; unfold N at h3
    nlinarith [sq_nonneg ‖((S.F j).φ q).1‖]
  · push Not at h1
    have h2 : S.G q ≤ S.c + S.ε := h
    rwa [S.G_out h1] at h2

/-- `G` in the coordinates. -/
def g (S : Setup I M J) {k l : ℕ} (z : P k l) : ℝ := S.c - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - S.μ (N z)

lemma G_symm {j : J} {z : P (S.k j) (S.l j)} (hz : z ∈ (S.F j).φ.target) : S.G ((S.F j).φ.symm z) = S.g z := by
  rw [S.G_in (mem_source _ hz), (S.F j).eq _ (mem_source _ hz), right_inv _ hz]; rfl

lemma g_diff {k l : ℕ} : Differentiable ℝ (S.g : P k l → ℝ) :=
  (((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)).sub
    (S.μ_smooth.comp N_smooth)).differentiable (n := ∞) (by simp)

/-- Step 2: `dg = 0` only at the origin. -/
lemma g_crit {k l : ℕ} {z : P k l} (h : fderiv ℝ (S.g : P k l → ℝ) z = 0) : z = 0 := by
  -- the derivative in the direction `(αx, βy)`
  have key (α β : ℝ) : 2 * (-α * ‖z.1‖ ^ 2 + β * ‖z.2‖ ^ 2)
      - deriv S.μ (N z) * (2 * α * ‖z.1‖ ^ 2 + 4 * β * ‖z.2‖ ^ 2) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • ((α • z.1, β • z.2) : P k l)) (α • z.1, β • z.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((α • z.1, β • z.2) : P k l)).const_add z
    have h2 : HasDerivAt (fun t : ℝ => S.g (z + t • ((α • z.1, β • z.2) : P k l))) 0 0 := by
      have h3 := (S.g_diff z).hasFDerivAt
      rw [h] at h3
      have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 h1 (by simp)
      exact h4.congr_deriv rfl
    have a1 (t : ℝ) : ‖(z + t • ((α • z.1, β • z.2) : P k l)).1‖ ^ 2 = (1 + t * α) ^ 2 * ‖z.1‖ ^ 2 := by
      change ‖z.1 + t • α • z.1‖ ^ 2 = _
      rw [show z.1 + t • α • z.1 = (1 + t * α) • z.1 by rw [smul_smul, add_smul, one_smul], norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    have a2 (t : ℝ) : ‖(z + t • ((α • z.1, β • z.2) : P k l)).2‖ ^ 2 = (1 + t * β) ^ 2 * ‖z.2‖ ^ 2 := by
      change ‖z.2 + t • β • z.2‖ ^ 2 = _
      rw [show z.2 + t • β • z.2 = (1 + t * β) • z.2 by rw [smul_smul, add_smul, one_smul], norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    have b (γ X : ℝ) : HasDerivAt (fun t : ℝ => (1 + t * γ) ^ 2 * X) (2 * γ * X) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const γ).const_add 1).pow 2).mul_const X
      simpa using this
    have c1 : HasDerivAt (fun t : ℝ => (1 + t * α) ^ 2 * ‖z.1‖ ^ 2 + 2 * ((1 + t * β) ^ 2 * ‖z.2‖ ^ 2))
        (2 * α * ‖z.1‖ ^ 2 + 2 * (2 * β * ‖z.2‖ ^ 2)) 0 := (b α _).add ((b β _).const_mul 2)
    have c2 : HasDerivAt S.μ (deriv S.μ (N z)) (N z) := ((S.μ_smooth.differentiable (by simp)) _).hasDerivAt
    have c3 := HasDerivAt.comp_of_eq (0 : ℝ) c2 c1 (by simp [N])
    have c4 := (((b α (‖z.1‖ ^ 2)).const_sub S.c).add (b β (‖z.2‖ ^ 2))).sub c3
    have e : (fun t : ℝ => S.g (z + t • ((α • z.1, β • z.2) : P k l))) = fun t =>
        S.c - (1 + t * α) ^ 2 * ‖z.1‖ ^ 2 + (1 + t * β) ^ 2 * ‖z.2‖ ^ 2 -
          S.μ ((1 + t * α) ^ 2 * ‖z.1‖ ^ 2 + 2 * ((1 + t * β) ^ 2 * ‖z.2‖ ^ 2)) := by
      funext t; unfold g N; rw [a1, a2]
    rw [e] at h2
    have := h2.unique c4
    linarith
  obtain ⟨d1, d2⟩ := S.dμ (N z)
  have x0 : ‖z.1‖ ^ 2 = 0 := by
    have := key 1 0
    have h5 : (1 + deriv S.μ (N z)) * ‖z.1‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (by linarith)
  have y0 : ‖z.2‖ ^ 2 = 0 := by
    have := key 0 1
    have h5 : (1 - 2 * deriv S.μ (N z)) * ‖z.2‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left (by linarith)
  exact Prod.ext (by simpa using x0) (by simpa using y0)

/-- There is no critical point of `G` between the levels. -/
lemma G_crit {q : M} (hq : q ∈ S.G ⁻¹' Icc (S.c - S.ε) (S.c + S.ε)) : ¬ Crit I S.G q := by
  intro hc
  by_cases h : ∃ j, q ∈ (S.F j).φ.source
  · obtain ⟨j, h⟩ := h
    have ht := mem_target _ h
    have h1 : (S.F j).φ q = 0 := by
      refine S.g_crit (ContinuousLinearMap.ext fun v => ?_)
      have h2 := df_e S.G_smooth (S.F j).φ ht v
      rw [left_inv _ h, show df I S.G q = 0 from hc] at h2
      have h3 : S.G ∘ (S.F j).φ.symm =ᶠ[𝓝 ((S.F j).φ q)] S.g := by
        filter_upwards [(S.F j).φ.open_target.mem_nhds ht] with z hz using S.G_symm hz
      rw [h3.fderiv_eq] at h2; exact h2.symm
    have h2 := hq.1
    rw [S.G_in h, (S.F j).eq q h, h1] at h2
    have := S.μ0
    simp [N] at h2; linarith
  · push Not at h
    have h1 : ∀ᶠ r in 𝓝 q, S.G r = S.f r := by
      have : ∀ j, ∀ᶠ r in 𝓝 q, r ∉ S.core j := fun j =>
        (S.core_compact j).isClosed.isOpen_compl.mem_nhds fun h' => h j (S.core_source j h')
      filter_upwards [eventually_all.2 this] with r hr using S.G_out hr
    have h2 : Crit I S.f q := by
      unfold Crit df at hc ⊢
      rwa [Filter.EventuallyEq.mfderiv_eq h1] at hc
    obtain ⟨j, rfl⟩ := S.crit q (by rw [mem_preimage, ← h1.self_of_nhds]; exact hq) h2
    exact h j (S.F j).mem

/-- Step 3. -/
theorem step3 : Retract {q | S.G q ≤ S.c - S.ε} {q | S.f q ≤ S.c + S.ε} := by
  rw [← S.same_top]
  refine descend S.G_smooth (by linarith [S.pos]) ?_ fun q hq => S.G_crit hq
  refine S.comp.of_isClosed_subset (isClosed_Icc.preimage S.G_smooth.continuous) fun q hq => ?_
  exact ⟨hq.1.trans (S.G_le q), (Set.ext_iff.1 S.same_top q).1 hq.2⟩
end Setup

end Arche.Lessons.ManifoldForms.Lower
