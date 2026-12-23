import Arche.Lessons.Distributions.Mollifier
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.Mollifier
namespace Arche.Lessons.Distributions.Rules

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- Step 1. Part (a): a linear map is a distribution if and only if it is continuous on sequences. -/
theorem continuity (T : Test U →ₗ[ℂ] ℂ) : T ∈ distrSpace U ↔
    ∀ K, IsCompact K → K ⊆ (U : Set E) → ∀ φ : ℕ → Test U, (∀ j, ∀ x ∉ K, φ j x = 0) →
      (∀ N, Tendsto (fun j => cnorm N (φ j)) atTop (𝓝 0)) →
      Tendsto (fun j => T (φ j)) atTop (𝓝 0) := by
  constructor
  · intro hT K hK hU φ hφ h0
    obtain ⟨N, C, h⟩ := hT K hK hU
    exact squeeze_zero_norm (fun j => h _ (hφ j)) (by simpa using (h0 N).const_mul C)
  · intro h K hK hU
    by_contra! H
    -- There are `φ_j` with `|T(φ_j)| > j ‖φ_j‖_j`.
    have H' (j : ℕ) : ∃ φ : Test U, (∀ x ∉ K, φ x = 0) ∧ j * cnorm j φ < ‖T φ‖ := by
      have := H j j
      simp only [Estimate, not_forall, not_le] at this
      obtain ⟨φ, h1, h2⟩ := this
      exact ⟨φ, h1, h2⟩
    choose φ hφ hj using H'
    have ne (j : ℕ) : T (φ j) ≠ 0 := norm_pos_iff.1
      ((mul_nonneg (Nat.cast_nonneg j) (cnorm_nonneg _ _)).trans_lt (hj j))
    -- Divide `φ_j` by `T(φ_j)`.
    let ψ (j : ℕ) : Test U := (T (φ j))⁻¹ • φ j
    have one (j : ℕ) : T (ψ j) = 1 := by simp [ψ, ne j]
    have small (N : ℕ) : Tendsto (fun j => cnorm N (ψ j)) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun j => cnorm_nonneg _ _) ?_ tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with j h1 h2
      refine (cnorm_mono _ h1).trans ?_
      have h2' : (0 : ℝ) < j := Nat.cast_pos.2 h2
      rw [cnorm_smul, norm_inv, ← div_eq_inv_mul, div_le_div_iff₀ (norm_pos_iff.2 (ne j)) h2', one_mul,
        mul_comm]
      exact (hj j).le
    have := h K hK hU ψ (fun j x hx => by simp [ψ, hφ j x hx]) small
    simp only [one] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- The product rule for test functions, `∂_i(aφ) = (∂_i a)φ + a ∂_iφ`. -/
lemma dT_mT (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (i : Fin n) (φ : Test U) :
    dT i (mT a ha φ) = mT (pd i a) (pd_smoothOn U.isOpen ha i) φ + mT a ha (dT i φ) := by
  ext x
  by_cases hx : x ∈ (U : Set E)
  · exact pd_mul U.isOpen ha φ.smooth.contDiffOn i hx
  · rw [(dT i (mT a ha φ)).zero_off x hx, Test.zero_off _ x hx]

/-- Step 2. `∂_i ∂_j T = ∂_j ∂_i T`. -/
theorem commute (T : Distr U) (i j : Fin n) : dD i (dD j T) = dD j (dD i T) := by
  ext φ
  have : dT j (dT i φ) = dT i (dT j φ) := Subtype.ext (pd_comm' φ.smooth j i)
  simp [this]

/-- Step 2. `∂_i (aT) = (∂_i a) T + a ∂_i T`. -/
theorem product (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (T : Distr U) (i : Fin n) :
    dD i (mD a ha T) = mD (pd i a) (pd_smoothOn U.isOpen ha i) T + mD a ha (dD i T) := by
  ext φ
  have e : mT a ha (dT i φ) = dT i (mT a ha φ) - mT (pd i a) (pd_smoothOn U.isOpen ha i) φ := by
    rw [dT_mT]; abel
  rw [dD_apply, mD_apply, e, Distr.add_apply, mD_apply, mD_apply, dD_apply, map_sub]
  ring

section integral
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The partial derivatives of a continuously differentiable function are continuous. -/
lemma pd_continuousOn {f : E → ℂ} (hf : ContDiffOn ℝ 1 f U) (i : Fin n) :
    ContinuousOn (pd i f) U :=
  (hf.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const

/-- Step 2. Partial integration in the variable `x_i`: `∂_i T_f = T_{∂_i f}`. -/
theorem partial_integration {f : E → ℂ} (hf : ContDiffOn ℝ 1 f U) (i : Fin n) :
    dD i (ofFun f (locInt_of_continuousOn hf.continuousOn)) =
      ofFun (pd i f) (locInt_of_continuousOn (pd_continuousOn hf i)) := by
  ext φ
  rw [dD_apply, ofFun_eq, ofFun_eq]
  -- The function `F = f φ` is continuously differentiable and `0` outside of a compact set.
  have dF (x : E) (hx : x ∈ (U : Set E)) : HasFDerivAt (fun y => f y * φ y)
      (f x • fderiv ℝ φ x + φ x • fderiv ℝ f x) x := by
    have d1 : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have d2 : DifferentiableAt ℝ (φ : E → ℂ) x := φ.smooth.differentiable (by simp) x
    exact d1.hasFDerivAt.mul d2.hasFDerivAt
  have dF0 (x : E) (hx : x ∉ (U : Set E)) :
      HasFDerivAt (fun y => f y * φ y) (0 : E →L[ℝ] ℂ) x := by
    have : (fun y => f y * φ y) =ᶠ[𝓝 x] fun _ => 0 := by
      have hn : x ∉ tsupport φ := fun h => hx (φ.support h)
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq this
  have pF : (fun x => fderiv ℝ (fun y => f y * φ y) x (e i)) =
      fun x => pd i f x * φ x + f x * dT i φ x := by
    ext x
    by_cases hx : x ∈ (U : Set E)
    · rw [(dF x hx).fderiv]; simp [pd]; ring
    · rw [(dF0 x hx).fderiv, φ.zero_off x hx, (dT i φ).zero_off x hx]; simp
  have i1 := integrable_mul (locInt_of_continuousOn (pd_continuousOn hf i)) φ
  have i2 := integrable_mul (locInt_of_continuousOn (U := U) hf.continuousOn) (dT i φ)
  have zero := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := (e i : E))
    (f := fun _ : E => (1 : ℂ)) (g := fun y => f y * φ y) (by simp)
    (by simp only [pF, one_mul]; exact i1.add i2)
    (by simpa using integrable_mul (locInt_of_continuousOn hf.continuousOn) φ)
    (fun _ _ => differentiableAt_const _) fun x _ => by
      by_cases hx : x ∈ (U : Set E)
      · exact (dF x hx).differentiableAt
      · exact (dF0 x hx).differentiableAt
  simp only [pF, one_mul] at zero
  rw [integral_add i1 i2] at zero
  replace zero := zero.trans (by simp : _ = (0 : ℂ))
  exact (eq_neg_of_add_eq_zero_left zero).symm

/-- Step 4. The case of one function: if `∫ h φ = 0` for all test functions, then `h = 0` almost
everywhere. The averages of `h` over small balls are `0`, and they converge to `h` in the mean. -/
theorem zero_ae {h : E → ℂ} (hh : LocInt U h) (h0 : ∀ φ : Test U, ∫ x, h x * φ x = 0) :
    ∀ᵐ x ∂volume.restrict (U : Set E), h x = 0 := by
  obtain ⟨r, -, -, hs, hz, h1⟩ := exists_rho (E := E)
  set ρ : E → ℂ := fun x => (r x : ℂ)
  -- `h = 0` almost everywhere on each compact set.
  have onK (K : Set E) (hK : IsCompact K) (hU : K ⊆ (U : Set E)) :
      ∀ᵐ x ∂volume.restrict K, h x = 0 := by
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hU
    let L := cthickening δ K
    have hL : IsCompact L := hK.cthickening
    let k : E → ℂ := L.indicator h
    have hk : Integrable k := (hh L hL hδU).integrable_indicator hL.measurableSet
    have KL : K ⊆ L := self_subset_cthickening K
    have key {ε : ℝ} (hε : ε ∈ Ioo 0 δ) : ∫ x in K, ‖h x‖ ≤ ∫ x, ‖avg ρ ε k x - k x‖ := by
      have hi := ((avg_integrable hs hz hε.1 hk).sub hk).norm
      refine le_trans (le_of_eq ?_)
        (setIntegral_le_integral (s := K) hi (.of_forall fun _ => norm_nonneg _))
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      have off (y : E) (hy : y ∉ L) : scale ρ ε (x - y) = 0 := by
        refine scale_zero hz hε.1 (le_of_not_gt fun H => hy ?_)
        exact mem_cthickening_of_dist_le y x δ K hx
          (by rw [dist_comm, dist_eq_norm]; exact (H.trans hε.2).le)
      have hav : avg ρ ε k x = 0 := by
        let φ : Test U := mkTest (fun y => scale ρ ε (x - y))
          ((scale_smooth hs ε).comp (contDiff_const.sub contDiff_id)).contDiffOn L hL hδU off
        rw [← h0 φ, avg]
        congr 1; ext y
        by_cases hy : y ∈ L
        · simp [k, hy, φ]
        · simp [φ, off y hy]
      simp [hav, k, KL hx]
    have le0 : ∫ x in K, ‖h x‖ ≤ 0 := ge_of_tendsto (tendsto_mean hs hz h1 hk)
      (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε => key hε)
    have eq0 := le_antisymm le0 (integral_nonneg fun _ => norm_nonneg _)
    rw [integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hh K hK hU).norm] at eq0
    filter_upwards [eq0] with x hx
    simpa using hx
  rw [ae_restrict_iff' U.isOpen.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ (U : Set E) := by by_contra H; exact hx fun h => absurd h H
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hxU)
  refine ⟨closedBall x δ ∩ {y | ¬(y ∈ (U : Set E) → h y = 0)},
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
  have := onK _ (isCompact_closedBall x δ) hb
  rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at this
  refine measure_mono_null (fun y hy => ?_) this
  exact fun H => hy.2 fun _ => H hy.1

/-- Step 4. Part (d): `T_f` determines `f` almost everywhere. -/
theorem unique {f g : E → ℂ} (hf : LocInt U f) (hg : LocInt U g) (h : ofFun f hf = ofFun g hg) :
    f =ᵐ[volume.restrict (U : Set E)] g := by
  have := zero_ae (U := U) (h := fun x => f x - g x) (fun K hK hU => (hf K hK hU).sub (hg K hK hU))
    fun φ => by
      have e : ofFun f hf φ = ofFun g hg φ := by rw [h]
      rw [ofFun_eq, ofFun_eq] at e
      simp only [sub_mul]
      rw [integral_sub (integrable_mul hf φ) (integrable_mul hg φ), e, sub_self]
  filter_upwards [this] with x hx
  exact sub_eq_zero.1 hx

/-- `ana.distributions.rules.proof`. The rules for distributions on an open set `U` of `ℝⁿ`.
(a) A linear map is a distribution if and only if it is continuous on sequences in each `𝒟_K`.
(b) `∂_i T : φ ↦ -T(∂_i φ)` and `aT : φ ↦ T(aφ)` are distributions, `∂_i T_f = T_{∂_i f}`,
`∂_i∂_j T = ∂_j∂_i T` and `∂_i(aT) = (∂_i a)T + a ∂_i T`.
(c) Derivatives and products preserve limits.
(d) `T_f = T_g` only if `f = g` almost everywhere. -/
theorem rules (U : Opens E) :
    (∀ T : Test U →ₗ[ℂ] ℂ, T ∈ distrSpace U ↔
      ∀ K, IsCompact K → K ⊆ (U : Set E) → ∀ φ : ℕ → Test U, (∀ j, ∀ x ∉ K, φ j x = 0) →
        (∀ N, Tendsto (fun j => cnorm N (φ j)) atTop (𝓝 0)) →
        Tendsto (fun j => T (φ j)) atTop (𝓝 0)) ∧
    ((∀ (T : Distr U) (i : Fin n), -(T.1 ∘ₗ dT i) ∈ distrSpace U) ∧
      (∀ (T : Distr U) (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U), T.1 ∘ₗ mT a ha ∈ distrSpace U) ∧
      (∀ (f : E → ℂ) (hf : ContDiffOn ℝ 1 f U) (i : Fin n),
        dD i (ofFun f (locInt_of_continuousOn hf.continuousOn)) =
          ofFun (pd i f) (locInt_of_continuousOn (pd_continuousOn hf i))) ∧
      (∀ (T : Distr U) (i j : Fin n), dD i (dD j T) = dD j (dD i T)) ∧
      (∀ (T : Distr U) (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (i : Fin n),
        dD i (mD a ha T) = mD (pd i a) (pd_smoothOn U.isOpen ha i) T + mD a ha (dD i T))) ∧
    (∀ (T : ℕ → Distr U) (S : Distr U), Conv atTop T S →
      (∀ i : Fin n, Conv atTop (fun j => dD i (T j)) (dD i S)) ∧
      ∀ (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U), Conv atTop (fun j => mD a ha (T j)) (mD a ha S)) ∧
    (∀ (f g : E → ℂ) (hf : LocInt U f) (hg : LocInt U g), ofFun f hf = ofFun g hg →
      f =ᵐ[volume.restrict (U : Set E)] g) :=
  ⟨continuity, ⟨fun T i => (dD i T).2, fun T a ha => (mD a ha T).2,
    fun _ hf i => partial_integration hf i, commute, fun T a ha i => product a ha T i⟩,
    -- Step 3. `∂_i φ` and `a φ` are test functions.
    fun _ _ h => ⟨fun i φ => (h (dT i φ)).neg, fun a ha φ => h (mT a ha φ)⟩,
    fun _ _ hf hg h => unique hf hg h⟩

end integral
end Arche.Lessons.Distributions.Rules
