import Arche.Lessons.Multipliers.Kernel
import Arche.Lessons.Multipliers.ShellSums

/-!
# The multiplier theorem of Mikhlin and Hörmander

Step 4 of `ana.multipliers.mikhlin.proof`, the remarks on the pointwise condition in the statement,
and the theorem.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology FourierTransform SchwartzMap NNReal ENNReal

namespace Arche.Lessons.Multipliers.Mikhlin
noncomputable section
open Weak Shells ShellSums FourierMeans.Transform

variable {n : ℕ}

/-! ### Step 4 -/

lemma norm_sq {f : Sp n → ℂ} (h : MemLp f 2) : ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Convergence of the integrals of the squares is convergence in `L²`. -/
lemma l2_lim {f : ℕ → Sp n → ℂ} {g : Sp n → ℂ} (hf : ∀ N, MemLp (f N) 2) (hg : MemLp g 2)
    (h : Tendsto (fun N => ∫ x, ‖f N x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => (hf N).toLp (f N)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e (N) : ‖(hf N).toLp (f N) - hg.toLp g‖ = √(∫ x, ‖f N x - g x‖ ^ 2) := by
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_sq]
    rfl
  simp_rw [e]
  simpa using h.sqrt

/-- The product `m f̂` is square integrable. -/
lemma product {k : ℕ} {M B : ℝ} {m : Sp n → ℂ} (hn : 1 ≤ n) (hm : Cond k M m)
    (hB : ∀ ξ, ξ ≠ 0 → ‖m ξ‖ ≤ B) (f : 𝓢(Sp n, ℂ)) :
    MemLp (fun ξ => m ξ * 𝓕 (f : Sp n → ℂ) ξ) 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have z : ∀ᵐ ξ : Sp n, ξ ≠ 0 := by simp [ae_iff]
  have mm : AEStronglyMeasurable m volume := by
    have := hm.smooth.continuousOn.aestronglyMeasurable (μ := volume)
      (measurableSet_singleton (0 : Sp n)).compl
    rwa [Measure.restrict_eq_self_of_ae_mem z] at this
  have h : MemLp (𝓕 (f : Sp n → ℂ)) 2 := by
    rw [← hat_coe]; exact (hat f).memLp 2 two_ne_zero volume
  refine (h.const_mul (B : ℂ)).mono (mm.mul h.aestronglyMeasurable) ?_
  filter_upwards [z] with ξ hξ
  rw [norm_mul, norm_mul, Complex.norm_real]
  gcongr
  exact (hB ξ hξ).trans (le_abs_self B)

/-- `∑_{|j| ≤ N} ψ(2^(-j)ξ) g` converges to `g` in `L²` by dominated convergence. -/
lemma cut_lim (hn : 1 ≤ n) {g : Sp n → ℂ} (hg : MemLp g 2) :
    Tendsto (fun N => ∫ ξ, ‖total N ξ • g ξ - g ξ‖ ^ 2) atTop (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have z : ∀ᵐ ξ : Sp n, ξ ≠ 0 := by simp [ae_iff]
  have i2 : Integrable fun ξ => ‖g ξ‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have ct (N) : Continuous (total N : Sp n → ℝ) := by
    have := (ψ_cut (n := n)).smooth.continuous
    unfold total; fun_prop
  have ms (N) : AEStronglyMeasurable (fun ξ => ‖total N ξ • g ξ - g ξ‖ ^ 2) volume :=
    (((ct N).aestronglyMeasurable.smul hg.aestronglyMeasurable).sub hg.aestronglyMeasurable).norm.pow 2
  have bd (N) (ξ : Sp n) : ‖‖total N ξ • g ξ - g ξ‖ ^ 2‖ ≤ ‖g ξ‖ ^ 2 := by
    have e : total N ξ • g ξ - g ξ = (total N ξ - 1) • g ξ := by rw [sub_smul, one_smul]
    have t := total_mem N ξ
    rw [Real.norm_of_nonneg (by positivity), e, norm_smul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ?_) 2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have lm : ∀ᵐ ξ : Sp n, Tendsto (fun N => ‖total N ξ • g ξ - g ξ‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [z] with ξ hξ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [total_lim hξ] with N hN
    simp [hN]
  have := tendsto_integral_of_dominated_convergence _ ms i2 (fun N => .of_forall (bd N)) lm
  simpa using this

/-- Step 4: the bound for `T_m f`. -/
theorem limit {k : ℕ} {M B : ℝ} {m : Sp n → ℂ} (hn : 1 ≤ n) (hm : Cond k M m)
    (hB : ∀ ξ, ξ ≠ 0 → ‖m ξ‖ ≤ B) (hK : ∀ N, Integrable (KN m N))
    (hF : ∀ N ξ, 𝓕 (KN m N) ξ = total N ξ • m ξ) (f : 𝓢(Sp n, ℂ)) {p A : ℝ≥0∞}
    (b : ∀ N, eLpNorm (conv (KN m N) f) p ≤ A) :
    eLpNorm ((F n).symm (product hn hm hB f).toLp) p ≤ A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have z : ∀ᵐ ξ : Sp n, ξ ≠ 0 := by simp [ae_iff]
  have f2 : MemLp f 2 := f.memLp 2 two_ne_zero volume
  have hP := product hn hm hB f
  -- the transform of `K^N * f`
  have cN (N) : MemLp (conv (KN m N) f) 2 := conv_memLp (hK N) f2
  let u (N : ℕ) (ξ : Sp n) : ℂ := total N ξ • (m ξ * 𝓕 (f : Sp n → ℂ) ξ)
  have tr (N) : F n (cN N).toLp =ᵐ[volume] u N := by
    filter_upwards [F_conv (hK N) f2, F_eq f.integrable f2] with ξ h1 h2
    rw [h1, h2, hF, smul_mul_assoc]
  have hu (N) : MemLp (u N) 2 := (Lp.memLp _).ae_eq (tr N)
  have eu (N) : F n (cN N).toLp = (hu N).toLp := Lp.ext ((tr N).trans (hu N).coeFn_toLp.symm)
  have dom := cut_lim hn hP
  -- `K^N * f` converges to `T_m f` in `L²`
  have lim : Tendsto (fun N => (cN N).toLp) atTop (𝓝 ((F n).symm hP.toLp)) := by
    have := ((F n).symm.continuous.tendsto _).comp (l2_lim hu hP dom)
    refine this.congr fun N => ?_
    rw [Function.comp_apply, ← eu, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have ae := ae_all_iff.2 fun N => (cN N).coeFn_toLp
  -- Fatou's lemma
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun j => conv (KN m (s j)) f)
    (fun j => (cN _).aestronglyMeasurable) _ (Lp.aestronglyMeasurable _) ?_).trans ?_
  · filter_upwards [hs, ae] with x h1 h2
    exact h1.congr fun j => h2 _
  · refine liminf_le_of_le (by isBoundedDefault) fun a ha => ?_
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (b _)

/-! ### The pointwise condition -/

/-- The condition of Mikhlin implies the integral condition. -/
theorem pointwise (n k : ℕ) (M' : ℝ) : ∃ M : ℝ, ∀ m : Sp n → ℂ, ContDiffOn ℝ k m {0}ᶜ →
    (∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ ξ, ξ ≠ 0 → ‖pd α m ξ‖ ≤ M' * ‖ξ‖ ^ (-((∑ i, α i : ℕ) : ℤ))) →
    Cond k M m := by
  let v₁ : ℝ := volume.real (ball (0 : Sp n) 1)
  refine ⟨√(M' ^ 2 * (2 ^ n * v₁)), fun m sm h => ⟨sm, fun R hR α hα => ?_⟩⟩
  have v0 : 0 ≤ v₁ := measureReal_nonneg
  rw [Real.sq_sqrt (by positivity)]
  set d := ∑ i, α i
  let S : Set (Sp n) := {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}
  have sub : S ⊆ ball 0 (2 * R) := fun ξ hξ => by simpa using hξ.2
  have vS : volume.real S ≤ (2 * R) ^ n * v₁ := by
    refine (measureReal_mono sub measure_ball_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    rfl
  have fS : volume S < ⊤ := (measure_mono sub).trans_lt measure_ball_lt_top
  have b : ∫ ξ in S, ‖pd α m ξ‖ ^ 2 ≤ (M' * R ^ (-(d : ℤ))) ^ 2 * volume.real S := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const fS fun ξ hξ => ?_
    have pξ : 0 < ‖ξ‖ := hR.trans hξ.1
    have h1 := h α hα ξ (norm_pos_iff.1 pξ)
    have pz : 0 < ‖ξ‖ ^ (-(d : ℤ)) := by positivity
    have M0 : 0 ≤ M' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) pz
    rw [Real.norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    gcongr
    exact hξ.1.le
  calc _ ≤ R ^ (2 * (d : ℤ) - n) * ((M' * R ^ (-(d : ℤ))) ^ 2 * ((2 * R) ^ n * v₁)) := by
        gcongr; exact b.trans (by gcongr)
    _ = _ := by
        rw [zpow_sub₀ hR.ne', zpow_neg, two_mul, zpow_add₀ hR.ne', zpow_natCast, zpow_natCast, mul_pow 2 R]
        field_simp

/-- A derivative of a function that is homogeneous of the degree `-d` is so of the degree `-d-1`. -/
lemma D_homog {f : Sp n → ℂ} {d : ℕ} (h : ∀ t : ℝ, 0 < t → ∀ ξ, ξ ≠ 0 → f (t • ξ) = t⁻¹ ^ d • f ξ)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {ξ : Sp n} (hξ : ξ ≠ 0) (df : DifferentiableAt ℝ f ξ) :
    D i f (t • ξ) = t⁻¹ ^ (d + 1) • D i f ξ := by
  have e : (fun ζ => f (t • ζ)) =ᶠ[𝓝 ξ] t⁻¹ ^ d • f := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with ζ hζ using h t ht ζ hζ
  have a := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_const_smul df] at a
  have b : t • D i f (t • ξ) = t⁻¹ ^ d • D i f ξ :=
    congrArg (fun A : Sp n →L[ℝ] ℂ => A (Multipliers.e i)) a
  rw [pow_succ', mul_smul, ← b, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma Dw_homog (w : List (Fin n)) {f : Sp n → ℂ} {d : ℕ} (s : ContDiffOn ℝ w.length f {0}ᶜ)
    (h : ∀ t : ℝ, 0 < t → ∀ ξ, ξ ≠ 0 → f (t • ξ) = t⁻¹ ^ d • f ξ) {t : ℝ} (ht : 0 < t) {ξ : Sp n}
    (hξ : ξ ≠ 0) : Dw w f (t • ξ) = t⁻¹ ^ (d + w.length) • Dw w f ξ := by
  induction w generalizing f d with
  | nil => exact h t ht ξ hξ
  | cons i w ih =>
    have := ih (D_on isOpen_compl_singleton s i) (d := d + 1) fun t ht ξ hξ =>
      D_homog h i ht hξ (diffAt isOpen_compl_singleton s hξ)
    rw [Dw, this, List.length_cons, add_assoc, add_comm 1]

/-- Functions that are smooth away from `0` and constant on each ray satisfy the condition of
Mikhlin. -/
theorem homogeneous (k : ℕ) {m : Sp n → ℂ} (s : ContDiffOn ℝ k m {0}ᶜ)
    (h : ∀ t : ℝ, 0 < t → ∀ ξ, ξ ≠ 0 → m (t • ξ) = m ξ) :
    ∃ M' : ℝ, ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ ξ, ξ ≠ 0 →
      ‖pd α m ξ‖ ≤ M' * ‖ξ‖ ^ (-((∑ i, α i : ℕ) : ℤ)) := by
  have sw {w : List (Fin n)} (hw : w.length ≤ k) : ContDiffOn ℝ w.length m {0}ᶜ :=
    s.of_le (by exact_mod_cast hw)
  have B (w : List (Fin n)) : ∃ C : ℝ, 0 ≤ C ∧ (w.length ≤ k → ∀ ξ ∈ sphere (0 : Sp n) 1, ‖Dw w m ξ‖ ≤ C) := by
    by_cases hw : w.length ≤ k
    · have c : ContinuousOn (Dw w m) {0}ᶜ :=
        (Dw_on isOpen_compl_singleton (N := 0) w (by simpa using sw hw)).continuousOn
      obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Sp n) 1).exists_bound_of_continuousOn
        (c.mono fun ξ hξ (h0 : ξ = 0) => by simp [h0] at hξ)
      exact ⟨|C|, abs_nonneg C, fun _ ξ hξ => (hC ξ hξ).trans (le_abs_self C)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hw⟩
  choose C C0 hC using B
  have fin : {u : List (Fin n) | u.length ≤ k}.Finite := List.finite_length_le (Fin n) k
  refine ⟨∑ u ∈ fin.toFinset, C u, fun α hα ξ hξ => ?_⟩
  have hw : (word α).length ≤ k := by rwa [word_length]
  have p : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have v1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
  have v0 : ‖ξ‖⁻¹ • ξ ≠ 0 := norm_pos_iff.1 (by rw [v1]; exact one_pos)
  have e := Dw_homog (word α) (d := 0) (sw hw) (fun t ht ξ hξ => by simpa using h t ht ξ hξ) p v0
  rw [smul_smul, mul_inv_cancel₀ p.ne', one_smul, zero_add, word_length] at e
  rw [pd, e, norm_smul, norm_pow, norm_inv, norm_norm, zpow_neg, zpow_natCast, ← inv_pow, mul_comm]
  gcongr
  exact (hC _ hw _ (by simpa using v1)).trans
    (Finset.single_le_sum (fun u _ => C0 u) (fin.mem_toFinset.2 hw))

/-! ### The theorem -/

/-- ana.multipliers.mikhlin.proof. Let `n ≥ 1` and `k > n/2`. `Cond k M m` says that `m` has continuous
partial derivatives up to the order `k` away from `0` and satisfies the integral condition with `M`.
`F n` is the transform on `L²`, so `(F n).symm h.toLp` is `T_m f`. The value of `m` at `0` plays no role.

(1) `m` is bounded. (2) `‖T_m f‖_p ≤ C ‖f‖_p`, where `C` is chosen before `m`. (3) The condition of
Mikhlin implies the integral condition with a number that is chosen before `m`. (4) It holds for each
`m` that is smooth away from `0` and constant on the rays. -/
theorem mikhlin (n k : ℕ) (hn : 1 ≤ n) (hk : (n : ℝ) / 2 < k) :
    -- (1)
    (∀ (M : ℝ) (m : Sp n → ℂ), Cond k M m → ∃ B : ℝ, ∀ ξ, ξ ≠ 0 → ‖m ξ‖ ≤ B) ∧
    -- (2)
    (∀ M p : ℝ, 1 < p → ∃ C : ℝ≥0, ∀ m : Sp n → ℂ, Cond k M m → ∀ f : 𝓢(Sp n, ℂ),
      ∃ h : MemLp (fun ξ => m ξ * 𝓕 (f : Sp n → ℂ) ξ) 2,
        eLpNorm ((F n).symm h.toLp) (ENNReal.ofReal p) ≤ C * eLpNorm f (ENNReal.ofReal p)) ∧
    -- (3)
    (∀ M' : ℝ, ∃ M : ℝ, ∀ m : Sp n → ℂ, ContDiffOn ℝ k m {0}ᶜ →
      (∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ ξ, ξ ≠ 0 →
        ‖pd α m ξ‖ ≤ M' * ‖ξ‖ ^ (-((∑ i, α i : ℕ) : ℤ))) → Cond k M m) ∧
    -- (4)
    ∀ m : Sp n → ℂ, ContDiffOn ℝ ∞ m {0}ᶜ → (∀ t : ℝ, 0 < t → ∀ ξ, ξ ≠ 0 → m (t • ξ) = m ξ) →
      ∃ M' : ℝ, ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∀ ξ, ξ ≠ 0 →
        ‖pd α m ξ‖ ≤ M' * ‖ξ‖ ^ (-((∑ i, α i : ℕ) : ℤ)) := by
  obtain ⟨c, c0, S⟩ := sums (n := n) hk
  refine ⟨fun M m hm => ⟨_, (S M m hm).1⟩, fun M p hp => ?_, pointwise n k,
    fun m s h => homogeneous k (s.of_le (by exact_mod_cast le_top)) h⟩
  have A0 : 0 ≤ c * |M| := by positivity
  obtain ⟨C, hC⟩ := (Kernel.kernel n hn _ _ A0 A0).2 p hp
  refine ⟨C, fun m hm f => ?_⟩
  obtain ⟨hB, hN⟩ := S M m hm
  have fp : MemLp f (ENNReal.ofReal p) :=
    f.memLp _ (ENNReal.ofReal_pos.2 (by linarith)).ne' volume
  exact ⟨product hn hm hB f, limit hn hm hB (fun N => (hN N).1) (fun N => (hN N).2.1) f
    fun N => (hC _ (hN N).1 (hN N).2.2.1 (hN N).2.2.2 f fp).2.2⟩

end
end Arche.Lessons.Multipliers.Mikhlin
