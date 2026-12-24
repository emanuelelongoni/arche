import Arche.Lessons.Multipliers.PieceKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finitely many shells together

Step 3 of `ana.multipliers.mikhlin.proof`: the function `ψ` that cuts out the shells, the bound for
`m`, and the two conditions of `ana.multipliers.kernel` for the sums `K^N` of the kernels of the
shells `|j| ≤ N`, with numbers that do not depend on `N`.
-/

open MeasureTheory Set Filter Real
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

namespace Arche.Lessons.Multipliers.ShellSums
noncomputable section
open Weak Shells PieceKernel

variable {n : ℕ}

/-! ### The function `ψ` -/

/-- A smooth function of `|ξ|` that does not increase, `1` for `|ξ| ≤ 1` and `0` for `|ξ| ≥ 2`. -/
def η (ξ : Sp n) : ℝ := smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)

/-- `ψ(ξ) = η(ξ) - η(2ξ)`. -/
def ψ (ξ : Sp n) : ℝ := η ξ - η ((2 : ℝ) • ξ)

lemma η_smooth : ContDiff ℝ ∞ (η : Sp n → ℝ) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

lemma η_one {ξ : Sp n} (h : ‖ξ‖ ≤ 1) : η ξ = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ])

lemma η_zero {ξ : Sp n} (h : 2 ≤ ‖ξ‖) : η ξ = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg ξ])

lemma η_nonneg (ξ : Sp n) : 0 ≤ η ξ := smoothTransition.nonneg _

lemma η_le_one (ξ : Sp n) : η ξ ≤ 1 := smoothTransition.le_one _

lemma η_anti {ξ ζ : Sp n} (h : ‖ξ‖ ≤ ‖ζ‖) : η ζ ≤ η ξ :=
  smoothTransition.monotone (by have := pow_le_pow_left₀ (norm_nonneg ξ) h 2; linarith)

lemma norm_two (ξ : Sp n) : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by rw [norm_smul]; norm_num

lemma ψ_cut : Cut (ψ : Sp n → ℝ) where
  smooth := η_smooth.sub (η_smooth.comp (contDiff_const_smul _))
  zero ξ h := by
    by_cases h1 : 1 / 2 < ‖ξ‖
    · have h2 : 2 ≤ ‖ξ‖ := by
        by_contra c
        exact h ⟨h1, by linarith⟩
      rw [ψ, η_zero h2, η_zero (by rw [norm_two]; linarith), sub_zero]
    · rw [ψ, η_one (by linarith), η_one (by rw [norm_two]; linarith), sub_self]

/-- `0 ≤ ψ ≤ 1`. -/
lemma ψ_mem (ξ : Sp n) : 0 ≤ ψ ξ ∧ ψ ξ ≤ 1 :=
  ⟨sub_nonneg.2 (η_anti (by rw [norm_two]; linarith [norm_nonneg ξ])),
    by have := η_nonneg ((2 : ℝ) • ξ); have := η_le_one ξ; rw [ψ]; linarith⟩

/-- The scale `2^j`. -/
abbrev sc (j : ℤ) : ℝ := (2 : ℝ) ^ j

lemma sc_pos (j : ℤ) : 0 < sc j := by positivity

lemma ψ_diff (j : ℤ) (ξ : Sp n) : ψ ((sc j)⁻¹ • ξ) = η ((sc j)⁻¹ • ξ) - η ((sc (j - 1))⁻¹ • ξ) := by
  rw [ψ, smul_smul]
  congr 3
  rw [sc, sc, zpow_sub_one₀ two_ne_zero, mul_inv, inv_inv]; ring

/-- `∑_{|j| ≤ N} ψ(2^(-j) ξ)`. -/
def total (N : ℕ) (ξ : Sp n) : ℝ := ∑ i ∈ Finset.range (2 * N + 1), ψ ((sc ((i : ℤ) - N))⁻¹ • ξ)

/-- The sum telescopes. -/
lemma total_eq (N : ℕ) (ξ : Sp n) :
    total N ξ = η ((sc N)⁻¹ • ξ) - η ((sc (-(N : ℤ) - 1))⁻¹ • ξ) := by
  have := Finset.sum_range_sub (fun i : ℕ => η ((sc ((i : ℤ) - N - 1))⁻¹ • ξ)) (2 * N + 1)
  rw [show ((2 * N + 1 : ℕ) : ℤ) - N - 1 = N by push_cast; ring,
    show ((0 : ℕ) : ℤ) - N - 1 = -(N : ℤ) - 1 by simp] at this
  rw [← this, total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ψ_diff, show ((i + 1 : ℕ) : ℤ) - N - 1 = i - N by push_cast; ring]

lemma total_mem (N : ℕ) (ξ : Sp n) : 0 ≤ total N ξ ∧ total N ξ ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => (ψ_mem _).1, ?_⟩
  rw [total_eq]
  linarith [η_le_one ((sc N)⁻¹ • ξ), η_nonneg ((sc (-(N : ℤ) - 1))⁻¹ • ξ)]

/-- `∑ ψ(2^(-j) ξ) = 1` for `ξ ≠ 0`; the partial sums are in the end equal to `1`. -/
lemma total_lim {ξ : Sp n} (h : ξ ≠ 0) : ∀ᶠ N in atTop, total N ξ = 1 := by
  have p : 0 < ‖ξ‖ := norm_pos_iff.2 h
  have g := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)
  filter_upwards [g.eventually_ge_atTop ‖ξ‖, g.eventually_ge_atTop ‖ξ‖⁻¹] with N h1 h2
  rw [total_eq, η_one, η_zero, sub_zero]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (sc_pos _).le, ← zpow_neg,
      show -(-(N : ℤ) - 1) = N + 1 by ring, zpow_add_one₀ two_ne_zero, zpow_natCast]
    have := mul_le_mul_of_nonneg_right h2 p.le
    rw [inv_mul_cancel₀ p.ne'] at this
    linarith
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (sc_pos _).le, sc, zpow_natCast, inv_mul_le_iff₀
      (by positivity), mul_one]
    exact h1

lemma total_zero (N : ℕ) : total N (0 : Sp n) = 0 := by rw [total_eq]; simp

/-! ### The kernels -/

/-- `K_j`. -/
def Kj (m : Sp n → ℂ) (j : ℤ) : Sp n → ℂ := 𝓕⁻ (part ψ (sc j) m)

/-- `K^N`. -/
def KN (m : Sp n → ℂ) (N : ℕ) (x : Sp n) : ℂ := ∑ i ∈ Finset.range (2 * N + 1), Kj m ((i : ℤ) - N) x

/-- The transform of `K_j` is `m_j`. -/
lemma fourier_Kj {k : ℕ} {M : ℝ} {m : Sp n → ℂ} (hm : Cond k M m) (j : ℤ) (i : Integrable (Kj m j)) :
    𝓕 (Kj m j) = part ψ (sc j) m := by
  have c := (part_smooth ψ_cut (sc_pos j) hm.smooth).continuous
  refine c.fourier_fourierInv_eq
    (c.integrable_of_hasCompactSupport (part_compact ψ_cut (sc_pos j) m)) ?_
  refine i.comp_neg.congr (.of_forall fun x => ?_)
  simp only [Kj, Real.fourierInv_eq_fourier_neg, neg_neg]

/-- For `ξ ≠ 0` at most two of the `m_j` are not `0`, and `m = m_j + m_{j+1}`. -/
lemma two_shells (m : Sp n → ℂ) {ξ : Sp n} (h : ξ ≠ 0) :
    ∃ j, m ξ = part ψ (sc j) m ξ + part ψ (sc (j + 1)) m ξ := by
  obtain ⟨j, h1, h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 h) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨j, ?_⟩
  have a : η ((sc (j + 1))⁻¹ • ξ) = 1 := η_one (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (sc_pos _).le, inv_mul_le_iff₀ (sc_pos _), mul_one]
    exact h2.le)
  have b : η ((sc (j - 1))⁻¹ • ξ) = 0 := η_zero (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (sc_pos _).le, le_inv_mul_iff₀ (sc_pos _), sc,
      ← zpow_add_one₀ two_ne_zero, sub_add_cancel]
    exact h1)
  rw [part, part, ← add_smul, ψ_diff, ψ_diff, add_sub_cancel_right, a, b]
  simp

/-! ### The geometric series -/

lemma geometric {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ N : ℕ,
    ∑ i ∈ Finset.range (2 * N + 1), min (sc ((i : ℤ) - N) * t) ((sc ((i : ℤ) - N) * t) ^ (-δ)) ≤ C := by
  let q : ℝ := max (1 / 2) (2 ^ (-δ))
  have q0 : 0 < q := lt_max_of_lt_left (by norm_num)
  have q1 : q < 1 := max_lt (by norm_num) (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have S : Summable fun l : ℤ => q ^ l.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using summable_geometric_of_lt_one q0.le q1
  refine ⟨2 * ∑' l : ℤ, q ^ l.natAbs, by positivity, fun t ht N => ?_⟩
  obtain ⟨j₀, h1, h2⟩ := exists_mem_Ico_zpow ht (one_lt_two : (1 : ℝ) < 2)
  have term (j : ℤ) : min (sc j * t) ((sc j * t) ^ (-δ)) ≤ 2 * q ^ (j + j₀).natAbs := by
    have b1 : sc (j + j₀) ≤ sc j * t := by
      rw [sc, zpow_add₀ two_ne_zero]; gcongr
    have b2 : sc j * t ≤ 2 * sc (j + j₀) := by
      rw [show 2 * sc (j + j₀) = sc j * 2 ^ (j₀ + 1) by
        rw [sc, zpow_add₀ two_ne_zero, zpow_add_one₀ two_ne_zero]; ring]
      gcongr
    rcases lt_or_ge (j + j₀) 0 with h | h
    · refine (min_le_left _ _).trans (b2.trans ?_)
      gcongr
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h.le)
      have e : j + j₀ = -(l : ℤ) := by omega
      rw [e, Int.natAbs_neg, Int.natAbs_natCast, sc, zpow_neg, zpow_natCast, ← inv_pow]
      gcongr
      exact (by norm_num : (2 : ℝ)⁻¹ ≤ 1 / 2).trans (le_max_left _ _)
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le h
      refine (min_le_right _ _).trans ?_
      calc (sc j * t) ^ (-δ) ≤ (sc (j + j₀)) ^ (-δ) :=
            rpow_le_rpow_of_nonpos (sc_pos _) b1 (by linarith)
        _ = (2 ^ (-δ)) ^ l := by
            rw [hl, sc, zpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two,
              ← rpow_mul zero_le_two, mul_comm]
        _ ≤ q ^ (j + j₀).natAbs := by
            rw [hl, Int.natAbs_natCast]; gcongr; exact le_max_right _ _
        _ ≤ _ := by linarith [pow_pos q0 (j + j₀).natAbs]
  refine (Finset.sum_le_sum fun i _ => term _).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have inj : Function.Injective fun i : ℕ => (i : ℤ) - N + j₀ := fun a b h => by
    simp only at h; omega
  have := S.sum_le_tsum ((Finset.range (2 * N + 1)).map ⟨_, inj⟩) fun l _ => by positivity
  rwa [Finset.sum_map] at this

/-! ### Step 3 -/

/-- The shift of an integrable function, far out. -/
lemma far_shift {K : Sp n → ℂ} (i : Integrable K) (y : Sp n) :
    ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ ≤ 2 * ∫ x in {x | ‖y‖ ≤ ‖x‖}, ‖K x‖ := by
  have mS (r : ℝ) : MeasurableSet {x : Sp n | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have i' := i.comp_sub_right y
  have a : ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y)‖ ≤ ∫ x in {x | ‖y‖ ≤ ‖x‖}, ‖K x‖ := by
    let g : Sp n → ℝ := {x : Sp n | ‖y‖ ≤ ‖x‖}.indicator fun x => ‖K x‖
    have ig : Integrable g := i.norm.indicator (mS _)
    have g0 (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => norm_nonneg _) _
    have e : ∫ x in {x | ‖y‖ ≤ ‖x‖}, ‖K x‖ = ∫ x, g (x - y) := by
      rw [integral_sub_right_eq_self g y, integral_indicator (mS _)]
    have ig' : Integrable fun x => g (x - y) := ig.comp_sub_right y
    rw [e]
    refine (setIntegral_mono_on i'.norm.integrableOn ig'.integrableOn (mS _) fun x hx => ?_).trans
      (setIntegral_le_integral ig' (.of_forall fun x => g0 _))
    have h' : x - y ∈ {x : Sp n | ‖y‖ ≤ ‖x‖} := by
      have := norm_sub_norm_le x y
      simp only [mem_ofPred_eq] at hx ⊢; linarith
    exact (indicator_of_mem h' fun x => ‖K x‖).ge
  have b : ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K x‖ ≤ ∫ x in {x | ‖y‖ ≤ ‖x‖}, ‖K x‖ :=
    setIntegral_mono_set i.norm.integrableOn (.of_forall fun x => norm_nonneg _)
      (.of_forall fun x (h : 2 * ‖y‖ ≤ ‖x‖) => (by linarith [norm_nonneg y] : ‖y‖ ≤ ‖x‖))
  calc _ ≤ ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, (‖K (x - y)‖ + ‖K x‖) :=
        integral_mono (i'.sub i).norm.integrableOn (i'.norm.add i.norm).integrableOn
          fun x => norm_sub_le _ _
    _ ≤ _ := by
        rw [integral_add i'.norm.integrableOn i.norm.integrableOn]; linarith

/-- Step 3: `|m| ≤ cM`, and the kernels `K^N` satisfy both conditions with `A = B = cM`. -/
theorem sums {k : ℕ} (hk : (n : ℝ) / 2 < k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (M : ℝ) (m : Sp n → ℂ), Cond k M m →
    (∀ ξ, ξ ≠ 0 → ‖m ξ‖ ≤ c * |M|) ∧ ∀ N, Integrable (KN m N) ∧
      (∀ ξ, 𝓕 (KN m N) ξ = total N ξ • m ξ) ∧ (∀ ξ, ‖𝓕 (KN m N) ξ‖ ≤ c * |M|) ∧
      ∀ y, y ≠ 0 → ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖KN m N (x - y) - KN m N x‖ ≤ c * |M| := by
  obtain ⟨c, c0, H⟩ := integrals (ψ_cut (n := n)) hk
  obtain ⟨C, C0, G⟩ := geometric (δ := k - (n : ℝ) / 2) (by linarith)
  have le1 : 2 * c ≤ 2 * c * (1 + C) := by nlinarith
  refine ⟨2 * c * (1 + C), by positivity, fun M m hm => ?_⟩
  have h (j : ℤ) := H M m hm (sc j) (sc_pos j)
  have int (j : ℤ) : Integrable (Kj m j) := (h j).2.1
  have pb (j : ℤ) (ξ : Sp n) : ‖part ψ (sc j) m ξ‖ ≤ c * |M| := by
    rw [← fourier_Kj hm j (int j)]
    exact (FourierMeans.Transform.fourier_le _ ξ).trans (h j).2.2.1
  have mb (ξ : Sp n) (hξ : ξ ≠ 0) : ‖m ξ‖ ≤ 2 * c * (1 + C) * |M| := by
    obtain ⟨j, e⟩ := two_shells m hξ
    calc _ ≤ c * |M| + c * |M| := by rw [e]; exact (norm_add_le _ _).trans (add_le_add (pb _ _) (pb _ _))
      _ = 2 * c * |M| := by ring
      _ ≤ _ := by gcongr
  refine ⟨mb, fun N => ?_⟩
  have iN : Integrable (KN m N) := integrable_finsetSum _ fun i _ => int _
  have F (ξ : Sp n) : 𝓕 (KN m N) ξ = total N ξ • m ξ := by
    have : 𝓕 (KN m N) ξ = ∑ i ∈ Finset.range (2 * N + 1), 𝓕 (Kj m ((i : ℤ) - N)) ξ := by
      simp only [Real.fourier_eq, KN, Finset.smul_sum]
      exact integral_finsetSum _ fun i _ => (Real.fourierIntegral_convergent_iff ξ).2 (int _)
    rw [this, total, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [fourier_Kj hm _ (int _), part]
  refine ⟨iN, F, fun ξ => ?_, fun y hy => ?_⟩
  · rw [F]
    by_cases hξ : ξ = 0
    · rw [hξ, total_zero, zero_smul, norm_zero]; positivity
    · rw [norm_smul, Real.norm_of_nonneg (total_mem N ξ).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (total_mem N ξ).2).trans (mb ξ hξ)
  · have py : 0 < ‖y‖ := norm_pos_iff.2 hy
    have id (j : ℤ) : Integrable fun x => Kj m j (x - y) - Kj m j x := ((int j).comp_sub_right y).sub (int j)
    have one (j : ℤ) : ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖Kj m j (x - y) - Kj m j x‖ ≤
        2 * c * |M| * min (sc j * ‖y‖) ((sc j * ‖y‖) ^ (-(k - (n : ℝ) / 2))) := by
      have nn : 0 ≤ c * |M| := by positivity
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · refine (setIntegral_le_integral (id j).norm (.of_forall fun x => norm_nonneg _)).trans
          (((h j).2.2.2.1 y).trans ?_)
        have : 0 ≤ c * |M| * (sc j * ‖y‖) := by positivity
        linarith
      · refine (far_shift (int j) y).trans ?_
        have := (h j).2.2.2.2 ‖y‖ py
        rw [neg_sub]
        change ∫ x in {x | ‖y‖ ≤ ‖x‖}, ‖Kj m j x‖ ≤ _ at this
        linarith
    calc _ ≤ ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ∑ i ∈ Finset.range (2 * N + 1),
            ‖Kj m ((i : ℤ) - N) (x - y) - Kj m ((i : ℤ) - N) x‖ := by
          refine integral_mono ((iN.comp_sub_right y).sub iN).norm.integrableOn
            (integrable_finsetSum _ fun i _ => (id _).norm).integrableOn fun x => ?_
          simp only [KN, ← Finset.sum_sub_distrib]
          exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (2 * N + 1), ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖},
            ‖Kj m ((i : ℤ) - N) (x - y) - Kj m ((i : ℤ) - N) x‖ :=
          integral_finsetSum _ fun i _ => (id _).norm.integrableOn
      _ ≤ ∑ i ∈ Finset.range (2 * N + 1), 2 * c * |M| * min (sc ((i : ℤ) - N) * ‖y‖)
            ((sc ((i : ℤ) - N) * ‖y‖) ^ (-(k - (n : ℝ) / 2))) := Finset.sum_le_sum fun i _ => one _
      _ ≤ 2 * c * |M| * C := by
          rw [← Finset.mul_sum]; gcongr; exact G _ py N
      _ ≤ _ := by
          have : 0 ≤ c * |M| := by positivity
          nlinarith

end
end Arche.Lessons.Multipliers.ShellSums
