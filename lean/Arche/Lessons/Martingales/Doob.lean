import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Arche.Lessons.Martingales.Conditional

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.Doob
open Conditional

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ M} {X : ℕ → Ω → ℝ} {n : ℕ}

/-- The assumption: `X 0, …, X n` are nonnegative, integrable and known at their times, and the
estimate of the next member is at least the present one. -/
structure Rising (F : Filtration ℕ M) (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  nonneg : ∀ k ≤ n, ∀ ω, 0 ≤ X k ω
  meas : ∀ k ≤ n, StronglyMeasurable[F k] (X k)
  int : ∀ k ≤ n, Integrable (X k) μ
  rise : ∀ k < n, X k ≤ᵐ[μ] μ[X (k+1) | F k]

/-- The largest of `X 0, …, X n`. -/
def top (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n+1)).sup' nonempty_range_add_one fun k => X k ω

omit M in
lemma le_top {k : ℕ} (hk : k ≤ n) (ω : Ω) : X k ω ≤ top X n ω :=
  le_sup' (fun k => X k ω) (mem_range.mpr (Nat.lt_succ_of_le hk))

omit M in
lemma top_attained (ω : Ω) : ∃ k ≤ n, top X n ω = X k ω := by
  obtain ⟨k, hk, h⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n)) fun k => X k ω
  exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), h⟩

/-- For the absolute values of a martingale the assumption is Jensen's inequality. -/
lemma rising_abs {N : ℕ → Ω → ℝ} (h : Martingale N F μ) (n : ℕ) :
    Rising F μ (fun k ω => |N k ω|) n where
  nonneg _ _ _ := abs_nonneg _
  meas k _ := (h.stronglyMeasurable k).norm
  int k _ := (h.integrable k).abs
  rise k _ := by
    have cv : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) :=
      ⟨convex_univ, fun x _ y _ a b ha hb _ => by
        simpa [abs_mul, abs_of_nonneg, ha, hb] using abs_add_le (a * x) (b * y)⟩
    filter_upwards [(conditional (F.le k) (h.integrable (k+1))).2.2.2.1 _ cv
      (h.integrable (k+1)).abs, h.condExp_ae_eq (Nat.le_succ k)] with ω h₁ h₂
    rwa [h₂] at h₁

namespace Rising

lemma last (h : Rising F μ X n) {k : ℕ} (hk : k ≤ n) : X k ≤ᵐ[μ] μ[X n | F k] := by
  induction hk using Nat.decreasingInduction with
  | self => rw [condExp_of_stronglyMeasurable (F.le n) (h.meas n le_rfl) (h.int n le_rfl)]
  | @of_succ k hk ih =>
    have t := (conditional (F.le (k+1)) (h.int n le_rfl)).2.2.1.2.2 _ (F.mono (Nat.le_succ k))
    have m := ((conditional (F.le k) (h.int (k+1) hk)).2.2.1.1 _ integrable_condExp).2 ih
    exact (h.rise k hk).trans (m.trans t.le)

/-- What is known at the time `k` does not lower the mean of the last value. -/
lemma means (h : Rising F μ X n) {k : ℕ} (hk : k ≤ n) {A : Set Ω} (hA : MeasurableSet[F k] A) :
    ∫ ω in A, X k ω ∂μ ≤ ∫ ω in A, X n ω ∂μ := by
  rw [← (isCond (F.le k) (h.int n le_rfl)).eq A hA]
  exact setIntegral_mono_ae (h.int k hk).integrableOn integrable_condExp.integrableOn (h.last hk)

omit [IsProbabilityMeasure μ] in
lemma measTop (h : Rising F μ X n) : Measurable (top X n) := by
  have : top X n = (range (n+1)).sup' nonempty_range_add_one X := by
    ext ω; simp [top, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ fun k hk =>
    ((h.meas k (Nat.le_of_lt_succ (mem_range.mp hk))).mono (F.le k)).measurable

omit [IsProbabilityMeasure μ] in
lemma top_nonneg (h : Rising F μ X n) (ω : Ω) : 0 ≤ top X n ω :=
  (h.nonneg n le_rfl ω).trans (le_top le_rfl ω)

omit [IsProbabilityMeasure μ] in
/-- The event that the bound `r` is reached for the first time at the time `k`. -/
lemma measFirst (h : Rising F μ X n) (r : ℝ) {k : ℕ} (hk : k ≤ n) :
    MeasurableSet[F k] {ω | r ≤ X k ω ∧ ∀ j < k, X j ω < r} := by
  have e : {ω | r ≤ X k ω ∧ ∀ j < k, X j ω < r} =
      {ω | r ≤ X k ω} ∩ ⋂ j ∈ range k, {ω | X j ω < r} := by ext; simp
  rw [e]
  refine MeasurableSet.inter (measurableSet_le measurable_const (h.meas k hk).measurable) ?_
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  have hj := (mem_range.mp hj).le
  exact measurableSet_lt ((h.meas j (hj.trans hk)).mono (F.mono hj)).measurable measurable_const

/-- Step 1. Divide by the first time at which the bound is reached. -/
lemma first (h : Rising F μ X n) (r : ℝ) :
    r * μ.real {ω | r ≤ top X n ω} ≤ ∫ ω in {ω | r ≤ top X n ω}, X n ω ∂μ := by
  let A (k : ℕ) := {ω | r ≤ X k ω ∧ ∀ j < k, X j ω < r}
  have hA (k) (hk : k ∈ range (n+1)) : MeasurableSet[F k] (A k) :=
    h.measFirst r (Nat.le_of_lt_succ (mem_range.mp hk))
  have hA' (k) (hk : k ∈ range (n+1)) : MeasurableSet (A k) := F.le k _ (hA k hk)
  have union : {ω | r ≤ top X n ω} = ⋃ k ∈ range (n+1), A k := by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_iUnion, mem_range, exists_prop, A]
    constructor
    · intro hw
      have ex : ∃ k, k ≤ n ∧ r ≤ X k ω := by
        obtain ⟨k, hk, e⟩ := top_attained (X := X) (n := n) ω
        exact ⟨k, hk, e ▸ hw⟩
      classical
      refine ⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_spec ex).1, (Nat.find_spec ex).2, ?_⟩
      intro j hj
      by_contra hn
      exact Nat.find_min ex hj ⟨hj.le.trans (Nat.find_spec ex).1, not_lt.mp hn⟩
    · rintro ⟨k, hk, hr, _⟩
      exact hr.trans (le_top (Nat.le_of_lt_succ hk) ω)
  have disj : Set.PairwiseDisjoint ↑(range (n+1)) A := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    rintro ω ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    rcases lt_or_gt_of_ne hij with l | l
    · exact (h₄ i l).not_ge h₁
    · exact (h₂ j l).not_ge h₃
  rw [union, measureReal_biUnion_finset disj hA', mul_sum,
    integral_biUnion_finset _ hA' disj fun _ _ => (h.int n le_rfl).integrableOn]
  refine sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  refine le_trans ?_ (h.means hk' (hA k hk))
  have := setIntegral_mono_on (integrable_const r).integrableOn (h.int k hk').integrableOn
    (hA' k hk) (fun ω hw => hw.1)
  simpa [mul_comm] using this

/-- By Jensen's inequality the squares are integrable, and so is the square of the maximum. -/
lemma square_top (h : Rising F μ X n) (h2 : MemLp (X n) 2 μ) : MemLp (top X n) 2 μ := by
  have sq (k) (hk : k ≤ n) : Integrable (fun ω => X k ω ^ 2) μ := by
    have j := (conditional (F.le k) (h.int n le_rfl)).2.2.2.1 (fun x => x^2)
      (even_two.convexOn_pow) h2.integrable_sq
    refine integrable_condExp.mono' (((h.meas k hk).mono (F.le k)).pow 2).aestronglyMeasurable
      (f := fun ω => X k ω ^ 2) (g := μ[fun ω => X n ω ^ 2 | F k]) ?_
    filter_upwards [j, h.last hk] with ω h₁ h₂
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (h.nonneg k hk ω) h₂ 2).trans h₁
  rw [memLp_two_iff_integrable_sq h.measTop.aestronglyMeasurable]
  have hs := integrable_finsetSum (μ := μ) (range (n+1)) fun k hk =>
    sq k (Nat.le_of_lt_succ (mem_range.mp hk))
  refine hs.mono' (h.measTop.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨k, hk, e⟩ := top_attained (X := X) (n := n) ω
  rw [e]
  exact single_le_sum (f := fun k => X k ω ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Integrate the first inequality over the levels, and exchange the integrals. -/
lemma levels (h : Rising F μ X n) (h2 : MemLp (X n) 2 μ) :
    ∫ ω, top X n ω ^ 2 ∂μ ≤ 2 * ∫ ω, X n ω * top X n ω ∂μ := by
  have ht := h.square_top h2
  have hn := h.nonneg n le_rfl
  have hm : Measurable (X n) := ((h.meas n le_rfl).mono (F.le n)).measurable
  let ν := μ.withDensity fun ω => ENNReal.ofReal (X n ω)
  have left : ∫⁻ ω, ENNReal.ofReal (top X n ω ^ 2) ∂μ =
      ∫⁻ r in Set.Ioi (0:ℝ), μ {ω | r ≤ top X n ω} * ENNReal.ofReal (2 * r) := by
    rw [← lintegral_comp_eq_lintegral_meas_le_mul μ (ae_of_all _ h.top_nonneg)
      h.measTop.aemeasurable (g := fun r => 2 * r)
      (fun _ _ => (by fun_prop : Continuous fun r : ℝ => 2 * r).intervalIntegrable _ _)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        have : (0:ℝ) < r := hr
        change (0:ℝ) ≤ 2 * r
        positivity)]
    refine lintegral_congr fun ω => ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  have right : ∫⁻ r in Set.Ioi (0:ℝ), ν {ω | r ≤ top X n ω} =
      ∫⁻ ω, ENNReal.ofReal (X n ω * top X n ω) ∂μ := by
    rw [← lintegral_eq_lintegral_meas_le ν (ae_of_all _ h.top_nonneg) h.measTop.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal h.measTop.ennreal_ofReal]
    exact lintegral_congr fun ω => (ENNReal.ofReal_mul (hn ω)).symm
  have mid : ∫⁻ r in Set.Ioi (0:ℝ), μ {ω | r ≤ top X n ω} * ENNReal.ofReal (2 * r) ≤
      ∫⁻ r in Set.Ioi (0:ℝ), 2 * ν {ω | r ≤ top X n ω} := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hA : MeasurableSet {ω | r ≤ top X n ω} := measurableSet_le measurable_const h.measTop
    have hr : (0:ℝ) < r := hr
    rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
      (h.int n le_rfl).integrableOn (ae_of_all _ hn), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul measureReal_nonneg, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith [h.first r]
  have all := left.trans_le mid
  rw [lintegral_const_mul' _ _ (by simp), right,
    ← ofReal_integral_eq_lintegral_ofReal ht.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun ω => X n ω * top X n ω) μ from h2.integrable_mul ht)
      (ae_of_all _ fun ω => mul_nonneg (hn ω) (h.top_nonneg ω)),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)] at all
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun ω => mul_nonneg (hn ω) (h.top_nonneg ω)))).mp all

/-- Step 2. The inequality of Cauchy and Schwarz, and division. -/
lemma second (h : Rising F μ X n) (h2 : MemLp (X n) 2 μ) :
    ∫ ω, top X n ω ^ 2 ∂μ ≤ 4 * ∫ ω, X n ω ^ 2 ∂μ := by
  have ht := h.square_top h2
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ (h.nonneg n le_rfl)) (ae_of_all _ h.top_nonneg) (by simpa using h2)
    (by simpa using ht)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
  have a0 : 0 ≤ ∫ ω, top X n ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have b0 : 0 ≤ ∫ ω, X n ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have l := h.levels h2
  set a := ∫ ω, top X n ω ^ 2 ∂μ
  set b := ∫ ω, X n ω ^ 2 ∂μ
  rcases a0.eq_or_lt with z | z
  · rw [← z]; positivity
  have hs := Real.sqrt_pos.mpr z
  have ea := Real.mul_self_sqrt a0
  have eb := Real.mul_self_sqrt b0
  have : √a ≤ 2 * √b := le_of_mul_le_mul_right (by linarith) hs
  nlinarith [Real.sqrt_nonneg b]

end Rising

/-- prob.martingales.doob.proof. Divide by the first time at which the bound is reached; integrate
over the levels for the squares. The last part is the case of the absolute values of a martingale. -/
theorem doob (F : Filtration ℕ M) (n : ℕ) :
    (∀ X : ℕ → Ω → ℝ, Rising F μ X n →
      (∀ r > 0, r * μ.real {ω | r ≤ top X n ω} ≤ ∫ ω in {ω | r ≤ top X n ω}, X n ω ∂μ ∧
        ∫ ω in {ω | r ≤ top X n ω}, X n ω ∂μ ≤ ∫ ω, X n ω ∂μ) ∧
      ∫⁻ ω, ENNReal.ofReal (top X n ω ^ 2) ∂μ ≤ 4 * ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂μ ∧
      (MemLp (X n) 2 μ → MemLp (top X n) 2 μ ∧
        ∫ ω, top X n ω ^ 2 ∂μ ≤ 4 * ∫ ω, X n ω ^ 2 ∂μ)) ∧
    (∀ N : ℕ → Ω → ℝ, Martingale N F μ → Rising F μ (fun k ω => |N k ω|) n) := by
  refine ⟨fun X h => ⟨fun r _ => ⟨h.first r, setIntegral_le_integral (h.int n le_rfl)
    (ae_of_all _ (h.nonneg n le_rfl))⟩, ?_, fun h2 => ⟨h.square_top h2, h.second h2⟩⟩,
    fun N hN => rising_abs hN n⟩
  by_cases h2 : MemLp (X n) 2 μ
  · rw [← ofReal_integral_eq_lintegral_ofReal (h.square_top h2).integrable_sq
        (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (h.second h2)
  · have inf : ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂μ = ∞ := by
      by_contra hf
      have hm := ((h.meas n le_rfl).mono (F.le n)).aestronglyMeasurable (μ := μ)
      exact h2 ((memLp_two_iff_integrable_sq hm).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) (ae_of_all _ fun _ => sq_nonneg _)).mp hf))
    rw [inf, ENNReal.mul_top (by norm_num)]
    exact _root_.le_top

end Arche.Lessons.Martingales.Doob
