import Arche.Lessons.SobolevSpaces.SobolevPotentialsOne
import Arche.Lessons.SobolevSpaces.Weak
import Arche.Lessons.SobolevSpaces.Shared
import Arche.Lessons.LebesgueMeasure.Polar

/-!
Sobolev's inequality for `1 ≤ p < n` by Hedberg's comparison of a potential with the maximal
function. For `p = 1` the maximal function has only a weak bound, and the function is cut into
layers by its values (`SobolevPotentialsOne.lean`). All inequalities are between extended nonnegative numbers.
-/

noncomputable section
namespace Arche.Lessons.SobolevSpaces.SobolevPotentials
open MeasureTheory Filter Topology Set Metric
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.LebesgueMeasure
open Arche.Lessons.SobolevSpaces.Marcinkiewicz (maximal maxConst maximal_measurable maximal_bound beyond)
open Arche.Lessons.SobolevSpaces.SobolevPotentialsOne (maximal_weak oneConst oneConst_ne_top test_one)
open scoped ENNReal NNReal Gradient

variable {n : ℕ}

/-- The factor `|y|^{1-n}`. -/
def K (y : E n) : ℝ≥0∞ := ENNReal.ofReal (‖y‖ ^ (1 - (n : ℝ)))

lemma K_measurable : Measurable (K (n := n)) := by unfold K; fun_prop

/-- The volume of the unit ball. -/
def vol (n : ℕ) : ℝ≥0∞ := volume (ball (0 : E n) 1)

lemma vol_ne_zero : vol n ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
lemma vol_ne_top : vol n ≠ ∞ := measure_ball_lt_top.ne

lemma nontriv (hn : 0 < n) : Nontrivial (E n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-! ### Step 1: a formula for the function -/

/-- The integral along the half-line with the direction `θ`. -/
lemma halfLine {f : E n → ℝ} (hf : IsTest univ f) (x : E n) {θ : E n} (hθ : ‖θ‖ = 1) :
    ‖f x‖ₑ ≤ ∫⁻ r in Ioi (0 : ℝ), ‖∇ f (x + r • θ)‖ₑ := by
  let u (r : ℝ) := f (x + r • θ)
  have hu : ContDiff ℝ 1 u := (hf.smooth.of_le (by simp)).comp (by fun_prop)
  have cu : HasCompactSupport u := by
    refine hf.compact.comp_isClosedEmbedding (Isometry.isClosedEmbedding ?_)
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hθ, mul_one, dist_eq_norm]
  have d (r : ℝ) : deriv u r = fderiv ℝ f (x + r • θ) θ := by
    have a : HasDerivAt (fun r : ℝ => x + r • θ) θ r := by
      simpa using ((hasDerivAt_id r).smul_const θ).const_add x
    exact ((hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r a).deriv
  have b : ‖u 0‖ₑ ≤ ∫⁻ t in Ioi 0, ‖deriv u t‖ₑ := by
    rw [← eNorm_neg, ← cu.integral_Ioi_deriv_eq hu 0]
    exact eNorm_integral_le_lintegral_eNorm _
  have e : u 0 = f x := by simp [u]
  rw [e] at b
  refine b.trans (lintegral_mono fun r => ?_)
  rw [d, ← ofReal_norm, ← ofReal_norm, norm_grad]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [hθ] using (fderiv ℝ f (x + r • θ)).le_opNorm θ

/-- Step 1. The mean over all directions, in polar coordinates around `x`. The area of the unit
sphere is `n` times the volume of the unit ball. -/
lemma formula (hn : 0 < n) {f : E n → ℝ} (hf : IsTest univ f) (x : E n) :
    n * vol n * ‖f x‖ₑ ≤ ∫⁻ y, ‖∇ f (x + y)‖ₑ * K y := by
  have := nontriv hn
  have cg : Continuous (∇ f) := continuous_grad (hf.smooth.of_le (by simp))
  have mu : Measurable fun y : E n => ‖∇ f (x + y)‖ₑ :=
    (cg.comp (by fun_prop : Continuous fun y : E n => x + y)).measurable.eNorm
  let σ := (volume : Measure (E n)).toSphere
  calc n * vol n * ‖f x‖ₑ = ∫⁻ _ : sphere (0 : E n) 1, ‖f x‖ₑ ∂σ := by
        rw [lintegral_const, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, mul_comm]; rfl
    _ ≤ ∫⁻ θ : sphere (0 : E n) 1, (∫⁻ r in Ioi (0 : ℝ), ‖∇ f (x + r • θ.val)‖ₑ) ∂σ :=
        lintegral_mono fun θ => halfLine hf x (by simp)
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : E n) 1, ‖∇ f (x + r • θ.val)‖ₑ ∂σ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (cg.comp (by fun_prop : Continuous fun z : sphere (0 : E n) 1 × ℝ =>
          x + z.2 • z.1.val)).measurable.eNorm
    _ = ∫⁻ y, ‖∇ f (x + y)‖ₑ * K y := by
        rw [Polar.polar volume (f := fun y => ‖∇ f (x + y)‖ₑ * K y) (mu.mul K_measurable)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr : 0 < r := hr
        have k (θ : sphere (0 : E n) 1) : K (r • θ.val) = ENNReal.ofReal (r ^ (1 - (n : ℝ))) := by
          rw [K, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.property, mul_one]
        simp only [k]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
          finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hn]
        simp [σ]

/-! ### Step 2: near and far -/

/-- The integral over a ball is at most its volume times the maximal function. -/
lemma ball_le (u : E n → E n) (x : E n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y in ball 0 ρ, ‖u (x + y)‖ₑ ≤ ENNReal.ofReal (ρ ^ n) * vol n * maximal volume u x := by
  have t : ∫⁻ y in ball 0 ρ, ‖u (x + y)‖ₑ = ∫⁻ y in ball x ρ, ‖u y‖ₑ := by
    have := (measurePreserving_add_left (volume : Measure (E n)) x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding (fun y => ‖u y‖ₑ) (ball x ρ)
    rw [← this]
    congr 2
    ext y; simp [dist_eq_norm]
  have v : volume (ball x ρ) = ENNReal.ofReal (ρ ^ n) * vol n := by
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, vol]
  have h : (∫⁻ y in ball x ρ, ‖u y‖ₑ) / volume (ball x ρ) ≤ maximal volume u x :=
    le_iSup₂_of_le (f := fun r (_ : 0 < r) => (∫⁻ y in ball x r, ‖u y‖ₑ) / volume (ball x r)) ρ hρ le_rfl
  rw [t, ← v, mul_comm]
  exact (ENNReal.div_le_iff (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne).mp h

/-- One shell. -/
lemma shell (hn : 0 < n) (u : E n → E n) (x : E n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y in ball 0 ρ \ ball 0 (ρ / 2), ‖u (x + y)‖ₑ * K y ≤
      ENNReal.ofReal (2 ^ ((n : ℝ) - 1) * ρ) * vol n * maximal volume u x := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc _ ≤ ∫⁻ y in ball 0 ρ \ ball 0 (ρ / 2), ENNReal.ofReal ((ρ / 2) ^ (1 - (n : ℝ))) * ‖u (x + y)‖ₑ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
        rw [mul_comm]
        have : ρ / 2 ≤ ‖y‖ := by simpa using hy.2
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith))) _
    _ ≤ ENNReal.ofReal ((ρ / 2) ^ (1 - (n : ℝ))) * ∫⁻ y in ball 0 ρ, ‖u (x + y)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact sdiff_subset
    _ ≤ ENNReal.ofReal ((ρ / 2) ^ (1 - (n : ℝ))) *
          (ENNReal.ofReal (ρ ^ n) * vol n * maximal volume u x) := by gcongr; exact ball_le u x hρ
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        rw [Real.div_rpow hρ.le (by norm_num), div_mul_eq_mul_div, ← Real.rpow_natCast,
          ← Real.rpow_add hρ, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
        simp

/-- The near part: the sum over the shells with the radii `r/2^k`. -/
lemma near (hn : 0 < n) (u : E n → E n) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball 0 r, ‖u (x + y)‖ₑ * K y ≤
      ENNReal.ofReal (2 ^ (n : ℝ) * r) * vol n * maximal volume u x := by
  have := nontriv hn
  let S (k : ℕ) : Set (E n) := ball 0 (r * (1 / 2) ^ k) \ ball 0 (r * (1 / 2) ^ k / 2)
  have cover : ball (0 : E n) r ⊆ {0} ∪ ⋃ k, S k := by
    intro y hy
    rcases eq_or_ne y 0 with h | h
    · exact .inl h
    have p := norm_pos_iff.mpr h
    have hy : ‖y‖ < r := by simpa using hy
    have ex : ∃ k : ℕ, r * (1 / 2) ^ k / 2 ≤ ‖y‖ := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos p hr) (show (1 / 2 : ℝ) < 1 by norm_num)
      rw [lt_div_iff₀ hr] at hk
      exact ⟨k, by linarith⟩
    classical
    refine .inr (mem_iUnion.mpr ⟨Nat.find ex, ?_, by simpa using Nat.find_spec ex⟩)
    rw [mem_ball_zero_iff]
    rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
    · rw [z, pow_zero, mul_one]; exact hy
    · have := not_le.mp (Nat.find_min ex (Nat.sub_lt z one_pos))
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
      rw [hj] at this ⊢
      simp only [Nat.succ_sub_one] at this
      rwa [Nat.succ_eq_add_one, pow_succ, ← mul_assoc, mul_one_div]
  calc _ ≤ ∫⁻ y in {0} ∪ ⋃ k, S k, ‖u (x + y)‖ₑ * K y := lintegral_mono_set cover
    _ ≤ ∫⁻ y in ⋃ k, S k, ‖u (x + y)‖ₑ * K y := by
        refine (lintegral_union_le _ _ _).trans_eq ?_
        rw [setLIntegral_measure_zero _ _ (measure_singleton _), zero_add]
    _ ≤ ∑' k, ∫⁻ y in S k, ‖u (x + y)‖ₑ * K y := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ ((n : ℝ) - 1) * r * (1 / 2) ^ k) * (vol n * maximal volume u x) := by
        refine tsum_le_tsum fun k => (shell hn u x (by positivity)).trans_eq ?_
        rw [mul_assoc, mul_assoc (2 ^ ((n : ℝ) - 1))]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, ← mul_assoc]
        congr 3
        rw [Real.rpow_sub_one (by norm_num)]; ring

/-- The constant of the far part. -/
def farConst (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (n * vol n * ENNReal.ofReal ((p - 1) / (n - p))) ^ ((p - 1) / p)

/-- The far part for `p > 1`: Hölder's inequality with `p' = p/(p-1)`. -/
lemma far_gt {p : ℝ} (p1 : 1 < p) (pn : p < n) {u : E n → E n} (hu : Measurable u) (x : E n) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in (ball 0 r)ᶜ, ‖u (x + y)‖ₑ * K y ≤
      farConst n p * ENNReal.ofReal (r ^ (1 - n / p)) * eLpNorm u (ENNReal.ofReal p) volume := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < p - 1 := by linarith
  have d0 : 0 < n - p := by linarith
  have hn : 0 < n := by have : (0 : ℝ) < n := by linarith
                        exact_mod_cast this
  have := nontriv hn
  have hc : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent p1
  have ms : MeasurableSet (ball (0 : E n) r)ᶜ := measurableSet_ball.compl
  have A : (∫⁻ y in (ball 0 r)ᶜ, ‖u (x + y)‖ₑ ^ p) ^ (1 / p) ≤ eLpNorm u (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using p0) (by simp) hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal p0.le]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    exact lintegral_add_left_eq_self (fun y => ‖u y‖ₑ ^ p) x
  -- the exponent `(1-n)p' + n - 1` is less than `-1`
  let e := (1 - (n : ℝ)) * (p / (p - 1)) + (n - 1)
  have e1 : e + 1 = -((n - p) / (p - 1)) := by simp only [e]; field_simp; ring
  have B : ∫⁻ y : E n in (ball 0 r)ᶜ, K y ^ (p / (p - 1)) =
      n * vol n * ENNReal.ofReal ((p - 1) / (n - p)) * ENNReal.ofReal (r ^ (e + 1)) := by
    let F : ℝ → ℝ≥0∞ := (Ici r).indicator fun s => ENNReal.ofReal (s ^ (1 - (n : ℝ))) ^ (p / (p - 1))
    have mF : Measurable F := Measurable.indicator (by fun_prop) measurableSet_Ici
    have a : ∫⁻ y : E n in (ball 0 r)ᶜ, K y ^ (p / (p - 1)) = ∫⁻ y : E n, F ‖y‖ := by
      rw [← lintegral_indicator ms]
      refine lintegral_congr fun y => ?_
      by_cases h : r ≤ ‖y‖
      · rw [indicator_of_mem (by simpa using h)]; 
        simp only [F]; rw [indicator_of_mem (show ‖y‖ ∈ Ici r from h)]; rfl
      · rw [indicator_of_notMem (by simpa using h)]; 
        simp only [F]; rw [indicator_of_notMem (show ‖y‖ ∉ Ici r from h)]
    have b : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) * F s = ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ e) := by
      have i (s : ℝ) : ENNReal.ofReal (s ^ (n - 1)) * F s = (Ici r).indicator (fun s =>
          ENNReal.ofReal (s ^ (n - 1)) * ENNReal.ofReal (s ^ (1 - (n : ℝ))) ^ (p / (p - 1))) s := by
        simp only [F, indicator]; split_ifs <;> simp
      simp only [i]
      rw [setLIntegral_indicator measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ioi.mpr hr),
        restrict_Ioi_eq_restrict_Ici]
      refine setLIntegral_congr_fun measurableSet_Ici fun s hs => ?_
      have s0 : 0 < s := hr.trans_le hs
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_mul s0.le, ← Real.rpow_natCast, ← Real.rpow_add s0, Nat.cast_sub hn]
      congr 2; simp only [e]; push_cast; ring
    have e2 : e < -1 := by
      have : 0 < (n - p) / (p - 1) := by positivity
      linarith
    rw [a, Polar.radial volume mF, finrank_euclideanSpace_fin, b, beyond e2 hr, vol,
      mul_assoc _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [e1]; field_simp
  calc _ ≤ (∫⁻ y in (ball 0 r)ᶜ, ‖u (x + y)‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ y : E n in (ball 0 r)ᶜ, K y ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hc
          (hu.comp (measurable_const_add x)).eNorm.aemeasurable K_measurable.aemeasurable
    _ ≤ eLpNorm u (ENNReal.ofReal p) volume *
        (∫⁻ y : E n in (ball 0 r)ᶜ, K y ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by gcongr
    _ = _ := by
        rw [mul_comm, B, one_div_div, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), farConst,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hr.le]
        congr 4
        rw [e1]; field_simp; ring

/-- The far part for `p = 1`: the factor `|y|^{1-n}` is at most `r^{1-n}`. -/
lemma far_one (n1 : (1 : ℝ) < n) {u : E n → E n} (hu : Measurable u) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in (ball 0 r)ᶜ, ‖u (x + y)‖ₑ * K y ≤ ENNReal.ofReal (r ^ (1 - (n : ℝ))) * eLpNorm u 1 volume := by
  calc _ ≤ ∫⁻ y in (ball 0 r)ᶜ, ENNReal.ofReal (r ^ (1 - (n : ℝ))) * ‖u (x + y)‖ₑ := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
        rw [mul_comm]
        have : r ≤ ‖y‖ := by simpa using hy
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hr this (by linarith))) _
    _ ≤ ENNReal.ofReal (r ^ (1 - (n : ℝ))) * ∫⁻ y, ‖u (x + y)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [lintegral_add_left_eq_self (fun y => ‖u y‖ₑ) x, eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]

/-- The far part. The constant is `1` for `p = 1`. -/
lemma far {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {u : E n → E n} (hu : Measurable u) (x : E n) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in (ball 0 r)ᶜ, ‖u (x + y)‖ₑ * K y ≤
      farConst n p * ENNReal.ofReal (r ^ (1 - n / p)) * eLpNorm u (ENNReal.ofReal p) volume := by
  rcases p1.eq_or_lt with rfl | p1
  · simpa [farConst] using far_one pn hu x hr
  · exact far_gt p1 pn hu x hr

/-- The constants of the two parts. -/
def nearConst (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 ^ (n : ℝ)) * vol n

/-- Step 2. -/
lemma split {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {f : E n → ℝ} (hf : IsTest univ f) (x : E n) {r : ℝ}
    (hr : 0 < r) : n * vol n * ‖f x‖ₑ ≤
      nearConst n * (ENNReal.ofReal r * maximal volume (∇ f) x) +
      farConst n p * (ENNReal.ofReal (r ^ (1 - n / p)) * eLpNorm (∇ f) (ENNReal.ofReal p) volume) := by
  have hn : 0 < n := by have : (0 : ℝ) < n := by linarith
                        exact_mod_cast this
  have cg : Continuous (∇ f) := continuous_grad (hf.smooth.of_le (by simp))
  refine (formula hn hf x).trans ?_
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : E n)) (ε := r))]
  refine add_le_add ((near hn _ x hr).trans_eq ?_) ((far p1 pn cg.measurable x hr).trans_eq (mul_assoc _ _ _))
  rw [nearConst, ENNReal.ofReal_mul (by positivity)]
  ring

/-! ### Step 3: the best radius -/

/-- The two terms are equal for the radius `(N/M)^{p/n}`. -/
lemma radius {p m : ℝ} (p0 : 0 < p) (m0 : 0 < m) {M N : ℝ≥0∞} (M0 : M ≠ 0) (Mt : M ≠ ∞) (N0 : N ≠ 0)
    (Nt : N ≠ ∞) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r * M = M ^ (1 - p / m) * N ^ (p / m) ∧
      ENNReal.ofReal (r ^ (1 - m / p)) * N = M ^ (1 - p / m) * N ^ (p / m) := by
  lift M to ℝ≥0 using Mt
  lift N to ℝ≥0 using Nt
  have a : (0 : ℝ) < M := by simpa [pos_iff_ne_zero] using M0
  have b : (0 : ℝ) < N := by simpa [pos_iff_ne_zero] using N0
  have e (z : ℝ≥0) : (z : ℝ≥0∞) = ENNReal.ofReal z := (ENNReal.ofReal_coe_nnreal).symm
  have r0 : (0 : ℝ) < (N / M : ℝ) ^ (p / m) := by positivity
  have right : (M : ℝ≥0∞) ^ (1 - p / m) * (N : ℝ≥0∞) ^ (p / m) =
      ENNReal.ofReal ((M : ℝ) ^ (1 - p / m) * (N : ℝ) ^ (p / m)) := by
    rw [e M, e N, ENNReal.ofReal_rpow_of_pos a, ENNReal.ofReal_rpow_of_pos b, ENNReal.ofReal_mul (by positivity)]
  refine ⟨_, r0, ?_, ?_⟩
  · rw [right, e M, ← ENNReal.ofReal_mul r0.le, Real.div_rpow b.le a.le, Real.rpow_sub a, Real.rpow_one]
    congr 1; field_simp
  · rw [right, e N, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have k : p / m * (1 - m / p) = p / m - 1 := by field_simp
    rw [k, Real.div_rpow b.le a.le, Real.rpow_sub b, Real.rpow_sub a, Real.rpow_sub a, Real.rpow_one, Real.rpow_one]
    congr 1; field_simp

/-- The maximal function is finite almost everywhere: by its norm for `p > 1`, and by the weak
bound for `p = 1`. -/
lemma maximal_finite {p : ℝ} (p1 : 1 ≤ p) {f : E n → E n} (hf : Measurable f)
    (mem : MemLp f (ENNReal.ofReal p) volume) : ∀ᵐ x : E n, maximal volume f x < ∞ := by
  rcases p1.eq_or_lt with rfl | p1
  · rw [ENNReal.ofReal_one] at mem
    have l : Tendsto (fun k : ℕ => Maximal.factor (E n) * (eLpNorm f 1 volume / ((k : ℝ≥0∞) + 1)))
        atTop (𝓝 0) := by
      have a : Tendsto (fun k : ℕ => (k : ℝ≥0∞) + 1) atTop (𝓝 ∞) := by
        simpa using ENNReal.tendsto_nat_nhds_top.add_const 1
      have b := ENNReal.Tendsto.const_div a (a := eLpNorm f 1 volume) (.inr mem.eLpNorm_ne_top)
      simpa using ENNReal.Tendsto.const_mul b (a := Maximal.factor (E n)) (.inr ENNReal.ofReal_ne_top)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' l fun k => ?_)
    refine (measure_mono fun x hx => ?_).trans (maximal_weak f hf (by simp) (by finiteness))
    have hx : maximal volume f x = ∞ := by simpa using hx
    simp [hx]
  · have p0 : 0 < p := by linarith
    have mb := maximal_bound (volume : Measure (E n)) (E := E n) p1
    have h : eLpNorm (maximal volume f) (ENNReal.ofReal p) (volume : Measure (E n)) < ∞ :=
      (mb.2 _ mem).trans_lt (ENNReal.mul_lt_top mb.1 mem.eLpNorm_lt_top)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using p0) (by simp)
      (maximal_measurable _ _).aestronglyMeasurable, ENNReal.toReal_ofReal p0.le,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at h
    filter_upwards [ae_lt_top ((maximal_measurable _ _).eNorm.pow_const _) h.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos p0).mp (by simpa only [eNorm_eq_self] using hx)

/-- The constant in the pointwise bound. -/
def pointConst (n : ℕ) (p : ℝ) : ℝ≥0∞ := (nearConst n + farConst n p) / (n * vol n)

/-- `|f| ≤ c (M|∇f|)^{1-p/n} ‖∇f‖_p^{p/n}` almost everywhere. -/
lemma pointwise {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {f : E n → ℝ} (hf : IsTest univ f) :
    ∀ᵐ x : E n, ‖f x‖ₑ ≤ pointConst n p * (maximal volume (∇ f) x ^ (1 - p / n) *
      eLpNorm (∇ f) (ENNReal.ofReal p) volume ^ (p / n)) := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast n0
  have c0 : (n : ℝ≥0∞) * vol n ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') vol_ne_zero
  have ct : (n : ℝ≥0∞) * vol n ≠ ∞ := ENNReal.mul_ne_top (by simp) vol_ne_top
  have mem : MemLp (∇ f) (ENNReal.ofReal p) volume := hf.grad_memLp _
  have Mfin := maximal_finite p1 (continuous_grad (hf.smooth.of_le (by simp))).measurable mem
  set N := eLpNorm (∇ f) (ENNReal.ofReal p) volume
  filter_upwards [Mfin] with x hx
  set M := maximal volume (∇ f) x with hM
  rw [pointConst, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl c0) (.inl ct), mul_comm]
  -- if the maximal function is `0` at one point, then `∇f = 0` almost everywhere
  have zero (h : M = 0) : N = 0 := by
    have z (k : ℕ) : ∀ᵐ y ∂volume.restrict (ball x (k + 1 : ℝ)), ∇ f y = 0 := by
      have k0 : (0 : ℝ) < k + 1 := by positivity
      have l : (∫⁻ y in ball x (k + 1 : ℝ), ‖∇ f y‖ₑ) / volume (ball x (k + 1 : ℝ)) ≤ M :=
        le_iSup₂_of_le (f := fun r (_ : 0 < r) => (∫⁻ y in ball x r, ‖∇ f y‖ₑ) / volume (ball x r)) _ k0 le_rfl
      rw [h, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff, or_iff_left measure_ball_lt_top.ne] at l
      rw [lintegral_eq_zero_iff (continuous_grad (hf.smooth.of_le (by simp))).measurable.eNorm] at l
      filter_upwards [l] with y hy
      simpa using hy
    have : ∀ᵐ y, ∇ f y = 0 := by
      rw [← Measure.restrict_univ (μ := volume), ← iUnion_ball_nat_succ x, ae_restrict_iUnion_iff]
      exact fun k => by simpa using z k
    exact (eLpNorm_congr_ae this).trans eLpNorm_zero
  rcases eq_or_ne N 0 with hN | hN
  · -- the gradient is `0`, and so is the function
    have g0 : ∇ f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff (by simpa using p0)).mp hN
    have := formula hn hf x
    have i : ∫⁻ y, ‖∇ f (x + y)‖ₑ * K y = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae g0] with y hy
      have hy : ∇ f (x + y) = 0 := hy
      rw [hy]; simp
    rw [i] at this
    exact this.trans zero_le
  · obtain ⟨r, r0, a, b⟩ := radius p0 n0 (fun h => hN (zero h)) hx.ne hN mem.eLpNorm_ne_top
    have := split p1 pn hf x r0
    rwa [a, b, ← add_mul] at this

/-! ### Step 4: exponents greater than one -/

/-- The constant of the inequality for `p > 1`. It depends only on `n` and `p`. -/
def const (n : ℕ) (p : ℝ) : ℝ≥0∞ := pointConst n p * maxConst n p ^ ((n - p) / n)

lemma const_ne_top {p : ℝ} (p1 : 1 < p) (pn : p < n) : const n p ≠ ∞ := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast n0
  have mb := (maximal_bound (volume : Measure (E n)) (E := E n) p1).1
  rw [finrank_euclideanSpace_fin] at mb
  have f1 : farConst n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) p0.le)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) vol_ne_top) ENNReal.ofReal_ne_top)
  refine ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top vol_ne_top, f1⟩)
    (mul_ne_zero (by exact_mod_cast hn.ne') vol_ne_zero)) ?_
  exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) n0.le) mb.ne

/-- Step 4. The inequality for test functions and `p > 1`, by the bound for the maximal function. -/
lemma test_gt {p : ℝ} (p1 : 1 < p) (pn : p < n) {f : E n → ℝ} (hf : IsTest univ f) :
    eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume ≤
      const n p * eLpNorm (∇ f) (ENNReal.ofReal p) volume := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have d0 : 0 < (n : ℝ) - p := by linarith
  have mem : MemLp (∇ f) (ENNReal.ofReal p) volume := hf.grad_memLp _
  have mb := (maximal_bound (volume : Measure (E n)) (E := E n) p1).2 _ mem
  rw [finrank_euclideanSpace_fin] at mb
  set N := eLpNorm (∇ f) (ENNReal.ofReal p) volume
  let q := n * p / (n - p)
  have q0 : 0 < q := by positivity
  let c := pointConst n p * N ^ (p / n)
  have mm := maximal_measurable (volume : Measure (E n)) (∇ f)
  have eM : (∫⁻ x : E n, maximal volume (∇ f) x ^ p) ^ (1 / p) ≤ maxConst n p * N := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using p0) (by simp) mm.aestronglyMeasurable,
      ENNReal.toReal_ofReal p0.le] at mb
    simpa using mb
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using q0) (by simp)
    hf.smooth.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal q0.le]
  calc (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) ≤ (∫⁻ x, c ^ q * maximal volume (∇ f) x ^ p) ^ (1 / q) := by
        gcongr ?_ ^ _
        refine lintegral_mono_ae ((pointwise p1.le pn hf).mono fun x hx => ?_)
        refine (ENNReal.rpow_le_rpow hx q0.le).trans_eq ?_
        rw [mul_comm (maximal volume (∇ f) x ^ _), ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul]
        congr 2
        simp only [q]; field_simp
    _ = c * ((∫⁻ x, maximal volume (∇ f) x ^ p) ^ (1 / p)) ^ (p / q) := by
        rw [lintegral_const_mul _ (mm.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · rw [mul_one_div_cancel q0.ne', ENNReal.rpow_one]
        · field_simp
    _ ≤ c * (maxConst n p * N) ^ (p / q) := by gcongr
    _ = _ := by
        have e : p / q = (n - p) / n := by simp only [q]; field_simp
        have s : N = N ^ (p / n) * N ^ ((n - p) / n) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), ← add_div]
          simp [n0.ne']
        rw [e, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), const]
        conv_rhs => rw [s]
        simp only [c]; ring

lemma pointConst_ne_top {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) : pointConst n p ≠ ∞ := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have f1 : farConst n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) (by linarith))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) vol_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top vol_ne_top, f1⟩)
    (mul_ne_zero (by exact_mod_cast hn.ne') vol_ne_zero)

lemma pointConst_ne_zero : pointConst n 1 ≠ 0 := by
  have : farConst n 1 = 1 := by simp [farConst]
  rw [pointConst, this]
  exact ENNReal.div_ne_zero.mpr ⟨by simp, ENNReal.mul_ne_top (by simp) vol_ne_top⟩

/-- Steps 4 and 5 together: the inequality for test functions. -/
lemma test {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) : ∃ C : ℝ≥0, ∀ {f : E n → ℝ}, IsTest univ f →
    eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume ≤ C * eLpNorm (∇ f) (ENNReal.ofReal p) volume := by
  rcases p1.eq_or_lt with rfl | p1
  · refine ⟨(oneConst n (pointConst n 1)).toNNReal, fun hf => ?_⟩
    rw [ENNReal.coe_toNNReal (oneConst_ne_top pn (pointConst_ne_top le_rfl pn)), mul_one, ENNReal.ofReal_one]
    exact test_one pn pointConst_ne_zero (pointConst_ne_top le_rfl pn)
      (fun g tg => by simpa only [ENNReal.ofReal_one] using pointwise le_rfl pn tg) hf
  · refine ⟨(const n p).toNNReal, fun hf => ?_⟩
    rw [ENNReal.coe_toNNReal (const_ne_top p1 pn)]
    exact test_gt p1 pn hf

/-! ### Step 6: all functions -/

/-- Test functions are dense. A subsequence converges almost everywhere, and Fatou's lemma gives
the inequality for the limit. -/
lemma extend {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {C : ℝ≥0}
    (hC : ∀ {f : E n → ℝ}, IsTest univ f → eLpNorm f (ENNReal.ofReal (n * p / (n - p))) volume ≤
      C * eLpNorm (∇ f) (ENNReal.ofReal p) volume)
    {f : E n → ℝ} {g : E n → E n} (h : HasGrad univ (ENNReal.ofReal p) f g) :
    MemLp f (ENNReal.ofReal (n * p / (n - p))) volume ∧
      eLpNorm f (ENNReal.ofReal (n * p / (n - p))) (volume : Measure (E n)) ≤
        C * eLpNorm g (ENNReal.ofReal p) volume := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal p1⟩
  have hf : MemLp f (ENNReal.ofReal p) volume := by simpa using h.fun_mem
  have hg : MemLp g (ENNReal.ofReal p) volume := by simpa using h.grad_mem
  obtain ⟨φ, tφ, l⟩ := (Weak.dense (by simp) h).limit
  have l1 : Tendsto (fun j => eLpNorm (φ j - f) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    simpa using l.fst
  have l2 : Tendsto (fun j => eLpNorm (∇ (φ j) - g) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    simpa using l.snd
  -- a subsequence converges almost everywhere
  obtain ⟨s, hs, ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm 
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) l1).exists_seq_tendsto_ae
  have lim : Tendsto (fun j => C * (eLpNorm (∇ (φ (s j)) - g) (ENNReal.ofReal p) volume +
      eLpNorm g (ENNReal.ofReal p) volume)) atTop (𝓝 (C * eLpNorm g (ENNReal.ofReal p) volume)) := by
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ((l2.comp hs.tendsto_atTop).add_const
      (eLpNorm g (ENNReal.ofReal p) volume)) (.inr (ENNReal.coe_ne_top))
    simpa [Function.comp_def] using this
  have bound : eLpNorm f (ENNReal.ofReal (n * p / (n - p))) (volume : Measure (E n)) ≤
      C * eLpNorm g (ENNReal.ofReal p) volume := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun j => (tφ (s j)).smooth.continuous.aestronglyMeasurable) f
      hf.aestronglyMeasurable ae).trans ?_
    rw [← lim.liminf_eq]
    refine liminf_le_liminf (.of_forall fun j => (hC (tφ (s j))).trans ?_)
    gcongr
    calc _ = eLpNorm ((∇ (φ (s j)) - g) + g) (ENNReal.ofReal p) volume := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le Fact.out
  have q0 : ENNReal.ofReal (n * p / (n - p)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (by nlinarith) (by linarith)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero q0).mpr <| bound.trans_lt (ENNReal.mul_lt_top (ENNReal.coe_ne_top).lt_top hg.eLpNorm_lt_top), bound⟩

/-! ### Step 7: no other exponent is possible -/

/-- If a power `t^e` is bounded for all `t > 0`, then its exponent is `0`. -/
lemma exponent_zero {e D : ℝ} (h : ∀ t : ℝ, 0 < t → t ^ e ≤ D) : e = 0 := by
  by_contra e0
  have a := h (Real.exp (D / e)) (Real.exp_pos _)
  rw [← Real.exp_mul, div_mul_cancel₀ _ e0] at a
  linarith [Real.add_one_le_exp D]

/-- The norms of `f_t(x) = f(tx)` and of its gradient. -/
lemma dilate {f : E n → ℝ} (hf : IsTest univ f) {t : ℝ} (ht : 0 < t) (p q : ℝ≥0∞) :
    IsTest univ (fun x => f (t • x)) ∧
    eLpNorm (fun x => f (t • x)) q volume = ENNReal.ofReal (t ^ (-(n / q.toReal))) * eLpNorm f q volume ∧
    eLpNorm (∇ fun x => f (t • x)) p volume =
      ENNReal.ofReal (t ^ (1 - n / p.toReal)) * eLpNorm (∇ f) p volume := by
  refine ⟨⟨hf.smooth.comp (contDiff_const_smul t), hf.compact.comp_smul ht.ne', subset_univ _⟩, ?_, ?_⟩
  · simpa using Shared.eLpNorm_rescale hf.smooth.continuous ht 0 q
  · have g : (∇ fun x => f (t • x)) = t • fun x => ∇ f (t • (x - 0)) := by
      ext1 x
      simpa using Shared.grad_rescale (hf.smooth.differentiable (by simp)) 1 t 0 x
    rw [g, eLpNorm_const_smul, Shared.eLpNorm_rescale (continuous_grad (hf.smooth.of_le (by simp))) ht 0 p,
      ← mul_assoc, Real.eNorm_of_nonneg ht.le, ← ENNReal.ofReal_mul ht.le, sub_eq_add_neg,
      Real.rpow_add ht, Real.rpow_one]

/-- Step 7. Compare the inequality for `f(tx)` with all `t > 0`. -/
lemma only {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) {q : ℝ≥0∞} (hq : q ≠ 0) {C : ℝ≥0}
    (hC : ∀ f : E n → ℝ, IsTest univ f →
      eLpNorm f q volume ≤ C * eLpNorm (∇ f) (ENNReal.ofReal p) volume) :
    q = ENNReal.ofReal (n * p / (n - p)) := by
  have p0 : 0 < p := by linarith
  have d0 : (0 : ℝ) < n - p := by linarith
  -- a test function that is not `0`
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  have tb : IsTest univ b := ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have A0 : eLpNorm b q volume ≠ 0 := by
    rw [Ne, eLpNorm_eq_zero_iff hq]
    intro ae
    have h : (b : E n → ℝ) = 0 := (b.continuous.ae_eq_iff_eq volume continuous_zero).mp ae
    have one : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [h] at one
  have At : eLpNorm b q volume ≠ ∞ := (tb.memLp volume).eLpNorm_ne_top
  have Bt : eLpNorm (∇ b) (ENNReal.ofReal p) volume ≠ ∞ := (tb.grad_memLp volume).eLpNorm_ne_top
  have bounded (t : ℝ) (ht : 0 < t) : t ^ (-(n / q.toReal) - 1 + n / p) ≤
      (C * eLpNorm (∇ b) (ENNReal.ofReal p) volume / eLpNorm b q volume).toReal := by
    obtain ⟨tt, k1, k2⟩ := dilate tb ht (ENNReal.ofReal p) q
    have k := hC _ tt
    rw [k1, k2, ENNReal.toReal_ofReal p0.le, mul_left_comm] at k
    have k' := ENNReal.toReal_mono (by finiteness) k
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at k'
    rw [ENNReal.toReal_div, le_div_iff₀ (ENNReal.toReal_pos A0 At),
      show -(n / q.toReal) - 1 + n / p = -(n / q.toReal) - (1 - n / p) by ring, Real.rpow_sub ht,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (t ^ (1 - n / p))]
    exact k'
  have e := exponent_zero bounded
  have e' : (n : ℝ) / q.toReal = (n - p) / p := by rw [sub_div, div_self p0.ne']; linarith
  have q0 : q.toReal ≠ 0 := by
    intro z
    rw [z, div_zero] at e'
    exact (div_pos d0 p0).ne e'
  rw [← ENNReal.ofReal_toReal (fun h : q = ∞ => q0 (by simp [h])), eq_comm]
  congr 1
  rw [div_eq_div_iff q0 p0.ne'] at e'
  rw [div_eq_iff d0.ne']
  linarith

/-- ana.sobolev.sobolev.proof-by-potentials. For `1 ≤ p < n` and `p* = np/(n-p)` there is a constant
that depends only on `n` and `p` with `‖f‖_{p*} ≤ C‖∇f‖_p` for all `f` in `W^{1,p}(ℝⁿ)`, and `p*`
is the only exponent for which there is such a constant. -/
theorem potentials {p : ℝ} (p1 : 1 ≤ p) (pn : p < n) :
    (∃ C : ℝ≥0, ∀ f g, HasGrad univ (ENNReal.ofReal p) f g →
      MemLp f (ENNReal.ofReal (n * p / (n - p))) volume ∧
      eLpNorm f (ENNReal.ofReal (n * p / (n - p))) (volume : Measure (E n)) ≤
        C * eLpNorm g (ENNReal.ofReal p) volume) ∧
    ∀ q : ℝ≥0∞, q ≠ 0 → (∃ C : ℝ≥0, ∀ f g, HasGrad univ (ENNReal.ofReal p) f g →
      eLpNorm f q (volume : Measure (E n)) ≤ C * eLpNorm g (ENNReal.ofReal p) volume) →
      q = ENNReal.ofReal (n * p / (n - p)) := by
  obtain ⟨C, hC⟩ := test p1 pn
  exact ⟨⟨C, fun _ _ h => extend p1 pn hC h⟩,
    fun _ hq ⟨_, hD⟩ => only p1 pn hq fun _ tf => hD _ _ tf.hasGrad⟩

end Arche.Lessons.SobolevSpaces.SobolevPotentials
