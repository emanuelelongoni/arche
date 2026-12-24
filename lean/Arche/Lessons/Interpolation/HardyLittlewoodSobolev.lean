import Arche.Lessons.Interpolation.SharedB
import TauCeti.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory Measure Filter Set Metric
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.HardyLittlewoodSobolev
open SharedB

variable {n : ℕ} {α : ℝ}

/-- The volume of the unit ball. -/
def unit (n : ℕ) : ℝ := (volume (ball (0 : Space n) 1)).toReal

lemma unit_pos (n : ℕ) : 0 < unit n := ENNReal.toReal_pos (ball_pos 0 one_pos) (ball_top 0 1)

lemma ball_volume (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = .ofReal (r ^ n * unit n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), unit, ENNReal.ofReal_toReal (ball_top 0 1)]

/-- Step 1, the near points: a sum over the shells between the radii `2⁻ᵏ⁻¹ r` and `2⁻ᵏ r`. -/
lemma near (h0 : 0 < α) (hn : α < n) (u : Space n → ℝ≥0∞) (x : Space n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
      .ofReal (2 ^ (n - α) * unit n / (1 - 2 ^ (-α))) * (.ofReal (r ^ α) * maxi u x) := by
  let ρ := fun k : ℕ => (2 : ℝ)⁻¹ ^ k * r
  have ρ0 (k : ℕ) : 0 < ρ k := by positivity
  have half (k : ℕ) : ρ (k + 1) = ρ k / 2 := by simp only [ρ, pow_succ]; ring
  let A := fun k => {y : Space n | ρ (k + 1) ≤ ‖x - y‖ ∧ ‖x - y‖ < ρ k}
  have mA (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
  have zero_ae : ∀ᵐ y : Space n, y ≠ x := by
    have : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast h0.trans hn⟩⟩
    exact compl_mem_ae_iff.mpr (measure_singleton x)
  have cover : ball x r ≤ᵐ[volume] ⋃ k, A k := by
    filter_upwards [zero_ae] with y hy h
    have d0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have dr : ‖x - y‖ < r := by rw [← dist_eq_norm, dist_comm]; exact h
    have ex : ∃ k, ρ (k + 1) ≤ ‖x - y‖ := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos d0 hr) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have : ρ k < ‖x - y‖ := (lt_div_iff₀ hr).mp hk
      exact ⟨k, by rw [half]; linarith [ρ0 k]⟩
    classical
    refine mem_iUnion.mpr ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases hk : Nat.find ex with _ | k
    · simpa [ρ] using dr
    · exact not_le.mp (Nat.find_min ex (by omega : k < Nat.find ex))
  have shell (k : ℕ) : ∫⁻ y in A k, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
      .ofReal (2 ^ (n - α) * unit n * r ^ α * (2 ^ (-α)) ^ k) * maxi u x := by
    calc _ ≤ ∫⁻ y in A k, .ofReal (ρ (k + 1) ^ (α - n)) * u y := by
          refine setLIntegral_mono' (mA k) fun y hy => ?_
          rw [mul_comm]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos (ρ0 _) hy.1 (by linarith))) _
      _ ≤ .ofReal (ρ (k + 1) ^ (α - n)) * ∫⁻ y in ball x (ρ k), u y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        intro y hy
        rw [mem_ball, dist_comm, dist_eq_norm]; exact hy.2
      _ ≤ .ofReal (ρ (k + 1) ^ (α - n)) * (.ofReal (ρ k ^ n * unit n) * maxi u x) := by
        gcongr
        rw [← ball_volume x (ρ0 k)]; exact ball_le u x (ρ0 k)
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (ρ0 _).le _)]
        congr 2
        rw [half, Real.div_rpow (ρ0 k).le zero_le_two]
        have e1 : ρ k ^ (α - n) * ρ k ^ n = ρ k ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (ρ0 k)]; congr 1; ring
        have e2 : ρ k ^ α = (2 ^ (-α)) ^ k * r ^ α := by
          simp only [ρ]
          rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast, ← Real.rpow_mul (by simp),
            mul_comm (k : ℝ), Real.rpow_mul (by simp), Real.rpow_natCast,
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have e3 : (2 : ℝ) ^ ((n : ℝ) - α) = (2 ^ (α - n))⁻¹ := by
          rw [← Real.rpow_neg zero_le_two]; congr 1; ring
        rw [e3]
        calc _ = (2 ^ (α - n))⁻¹ * unit n * (ρ k ^ (α - n) * ρ k ^ n) := by ring
          _ = _ := by rw [e1, e2]; ring
  have q1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc _ ≤ ∫⁻ y in ⋃ k, A k, u y * .ofReal (‖x - y‖ ^ (α - n)) := lintegral_mono_set' cover
    _ ≤ ∑' k, ∫⁻ y in A k, u y * .ofReal (‖x - y‖ ^ (α - n)) := lintegral_iUnion_le _ _
    _ ≤ ∑' k, .ofReal (2 ^ (n - α) * unit n * r ^ α * (2 ^ (-α)) ^ k) * maxi u x :=
      tsum_le_tsum shell
    _ = _ := by
      have v0 := unit_pos n
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one (by positivity) q1).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) q1, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith))]
      congr 2; ring

/-- The integral of a power of the distance far from the origin, in polar coordinates. -/
lemma tail (hn : 0 < n) {s : ℝ} (hs : (n : ℝ) < s) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : Space n, (if r ≤ ‖y‖ then .ofReal (‖y‖ ^ (-s)) else 0) =
      .ofReal (n * unit n / (s - n) * r ^ (n - s)) := by
  have m : Measurable fun t : ℝ => if r ≤ t then ENNReal.ofReal (t ^ (-s)) else 0 :=
    Measurable.ite measurableSet_Ici (measurable_id.pow_const _).ennreal_ofReal measurable_const
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have radial : ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ (n - 1)) *
      (if r ≤ t then ENNReal.ofReal (t ^ (-s)) else 0) = .ofReal (r ^ (n - s) / (s - n)) := by
    calc _ = ∫⁻ t in Ioi (0 : ℝ), (Ici r).indicator (fun t => .ofReal (t ^ (n - 1 - s))) t := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have t0 : 0 < t := ht
          by_cases h : r ≤ t
          · rw [indicator_of_mem (mem_Ici.mpr h), ite_eq_left h,
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add t0,
              Nat.cast_pred hn]
            congr 2
          · rw [indicator_of_notMem (by simpa using h), ite_eq_right h, mul_zero]
      _ = ∫⁻ t in Ioi r, .ofReal (t ^ (n - 1 - s)) := by
        rw [lintegral_indicator measurableSet_Ici, restrict_restrict measurableSet_Ici,
          inter_eq_left.mpr fun t ht => hr.trans_le ht, setLIntegral_congr Ioi_ae_eq_Ici]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by linarith) hr)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hr.trans ht).le _),
          integral_Ioi_rpow_of_lt (by linarith) hr]
        congr 1
        rw [show (n : ℝ) - 1 - s + 1 = -(s - n) by ring, neg_div_neg_eq, neg_sub]
  rw [TauCeti.lintegral_fun_norm_addHaar (E := Space n) (μ := volume) m, finrank_euclideanSpace_fin,
    radial, ← ENNReal.ofReal_toReal (ball_top (0 : Space n) 1), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [unit]; ring

/-- Step 1, the far points for `p = 1`. -/
lemma far_one (hn : α < n) (u : Space n → ℝ≥0∞) (x : Space n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in (ball x r)ᶜ, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
      .ofReal (r ^ (α - n)) * ∫⁻ y, u y := by
  calc _ ≤ ∫⁻ y in (ball x r)ᶜ, .ofReal (r ^ (α - n)) * u y := by
        refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
        have : r ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm]; exact not_lt.mp hy
        rw [mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hr this (by linarith))) _
    _ ≤ ∫⁻ y, .ofReal (r ^ (α - n)) * u y := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Step 1, the far points for `p > 1`, by Hölder's inequality. -/
lemma far_more (h0 : 0 < α) (hn : α < n) {p p' : ℝ} (hp : p.HolderConjugate p') (hpn : p < n / α)
    {u : Space n → ℝ≥0∞} (hu : AEMeasurable u volume) (x : Space n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in (ball x r)ᶜ, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
      .ofReal ((n * unit n / ((n - α) * p' - n)) ^ (1 / p')) *
        (.ofReal (r ^ (α - n / p)) * (∫⁻ y, u y ^ p) ^ (1 / p)) := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have p0 := hp.pos
  have q0 := hp.symm.pos
  have cj : 1 / p + 1 / p' = 1 := by simpa using hp.inv_add_inv_eq_one
  have ap : α * p < n := by rwa [lt_div_iff₀ h0, mul_comm] at hpn
  have big : (n : ℝ) < (n - α) * p' := by
    have e : p + p' = p * p' := by field_simp at cj; linarith
    have : 0 < (n - α * p) * p' := mul_pos (by linarith) q0
    have k : ((n - α) * p' - n) * p = (n - α * p) * p' := by
      linear_combination (-n : ℝ) * e
    have : 0 < ((n - α) * p' - n) * p := by rw [k]; exact this
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p0.le]
  let v := fun y : Space n => (if r ≤ ‖x - y‖ then ENNReal.ofReal (‖x - y‖ ^ (α - n)) else 0)
  have mv : Measurable v :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm)
      ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal measurable_const
  have power (y : Space n) : v y ^ p' =
      (fun z : Space n => if r ≤ ‖z‖ then ENNReal.ofReal (‖z‖ ^ (-((n - α) * p'))) else 0)
        (x - y) := by
    simp only [v]
    split_ifs with h
    · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) q0.le, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    · exact ENNReal.zero_rpow_of_pos q0
  have norm : ∫⁻ y, v y ^ p' = .ofReal (n * unit n / ((n - α) * p' - n) *
      r ^ (n - (n - α) * p')) := by
    simp only [power]
    rw [lintegral_sub_left_eq_self (fun z : Space n => if r ≤ ‖z‖ then
      ENNReal.ofReal (‖z‖ ^ (-((n - α) * p'))) else 0) x]
    exact tail (by exact_mod_cast n0) big hr
  have c0 : 0 ≤ n * unit n / ((n - α) * p' - n) :=
    div_nonneg (mul_nonneg n0.le (unit_pos n).le) (by linarith)
  calc _ = ∫⁻ y in (ball x r)ᶜ, u y * v y := by
        refine setLIntegral_congr_fun measurableSet_ball.compl fun y hy => ?_
        have : r ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm]; exact not_lt.mp hy
        simp only [v, ite_eq_left this]
    _ ≤ ∫⁻ y, u y * v y := setLIntegral_le_lintegral _ _
    _ ≤ (∫⁻ y, u y ^ p) ^ (1 / p) * (∫⁻ y, v y ^ p') ^ (1 / p') :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ hp hu mv.aemeasurable
    _ = _ := by
      rw [norm, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg c0 (by positivity)) (by positivity),
        Real.mul_rpow c0 (by positivity), ← Real.rpow_mul hr.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg c0 _),
        show (n - (n - α) * p') * (1 / p') = α - n / p by
          have : 1 / p = 1 - 1 / p' := by linarith
          rw [div_eq_mul_one_div (n : ℝ) p, this]; field_simp; ring]
      ring

/-- Step 1. Both parts together, with one constant that does not depend on the function. -/
lemma parts (h0 : 0 < α) (hn : α < n) {p : ℝ} (hp : 1 ≤ p) (hpn : p < n / α) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Space n → ℝ≥0∞, AEMeasurable u volume → ∀ (x : Space n) (r : ℝ), 0 < r →
      ∫⁻ y, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤ .ofReal c *
        (.ofReal (r ^ α) * maxi u x + .ofReal (r ^ (α - n / p)) * (∫⁻ y, u y ^ p) ^ (1 / p)) := by
  have v0 := unit_pos n
  have q1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set c₁ := (2 : ℝ) ^ (n - α) * unit n / (1 - 2 ^ (-α)) with hc
  have c₁0 : 0 < c₁ := div_pos (by positivity) (by linarith)
  obtain ⟨c₂, hf⟩ : ∃ c₂ : ℝ, ∀ u : Space n → ℝ≥0∞, AEMeasurable u volume →
      ∀ (x : Space n) (r : ℝ), 0 < r → ∫⁻ y in (ball x r)ᶜ, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
        .ofReal c₂ * (.ofReal (r ^ (α - n / p)) * (∫⁻ y, u y ^ p) ^ (1 / p)) := by
    rcases hp.eq_or_lt with rfl | lt
    · refine ⟨1, fun u _ x r hr => ?_⟩
      simpa using far_one hn u x hr
    · exact ⟨_, fun u hu x r hr => far_more h0 hn (Real.HolderConjugate.conjExponent lt) hpn hu x hr⟩
  refine ⟨max c₁ c₂, lt_max_of_lt_left c₁0, fun u hu x r hr => ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := r)), mul_add]
  refine add_le_add ((near h0 hn u x hr).trans ?_) ((hf u hu x r hr).trans ?_)
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- Step 2. The best radius. -/
lemma best (h0 : 0 < α) (hn : α < n) {p q : ℝ} (hp : 1 ≤ p) (hpn : p < n / α)
    (hq : 1 / q = 1 / p - α / n) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Space n → ℝ≥0∞, AEMeasurable u volume → ∀ N : ℝ, 0 < N →
      (∫⁻ y, u y ^ p) ^ (1 / p) = .ofReal N → ∀ x : Space n, maxi u x ≠ 0 → maxi u x ≠ ∞ →
      ∫⁻ y, u y * .ofReal (‖x - y‖ ^ (α - n)) ≤
        .ofReal (c * N ^ (1 - p / q)) * maxi u x ^ (p / q) := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have p0 : 0 < p := by linarith
  have pq : p / q = 1 - α * p / n := by
    rw [div_eq_mul_one_div, hq]; field_simp
  obtain ⟨c, c0, hc⟩ := parts h0 hn hp hpn
  refine ⟨2 * c, by positivity, fun u hu N hN norm x m0 mt => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, maxi u x = .ofReal m := ⟨_, (ENNReal.ofReal_toReal mt).symm⟩
  have mp : 0 < m := by rw [hm] at m0; exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr m0)
  have t0 : 0 < N / m := by positivity
  have := hc u hu x ((N / m) ^ (p / n)) (by positivity)
  refine this.trans_eq ?_
  rw [norm, hm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul c0.le,
    ENNReal.ofReal_rpow_of_pos mp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_mul t0.le, ← Real.rpow_mul t0.le, pq,
    show p / n * (α - n / p) = p / n * α - 1 by field_simp, Real.rpow_sub_one t0.ne',
    show 1 - (1 - α * p / n) = p / n * α by ring, show 1 - α * p / n = 1 - p / n * α by ring,
    Real.rpow_sub mp, Real.rpow_one, Real.div_rpow hN.le mp.le]
  field_simp
  ring

/-- The norm of a function in `L ^ p` as an integral. -/
lemma norm_eq {p : ℝ} (p0 : 0 < p) {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (.ofReal p) volume = (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr p0).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal p0.le]

lemma maxi_congr {u v : Space n → ℝ≥0∞} (h : u =ᵐ[volume] v) : maxi u = maxi v := by
  ext x
  simp only [maxi]
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  rw [lintegral_congr_ae (ae_restrict_of_ae h)]

/-- The strong bound of the maximal function for functions that are measurable up to a null set. -/
lemma maxi_bound_ae {p : ℝ} (hp : 1 < p) {u : Space n → ℝ≥0∞} (hu : AEMeasurable u volume) :
    ∫⁻ x, maxi u x ^ p ≤ .ofReal (3 ^ n * 2 ^ p * p / (p - 1)) * ∫⁻ x, u x ^ p := by
  obtain ⟨v, mv, e⟩ := hu
  have e' : (fun x => u x ^ p) =ᵐ[volume] fun x => v x ^ p := e.mono fun x hx => by
    simp only [hx]
  rw [maxi_congr e, lintegral_congr_ae e']
  exact maxi_strong hp mv

lemma maxi_ne_zero {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    (hz : ¬ f =ᵐ[volume] 0) (x : Space n) : maxi (fun y => ‖f y‖ₑ) x ≠ 0 := by
  obtain ⟨v, mv, e⟩ := hf.eNorm
  rw [maxi_congr e]
  refine (maxi_pos mv (fun h => hz ?_) x).ne'
  filter_upwards [e, h] with y h1 h2
  rw [h2] at h1; simpa using h1

/-- For a function that is zero almost everywhere the potential vanishes. -/
lemma size_zero {f : Space n → ℂ} (h : f =ᵐ[volume] 0) (x : Space n) : size α f x = 0 := by
  rw [size, lintegral_congr_ae (h.mono fun y hy => by simp [hy] :
    (fun y => ‖f y‖ₑ * .ofReal (‖x - y‖ ^ (α - n))) =ᵐ[volume] fun _ => 0), lintegral_zero]

/-- Step 3. Part (a). -/
lemma strong (h0 : 0 < α) (hn : α < n) {p q : ℝ} (hp : 1 < p) (hpn : p < n / α)
    (hq : 1 / q = 1 / p - α / n) :
    ∃ C : NNReal, ∀ f : Space n → ℂ, MemLp f (.ofReal p) volume →
      (∫⁻ x, size α f x ^ q) ^ (1 / q) ≤ C * eLpNorm f (.ofReal p) volume := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by
    rw [← one_div_pos, hq, sub_pos, div_lt_div_iff₀ n0 p0, one_mul]
    rwa [lt_div_iff₀ h0, mul_comm] at hpn
  obtain ⟨c, c0, hc⟩ := best h0 hn hp.le hpn hq
  set M := 3 ^ n * 2 ^ p * p / (p - 1) with hM
  have M0 : 0 ≤ M := div_nonneg (by positivity) (by linarith)
  refine ⟨(c * M ^ (1 / q)).toNNReal, fun f hf => ?_⟩
  have fm := hf.aestronglyMeasurable
  by_cases hz : f =ᵐ[volume] 0
  · simp only [size_zero hz, ENNReal.zero_rpow_of_pos q0, lintegral_zero]
    rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  set u := fun y => ‖f y‖ₑ with hu
  have P0 := (ENNReal.ofReal_pos.mpr p0).ne'
  obtain ⟨N, hN⟩ : ∃ N : ℝ, eLpNorm f (.ofReal p) volume = .ofReal N :=
    ⟨_, (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm⟩
  have N0 : 0 < N := by
    have : eLpNorm f (.ofReal p) volume ≠ 0 := fun e => hz ((eLpNorm_eq_zero_iff P0).mp e)
    rw [hN] at this; exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)
  have e := (norm_eq p0 fm).symm.trans hN
  have pw : ∫⁻ y, u y ^ p = .ofReal (N ^ p) := by
    have := congrArg (· ^ p) e
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos N0] at this
  have max_bound : ∫⁻ x, maxi u x ^ p ≤ .ofReal (M * N ^ p) := by
    refine (maxi_bound_ae hp fm.eNorm).trans_eq ?_
    rw [pw, ← ENNReal.ofReal_mul M0]
  have fin : ∀ᵐ x, maxi u x < ∞ := by
    filter_upwards [ae_lt_top ((maxi_measurable u).pow_const p)
      (max_bound.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos p0).mp hx
  have pos (x : Space n) : maxi u x ≠ 0 := maxi_ne_zero fm hz x
  have point : ∀ᵐ x, size α f x ^ q ≤ .ofReal ((c * N ^ (1 - p / q)) ^ q) * maxi u x ^ p := by
    filter_upwards [fin] with x hx
    refine (ENNReal.rpow_le_rpow (hc u fm.eNorm N N0 e x (pos x) hx.ne) q0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul, div_mul_cancel₀ _ q0.ne',
      ENNReal.ofReal_rpow_of_pos (by positivity)]
  calc _ ≤ (.ofReal ((c * N ^ (1 - p / q)) ^ q) * .ofReal (M * N ^ p)) ^ (1 / q) := by
        gcongr
        refine (lintegral_mono_ae point).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
      rw [hN, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel q0.ne', Real.rpow_one, Real.mul_rpow M0 (by positivity),
        ← Real.rpow_mul N0.le, mul_one_div, Real.rpow_sub N0, Real.rpow_one]
      field_simp

/-- Step 4. Part (b): convergence and the weak bound. -/
lemma weak (h0 : 0 < α) (hn : α < n) :
    ∃ C : NNReal, ∀ f : Space n → ℂ, Integrable f →
      (∀ᵐ x, size α f x < ∞) ∧ ∀ t : ℝ, 0 < t → volume {x | .ofReal t < size α f x} ≤
        (C * eLpNorm f 1 volume / .ofReal t) ^ (n / (n - α)) := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have d0 : 0 < n - α := by linarith
  set q := n / (n - α) with hqd
  have q0 : 0 < q := by positivity
  have hq : 1 / q = 1 / 1 - α / n := by rw [hqd]; field_simp
  obtain ⟨c, c0, hc⟩ := best (q := q) h0 hn le_rfl ((one_lt_div h0).mpr hn) hq
  refine ⟨(c * (3 ^ n) ^ (1 / q)).toNNReal, fun f hf => ?_⟩
  have fm := hf.aestronglyMeasurable
  by_cases hz : f =ᵐ[volume] 0
  · simp [size_zero hz]
  set u := fun y => ‖f y‖ₑ with hu
  have ft : eLpNorm f 1 volume < ∞ := (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top
  obtain ⟨N, hN⟩ : ∃ N : ℝ, eLpNorm f 1 volume = .ofReal N :=
    ⟨_, (ENNReal.ofReal_toReal ft.ne).symm⟩
  have N0 : 0 < N := by
    have : eLpNorm f 1 volume ≠ 0 := fun e => hz ((eLpNorm_eq_zero_iff one_ne_zero).mp e)
    rw [hN] at this; exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)
  have total : ∫⁻ y, u y = .ofReal N := by
    rw [← hN, eLpNorm_one_eq_lintegral_eNorm fm]
  have e : (∫⁻ y, u y ^ (1 : ℝ)) ^ (1 / 1 : ℝ) = .ofReal N := by simpa using total
  have level (s : ℝ) (hs : 0 < s) : volume {x | .ofReal s < maxi u x} ≤ .ofReal (3 ^ n * (N / s)) := by
    refine (maxi_weak u (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).trans_eq ?_
    rw [total, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_mul (by positivity)]
  have fin : ∀ᵐ x, maxi u x < ∞ := by
    have null : volume {x | maxi u x = ∞} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
      by_cases et : ε = ∞
      · simp [et]
      have ε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' et
      have sub : {x | maxi u x = ∞} ⊆ {x | .ofReal (3 ^ n * N / ε.toReal) < maxi u x} := by
        intro x hx
        have hx : maxi u x = ∞ := hx
        change ENNReal.ofReal _ < maxi u x
        rw [hx]; exact ENNReal.ofReal_lt_top
      refine (measure_mono sub).trans ((level _ (by positivity)).trans ?_)
      · rw [zero_add, show 3 ^ n * (N / (3 ^ n * N / ε.toReal)) = ε.toReal by field_simp,
          ENNReal.ofReal_toReal et]
    filter_upwards [compl_mem_ae_iff.mpr null] with x hx
    exact lt_top_iff_ne_top.mpr hx
  have pos (x : Space n) : maxi u x ≠ 0 := maxi_ne_zero fm hz x
  have point (x : Space n) (hx : maxi u x < ∞) :
      size α f x ≤ .ofReal (c * N ^ (1 - 1 / q)) * maxi u x ^ (1 / q) :=
    hc u fm.eNorm N N0 e x (pos x) hx.ne
  refine ⟨?_, fun t ht => ?_⟩
  · filter_upwards [fin] with x hx
    exact (point x hx).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hx.ne))
  · set b := c * N ^ (1 - 1 / q) with hb
    have b0 : 0 < b := by positivity
    have sub : {x | .ofReal t < size α f x} ≤ᵐ[volume] {x | .ofReal ((t / b) ^ q) < maxi u x} := by
      filter_upwards [fin] with x hx h
      have h' : ENNReal.ofReal t < .ofReal b * maxi u x ^ (1 / q) := lt_of_lt_of_le h (point x hx)
      change ENNReal.ofReal ((t / b) ^ q) < maxi u x
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.lt_rpow_inv_iff q0, ← one_div,
        ENNReal.ofReal_div_of_pos b0]
      exact ENNReal.div_lt_of_lt_mul' h'
    refine (measure_mono_ae sub).trans ((level _ (by positivity)).trans_eq ?_)
    rw [hN, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos ht,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    have e2 : (((3 : ℝ) ^ n) ^ (1 / q)) ^ q = 3 ^ n := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel q0.ne', Real.rpow_one]
    have e3 : (N ^ (1 - 1 / q)) ^ q = N ^ q / N := by
      rw [← Real.rpow_mul N0.le, show (1 - 1 / q) * q = q - 1 by field_simp,
        Real.rpow_sub_one N0.ne']
    rw [Real.div_rpow ht.le b0.le, hb, Real.mul_rpow c0.le (by positivity), e3,
      Real.div_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) N0.le,
      Real.mul_rpow c0.le (by positivity), e2]
    field_simp

/-- ana.interpolation.hardy-littlewood-sobolev.proof. Both parts for complex functions, with
constants chosen before the function. -/
theorem certificate {n : ℕ} {α : ℝ} (h0 : 0 < α) (hn : α < n) :
    (∀ p q : ℝ, 1 < p → p < n / α → 1 / q = 1 / p - α / n →
      ∃ C : NNReal, ∀ f : Space n → ℂ, MemLp f (.ofReal p) volume →
        (∀ᵐ x, Integrable fun y => f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)) ∧
        MemLp (potential α f) (.ofReal q) volume ∧
        eLpNorm (potential α f) (.ofReal q) volume ≤ C * eLpNorm f (.ofReal p) volume) ∧
    ∃ C : NNReal, ∀ f : Space n → ℂ, MemLp f 1 volume →
      (∀ᵐ x, Integrable fun y => f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)) ∧
      ∀ t : ℝ, 0 < t → volume {x | t < ‖potential α f x‖} ≤
        (C * eLpNorm f 1 volume / .ofReal t) ^ (n / (n - α)) := by
  constructor
  · intro p q hp hpn hq
    have n0 : (0 : ℝ) < n := h0.trans hn
    have p0 : 0 < p := by linarith
    have q0 : 0 < q := by
      rw [← one_div_pos, hq, sub_pos, div_lt_div_iff₀ n0 p0, one_mul]
      rwa [lt_div_iff₀ h0, mul_comm] at hpn
    obtain ⟨C, hC⟩ := strong h0 hn hp hpn hq
    refine ⟨C, fun f hf => ?_⟩
    have fm := hf.aestronglyMeasurable
    have key := hC f hf
    have bt : C * eLpNorm f (.ofReal p) volume < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top
    have bound : eLpNorm (potential α f) (.ofReal q) volume ≤ C * eLpNorm f (.ofReal p) volume := by
      rw [norm_eq q0 (potential_measurable fm)]
      refine le_trans ?_ key
      gcongr with x
      exact potential_le α f x
    refine ⟨?_, (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr q0).ne').mpr
      (bound.trans_lt bt), bound⟩
    have it : ∫⁻ x, size α f x ^ q < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / q)).mp (key.trans_lt bt)
    filter_upwards [ae_lt_top' ((size_measurable fm).pow_const q) it.ne] with x hx
    exact integrable_of_size fm ((ENNReal.rpow_lt_top_iff_of_pos q0).mp hx)
  · obtain ⟨C, hC⟩ := weak h0 hn
    refine ⟨C, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hC f (memLp_one_iff_integrable.mp hf)
    refine ⟨h1.mono fun x hx => integrable_of_size hf.aestronglyMeasurable hx, fun t ht => ?_⟩
    refine le_trans (measure_mono ?_) (h2 t ht)
    intro x hx
    have hx : t < ‖potential α f x‖ := hx
    refine lt_of_lt_of_le ?_ (potential_le α f x)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).mpr hx

end Arche.Lessons.Interpolation.HardyLittlewoodSobolev

