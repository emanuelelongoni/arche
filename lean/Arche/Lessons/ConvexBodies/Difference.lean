import Arche.Lessons.GammaFunction.Beta
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

namespace Arche.Lessons.ConvexBodies.Difference
open MeasureTheory Set Pointwise
open scoped ENNReal

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The set of differences is compact. -/
lemma compact_diff (hc : IsCompact K) : IsCompact (K - K) := by
  rw [sub_eq_add_neg]; exact hc.add hc.neg

/-- Step 1. The inequality of Prékopa and Leindler for the indicators of `K`, `-K` and `D/2`. -/
lemma half (hc : IsCompact K) : volume K ≤ volume ((1/2 : ℝ) • (K - K)) := by
  have hD : IsCompact ((1/2 : ℝ) • (K - K)) := (compact_diff hc).smul _
  have h := TauCeti.hasPrekopaLeindler_volume (E n) (θ := 1/2) (by norm_num) (by norm_num)
    (f := K.indicator 1) (g := (-K).indicator 1) (h := ((1/2 : ℝ) • (K - K)).indicator 1)
    (measurable_one.indicator hc.measurableSet) (measurable_one.indicator hc.neg.measurableSet)
    (measurable_one.indicator hD.measurableSet) (by
      intro x y
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ -K
        · have m : (1 - 1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ (1/2 : ℝ) • (K - K) := by
            refine ⟨x - -y, sub_mem_sub hx hy, ?_⟩
            dsimp only
            rw [sub_neg_eq_add, smul_add]; norm_num
          rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem m]
          simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
        exact zero_le)
  rw [lintegral_indicator_one hc.measurableSet, lintegral_indicator_one hc.neg.measurableSet,
    lintegral_indicator_one hD.measurableSet, Measure.measure_neg,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  exact h

/-- Step 1. The lower bound. -/
lemma lowerBound (hc : IsCompact K) : 2 ^ n * volume.real K ≤ volume.real (K - K) := by
  have h := half hc
  rw [Measure.addHaar_smul_of_nonneg _ (by norm_num), finrank_euclideanSpace_fin] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (compact_diff hc).measure_lt_top.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_div, inv_pow] at h'
  rwa [measureReal_def, measureReal_def, ← le_inv_mul_iff₀ (by positivity)]

/-- The common part of `K` and `x + K`. -/
def common (K : Set (E n)) (x : E n) : Set (E n) := K ∩ {y | y - x ∈ K}

lemma common_eq (x : E n) : common K x = K ∩ (x +ᵥ K) := by
  ext y
  simp [common, mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]

/-- Step 2. The common part of `K` and a shifted copy contains `(1-r)K + ra`. -/
lemma shifted (hK : Convex ℝ K) {z : E n} (hz : z ∈ K - K) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ENNReal.ofReal ((1 - r) ^ n) * volume K ≤ volume (common K (r • z)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have sub : (r • a) +ᵥ ((1 - r) • K) ⊆ common K (r • (a - b)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only [vadd_eq_add]
    constructor
    · rw [add_comm]
      exact hK hx ha (sub_nonneg.mpr h1) h0 (by ring)
    · have e : r • a + (1 - r) • x - r • (a - b) = (1 - r) • x + r • b := by
        rw [smul_sub]; abel
      rw [mem_ofPred_eq, e]
      exact hK hx hb (sub_nonneg.mpr h1) h0 (by ring)
  have := measure_mono (μ := volume) sub
  rwa [measure_vadd, Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr h1),
    finrank_euclideanSpace_fin] at this

/-- The pairs `(x, y)` with `y` in the common part. -/
lemma measurable_pairs (hc : IsCompact K) :
    MeasurableSet {p : E n × E n | p.2 ∈ common K p.1} :=
  (measurable_snd hc.measurableSet).inter
    ((measurable_snd.sub measurable_fst) hc.measurableSet)

/-- Step 3. Fubini's theorem for the volume of the common part. -/
lemma total (hc : IsCompact K) :
    ∫⁻ x, volume (common K x) = volume K * volume K := by
  have h1 := Measure.prod_apply (μ := volume) (ν := volume) (measurable_pairs hc)
  have h2 := Measure.prod_apply_symm (μ := volume) (ν := volume) (measurable_pairs hc)
  have e (y : E n) : volume ((fun x => (x, y)) ⁻¹' {p : E n × E n | p.2 ∈ common K p.1}) =
      K.indicator (fun _ => volume K) y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, ← (Measure.measurePreserving_sub_left volume y).measure_preimage hc.measurableSet.nullMeasurableSet]
      congr 1
      ext x
      simp [common, hy]
    · rw [indicator_of_notMem hy]
      simp [common, hy]
  simp only [e] at h2
  rw [lintegral_indicator_const hc.measurableSet] at h2
  exact h1.symm.trans h2

/-- Step 3. The last integral, by the substitution `s = u ^ n`. -/
lemma lastIntegral (hn : 1 ≤ n) :
    ∫ s in (0:ℝ)..1, (1 - s ^ (1 / (n:ℝ))) ^ n = (((2 * n).choose n : ℕ) : ℝ)⁻¹ := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have cg : Continuous fun s : ℝ => (1 - s ^ (1 / (n:ℝ))) ^ n :=
    (continuous_const.sub (Real.continuous_rpow_const (by positivity))).pow n
  have s := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := fun u : ℝ => u ^ n) (f' := fun u => n * u ^ (n - 1))
    (g := fun s : ℝ => (1 - s ^ (1 / (n:ℝ))) ^ n)
    (fun u _ => hasDerivAt_pow n u) (by fun_prop) cg.continuousOn
  rw [zero_pow (by omega), one_pow] at s
  rw [← s]
  have b := GammaFunction.Beta.doubleIntegral n0 (show (0:ℝ) < n + 1 by positivity)
  have c : ∫ u in (0:ℝ)..1, ((fun s : ℝ => (1 - s ^ (1 / (n:ℝ))) ^ n) ∘ fun u => u ^ n) u *
      (n * u ^ (n - 1)) = n * ∫ u in (0:ℝ)..1, u ^ ((n:ℝ) - 1) * (1 - u) ^ ((n:ℝ) + 1 - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast_mul hu.1, mul_one_div_cancel n0.ne', Real.rpow_one,
      add_sub_cancel_right, Real.rpow_natCast, ← Nat.cast_pred hn, Real.rpow_natCast]
    ring
  rw [c, b]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have g : ((m + 1 : ℕ) : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) = ((2 * (m + 1) : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [g, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have ch := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at ch
  rw [← ch]
  have : (0:ℝ) < (2 * (m + 1)).choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have f1 : (0:ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- Step 3. The upper bound. -/
lemma upperBound (hn : 1 ≤ n) (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) :
    volume.real (K - K) ≤ (2 * n).choose n * volume.real K := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pos : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hi).ne'
  have fin : volume K ≠ ⊤ := hc.measure_lt_top.ne
  have finc (x) : volume (common K x) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hc.measure_lt_top).ne
  -- the quotient `g / V`
  let G : E n → ℝ := fun x => (volume (common K x) / volume K).toReal
  have ofG (x) : ENNReal.ofReal (G x) = volume (common K x) / volume K :=
    ENNReal.ofReal_toReal (ENNReal.div_ne_top (finc x) pos)
  have mG : Measurable G :=
    ((measurable_measure_prodMk_left (measurable_pairs hc)).div_const _).ennreal_toReal
  have layers := lintegral_eq_lintegral_meas_le (volume : Measure (E n))
    (f := G) (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) mG.aemeasurable
  simp only [ofG, div_eq_mul_inv] at layers
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr pos), total hc, mul_assoc,
    ENNReal.mul_inv_cancel pos fin, mul_one] at layers
  -- the level sets contain multiples of `D`
  have level (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      ENNReal.ofReal ((1 - s ^ (1 / (n:ℝ))) ^ n) * volume (K - K) ≤ volume {x | s ≤ G x} := by
    have r0 : 0 ≤ s ^ (1 / (n:ℝ)) := Real.rpow_nonneg hs.1.le _
    have r1 : s ^ (1 / (n:ℝ)) ≤ 1 := Real.rpow_le_one hs.1.le hs.2 (by positivity)
    have h := Measure.addHaar_smul_of_nonneg (volume : Measure (E n))
      (sub_nonneg.mpr r1) (K - K)
    rw [finrank_euclideanSpace_fin] at h
    rw [← h]
    apply measure_mono
    rintro _ ⟨z, hz, rfl⟩
    have q := shifted hK hz (sub_nonneg.mpr r1) (sub_le_self 1 r0)
    rw [sub_sub_cancel, ← Real.rpow_mul_natCast hs.1.le, one_div_mul_cancel n0.ne',
      Real.rpow_one] at q
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top (finc _) pos)).mp
      ((ENNReal.le_div_iff_mul_le (Or.inl pos) (Or.inl fin)).mpr q)
  have cg : Continuous fun s : ℝ => (1 - s ^ (1 / (n:ℝ))) ^ n :=
    (continuous_const.sub (Real.continuous_rpow_const (by positivity))).pow n
  have main : ENNReal.ofReal (((2 * n).choose n : ℕ) : ℝ)⁻¹ * volume (K - K) ≤ volume K := by
    rw [layers, ← lastIntegral hn, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal (cg.integrableOn_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => pow_nonneg
          (sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2 (by positivity))) _),
      ← lintegral_mul_const _ (by fun_prop)]
    exact (setLIntegral_mono' measurableSet_Ioc level).trans
      (lintegral_mono_set Ioc_subset_Ioi_self)
  have b0 : (0:ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have r := ENNReal.toReal_mono fin main
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at r
  rwa [inv_mul_le_iff₀ b0] at r

/-- For a symmetric body the set of differences is `2K`. -/
lemma symmetric (hK : Convex ℝ K) (hs : K = -K) : K - K = (2:ℝ) • K := by
  rw [sub_eq_add_neg, show K + -K = K + K from congrArg (K + ·) hs.symm, ← one_add_one_eq_two (R := ℝ), hK.add_smul zero_le_one zero_le_one, one_smul]

/-- geo.convex-bodies.difference.proof. The volume of the set of differences of a convex body. -/
theorem difference (n : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) :
    (2 ^ n * volume.real K ≤ volume.real {z | ∃ x ∈ K, ∃ y ∈ K, x - y = z} ∧
      volume.real {z | ∃ x ∈ K, ∃ y ∈ K, x - y = z} ≤ (2 * n).choose n * volume.real K) ∧
    (K = -K → {z | ∃ x ∈ K, ∃ y ∈ K, x - y = z} = (2:ℝ) • K ∧
      2 ^ n * volume.real K = volume.real {z | ∃ x ∈ K, ∃ y ∈ K, x - y = z}) := by
  change (_ ≤ volume.real (K - K) ∧ volume.real (K - K) ≤ _) ∧
    (_ → K - K = _ ∧ _ = volume.real (K - K))
  refine ⟨⟨lowerBound hc, upperBound hn hc hK hi⟩, fun hs => ⟨symmetric hK hs, ?_⟩⟩
  rw [symmetric hK hs, measureReal_def, measureReal_def,
    Measure.addHaar_smul_of_nonneg _ zero_le_two, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

end Arche.Lessons.ConvexBodies.Difference
