import Arche.Lessons.FourierMeans.Transform
import Arche.Lessons.Multipliers.Cubes
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Convolutions with kernels that vary slowly

All bounds are first proved for integrals with values in `[0, ∞]`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal FourierTransform ComplexConjugate

namespace Arche.Lessons.Multipliers.Kernel
noncomputable section
open FourierMeans.Transform

variable {n : ℕ} {K f : Sp n → ℂ} {A B : ℝ≥0}

/-- The two conditions on the kernel. -/
structure Slow (A B : ℝ≥0) (K : Sp n → ℂ) : Prop where
  int : Integrable K
  hat : ∀ ξ, ‖𝓕 K ξ‖ ≤ A
  diff : ∀ y, y ≠ 0 → ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ ≤ B

lemma Slow.shift (h : Slow A B K) (y : Sp n) : Integrable fun x => K (x - y) :=
  h.int.comp_sub_right y

/-- The integral condition around an arbitrary centre `c`. -/
lemma Slow.diff' (h : Slow A B K) (c y : Sp n) :
    ∫⁻ x in {x | 2 * ‖y - c‖ ≤ ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ B := by
  rcases eq_or_ne y c with rfl | hy
  · simp
  have hm : MeasurableSet {x : Sp n | 2 * ‖y - c‖ ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have := (measurePreserving_sub_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight c) (fun x => ‖K (x - (y - c)) - K x‖ₑ) {x | 2 * ‖y - c‖ ≤ ‖x‖}
  simp only [sub_sub_sub_cancel_right, preimage_ofPred_eq] at this
  have e := ofReal_integral_norm_eq_lintegral_eNorm
    (((h.shift (y - c)).sub h.int).integrableOn (s := {x | 2 * ‖y - c‖ ≤ ‖x‖}))
  simp only [Pi.sub_apply] at e
  rw [this, ← e]
  exact (ENNReal.ofReal_le_ofReal (h.diff _ (sub_ne_zero.mpr hy))).trans (by simp)

/-! ### Existence of the convolution -/

/-- `f` is the sum of an integrable and a square integrable function. -/
def Sum (f : Sp n → ℂ) : Prop := ∃ a b, Integrable a ∧ MemLp b 2 ∧ f = a + b

lemma exists_one (hK : Integrable K) (hf : Integrable f) :
    ∀ᵐ x : Sp n, Integrable fun y => K (x - y) * f y :=
  (hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ).flip hK).prod_right_ae

lemma Sum.exists (hK : Integrable K) (hf : Sum f) : ∀ᵐ x : Sp n, Integrable fun y => K (x - y) * f y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  filter_upwards [exists_one hK ha, conv_exists hK hb] with x h1 h2
  exact (h1.add h2).congr (.of_forall fun y => (mul_add _ _ _).symm)

lemma conv_add {f g : Sp n → ℂ} {x : Sp n} (hf : Integrable fun y => K (x - y) * f y)
    (hg : Integrable fun y => K (x - y) * g y) : conv K (f + g) x = conv K f x + conv K g x := by
  simp only [conv, Pi.add_apply, mul_add]
  exact integral_add hf hg

lemma Sum.add {f g : Sp n → ℂ} (hf : Sum f) (hg : Sum g) : Sum (f + g) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  obtain ⟨a', b', ha', hb', rfl⟩ := hg
  exact ⟨a + a', b + b', ha.add ha', hb.add hb', by abel⟩

lemma Sum.meas (hf : Sum f) : AEStronglyMeasurable f volume := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  exact ha.1.add hb.aestronglyMeasurable

/-- A function in `L^p` with `p ≥ 1` is the sum of its large and its small values: the first part is
integrable, and the second one is bounded and still in `L^p`. -/
lemma cut {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) (fin : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) :
    ∃ a b, Integrable a ∧ AEStronglyMeasurable b volume ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ ‖f x‖) ∧
      f = a + b := by
  classical
  let f' := hf.mk f
  have sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  let s := {x | 1 < ‖f' x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const sm.norm.measurable
  -- on the null set where the measurable version differs, everything goes to the first part
  let b := fun x => if f x = f' x then sᶜ.indicator f' x else 0
  have eb : b =ᵐ[volume] sᶜ.indicator f' := by
    filter_upwards [hf.ae_eq_mk] with x hx
    simp only [b]; rw [ite_eq_left hx]
  have ea : f - b =ᵐ[volume] s.indicator f' := by
    filter_upwards [hf.ae_eq_mk, eb] with x hx h
    rw [Pi.sub_apply, h, hx, sub_eq_iff_eq_add]
    exact (indicator_self_add_compl_apply s f' x).symm
  have b1 (x) : ‖b x‖ ≤ 1 := by
    simp only [b]; split_ifs
    · by_cases hx : x ∈ s
      · simp [hx]
      · rw [indicator_of_mem (show x ∈ sᶜ from hx)]; exact not_lt.mp hx
    · simp
  have b2 (x) : ‖b x‖ ≤ ‖f x‖ := by
    simp only [b]; split_ifs with h
    · rw [h]; exact norm_indicator_le_norm_self _ x
    · simp
  refine ⟨f - b, b, ⟨hf.sub ?_, ?_⟩, ?_, b1, b2, by simp⟩
  · exact (sm.indicator hs.compl).aestronglyMeasurable.congr eb.symm
  · refine lt_of_le_of_lt ?_ fin.lt_top
    refine lintegral_mono_ae ?_
    filter_upwards [ea, hf.ae_eq_mk] with x hx h
    rw [hx]
    by_cases k : x ∈ s
    · rw [indicator_of_mem k, h]
      have : (1 : ℝ≥0∞) ≤ ‖f' x‖ₑ := by
        rw [← ofReal_norm, ENNReal.one_le_ofReal]; exact le_of_lt k
      calc ‖f' x‖ₑ = ‖f' x‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le this hp
    · simp [k]
  · exact (sm.indicator hs.compl).aestronglyMeasurable.congr eb.symm

/-- For `f ∈ L^p` the integral `∫ |K(x - y)| |f(y)| dy` is finite for almost every `x`. -/
lemma exists_p {p : ℝ} (hp : 1 ≤ p) (hK : Integrable K) (hf : AEStronglyMeasurable f volume)
    (fin : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) : ∀ᵐ x : Sp n, Integrable fun y => K (x - y) * f y := by
  obtain ⟨a, b, ha, mb, hb, -, rfl⟩ := cut hp hf fin
  filter_upwards [exists_one hK ha] with x hx
  have := hx.add (((hK.comp_sub_left x).mul_bdd (c := 1) mb (.of_forall hb)))
  exact this.congr (.of_forall fun y => (mul_add _ _ _).symm)

/-- For `1 ≤ p ≤ 2` the space `L^p` lies in `L¹ + L²`. -/
lemma sum_of_p {p : ℝ} (hp : 1 ≤ p) (h2 : p ≤ 2) (hf : AEStronglyMeasurable f volume)
    (fin : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) : Sum f := by
  obtain ⟨a, b, ha, mb, hb, hb', rfl⟩ := cut hp hf fin
  refine ⟨a, b, ha, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_, rfl⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top mb]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) fin.lt_top
  have h1 : ‖b x‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hb x)
  calc ‖b x‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ ‖b x‖ₑ ^ p :=
        ENNReal.rpow_le_rpow_of_exponent_ge h1 (by simpa using h2)
    _ ≤ _ := by gcongr; exact eNorm_le_iff_norm_le.mpr (hb' x)

/-! ### Step 1: the good part -/

/-- `‖K * g‖₂ ≤ A ‖g‖₂`, by Plancherel's theorem and the transform of a convolution. -/
lemma two_bound (h : Slow A B K) (hf : MemLp f 2) : eLpNorm (conv K f) 2 ≤ A * eLpNorm f 2 := by
  have hc := conv_memLp h.int hf
  have nF (g : Sp n → ℂ) (hg : MemLp g 2) : eLpNorm (F n hg.toLp) 2 = eLpNorm g 2 := by
    have := (F n).isometry.edist_eq hg.toLp 0
    rw [map_zero, edist_zero_right, edist_zero_right, Lp.eNorm_def, Lp.eNorm_def] at this
    rw [this, eLpNorm_congr_ae hg.coeFn_toLp]
  rw [← nF _ hc, ← nF _ hf, eLpNorm_congr_ae (F_conv h.int hf)]
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (c := A) (p := 2)
    (f := fun ξ => 𝓕 K ξ * F n hf.toLp ξ) (g := F n hf.toLp)
    ((fourier_cont h.int).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    (.of_forall fun ξ => by
      rw [nnNorm_mul]; exact mul_le_mul_left (show ‖𝓕 K ξ‖₊ ≤ A from h.hat ξ) _)
  rwa [ENNReal.smul_def, smul_eq_mul] at this

lemma two_int (h : Slow A B K) (hf : MemLp f 2) :
    ∫⁻ x, ‖conv K f x‖ₑ ^ 2 ≤ A ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [← eLpNorm_sq (conv_memLp h.int hf).aestronglyMeasurable, ← eLpNorm_sq hf.aestronglyMeasurable,
    ← mul_pow]
  exact pow_le_pow_left (two_bound h hf) 2

/-- Chebyshev's inequality for the square. -/
lemma cheb_two {h : Sp n → ℂ} (hh : AEStronglyMeasurable h volume) (r : ℝ≥0∞) :
    r ^ 2 * volume {x | r < ‖h x‖ₑ} ≤ ∫⁻ x, ‖h x‖ₑ ^ 2 := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hh.eNorm.pow_const 2) (r ^ 2))
  gcongr
  exact fun hx => pow_le_pow_left (le_of_lt hx) 2

lemma good_part (h : Slow A B K) {g : Sp n → ℂ} (hg : Integrable g) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞)
    (g1 : ∀ᵐ x, ‖g x‖ₑ ≤ 2 ^ n * t) {N : ℝ≥0∞} (g2 : ∫⁻ x, ‖g x‖ₑ ≤ N) (hN : N ≠ ∞) :
    MemLp g 2 ∧ t * volume {x | t / 2 < ‖conv K g x‖ₑ} ≤ 2 ^ (n + 2) * A ^ 2 * N := by
  have sq2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ 2 ^ n * t * N := by
    calc _ ≤ ∫⁻ x, 2 ^ n * t * ‖g x‖ₑ := lintegral_mono_ae (by
          filter_upwards [g1] with x hx
          rw [pow_two]; gcongr)
      _ = 2 ^ n * t * ∫⁻ x, ‖g x‖ₑ := lintegral_const_mul'' _ hg.1.eNorm
      _ ≤ _ := by gcongr
  have gm : MemLp g 2 := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_
    have : eLpNorm g 2 ^ 2 < ∞ := by
      rw [eLpNorm_sq hg.1]
      exact sq2.trans_lt (by finiteness)
    exact (ENNReal.pow_lt_top_iff.mp this).resolve_right two_ne_zero
  refine ⟨gm, ?_⟩
  have h1 := (cheb_two (conv_memLp h.int gm).aestronglyMeasurable (t / 2)).trans
    ((two_int h gm).trans (mul_le_mul_right sq2 _))
  have e : t * (t * volume {x | t / 2 < ‖conv K g x‖ₑ}) =
      4 * ((t / 2) ^ 2 * volume {x | t / 2 < ‖conv K g x‖ₑ}) := by
    have : t ^ 2 = 4 * (t / 2) ^ 2 := by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow, ENNReal.mul_div_cancel (by simp) (by simp)]
    rw [← mul_assoc, ← pow_two, this, mul_assoc]
  refine (ENNReal.mul_le_mul_iff_right ht ht').mp ?_
  rw [e]
  calc _ ≤ 4 * (A ^ 2 * (2 ^ n * t * N)) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-! ### Step 2: the bad part -/

/-- For a piece `b` with mean zero near `c` the kernel may be replaced by a difference. -/
lemma piece (h : Slow A B K) {b : Sp n → ℂ} (hb : Integrable b) {c : Sp n} {l : ℝ}
    (loc : ∀ y, b y ≠ 0 → ‖y - c‖ ≤ √n / 2 * l) (mean : ∫ x, b x = 0) :
    ∫⁻ x in (Metric.closedBall c (√n * l))ᶜ, ‖conv K b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ := by
  let P := Metric.closedBall c (√n * l)
  let k := fun p : Sp n × Sp n => ‖K (p.1 - p.2) - K (p.1 - c)‖ₑ * ‖b p.2‖ₑ
  have mk : AEMeasurable k (volume.prod volume) :=
    ((h.int.1.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)).sub
      ((h.shift c).1.comp_fst)).eNorm.mul hb.1.comp_snd.eNorm
  have s1 : ∀ᵐ x : Sp n, ‖conv K b x‖ₑ ≤ ∫⁻ y, k (x, y) := by
    filter_upwards [exists_one h.int hb] with x hx
    have : conv K b x = ∫ y, (K (x - y) - K (x - c)) * b y := by
      simp_rw [sub_mul]
      rw [integral_sub hx (hb.const_mul _), integral_const_mul, mean, mul_zero, sub_zero, conv]
    rw [this]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
    rw [eNorm_mul]
  have mk' : AEMeasurable k ((volume.restrict Pᶜ).prod volume) :=
    mk.mono_ac (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous .rfl)
  calc _ ≤ ∫⁻ x in Pᶜ, ∫⁻ y, k (x, y) := lintegral_mono_ae (ae_restrict_of_ae s1)
    _ = ∫⁻ y, ∫⁻ x in Pᶜ, k (x, y) := lintegral_lintegral_swap mk'
    _ ≤ ∫⁻ y, B * ‖b y‖ₑ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : b y = 0
        · simp [k, hy]
        simp only [k]
        rw [lintegral_mul_const' _ _ (by finiteness)]
        gcongr
        refine (lintegral_mono_set fun x hx => ?_).trans (h.diff' c y)
        have h1 := loc y hy
        have h2 : √n * l < ‖x - c‖ := by simpa [P, dist_eq_norm] using hx
        change 2 * ‖y - c‖ ≤ ‖x - c‖
        linarith
    _ = _ := lintegral_const_mul'' _ hb.1.eNorm

/-- The number `C_n`: the volume of the ball with the radius `√n`. -/
def ballVol (n : ℕ) : ℝ≥0∞ := volume (Metric.closedBall (0 : Sp n) √n)

lemma ballVol_ne (n : ℕ) : ballVol n ≠ ∞ := measure_closedBall_lt_top.ne

lemma bad_part (h : Slow A B K) {J : Type} [Countable J] {c : J → Sp n} {l : J → ℝ} {b : J → Sp n → ℂ}
    (mb : AEStronglyMeasurable (fun y => ∑' j, b j y) volume) (hl : ∀ j, 0 < l j) (hb : ∀ j, Integrable (b j)) (loc : ∀ j y, b j y ≠ 0 → ‖y - c j‖ ≤ √n / 2 * l j)
    (mean : ∀ j, ∫ x, b j x = 0) {t N : ℝ≥0∞} (hN : N ≠ ∞)
    (vol : t * ∑' j, ENNReal.ofReal (l j ^ n) ≤ N) (norms : ∑' j, ∫⁻ x, ‖b j x‖ₑ ≤ 2 * N) :
    t * volume {x | t / 2 < ‖conv K (fun y => ∑' j, b j y) x‖ₑ} ≤ (ballVol n + 4 * B) * N := by
  let P := ⋃ j, Metric.closedBall (c j) (√n * l j)
  have mP : MeasurableSet P := .iUnion fun j => Metric.isClosed_closedBall.measurableSet
  -- the volume of the union of the balls
  have vP : t * volume P ≤ ballVol n * N := by
    have one (j : J) : volume (Metric.closedBall (c j) (√n * l j)) = ENNReal.ofReal (l j ^ n) * ballVol n := by
      rw [mul_comm, Measure.addHaar_closedBall_mul_of_pos volume _ (hl j), finrank_euclideanSpace_fin]; rfl
    calc t * volume P ≤ t * ∑' j, ENNReal.ofReal (l j ^ n) * ballVol n := by
          gcongr; exact (measure_iUnion_le _).trans_eq (tsum_congr one)
      _ = ballVol n * (t * ∑' j, ENNReal.ofReal (l j ^ n)) := by rw [ENNReal.tsum_mul_right]; ring
      _ ≤ _ := by gcongr
  -- `K * ∑ b_j = ∑ K * b_j` almost everywhere
  have m (j : J) := integrand_meas h.int.1 (hb j).1
  have fin : ∫⁻ x, ∑' j, ∫⁻ y, ‖K (x - y) * b j y‖ₑ ≠ ∞ := by
    rw [lintegral_tsum fun j => (m j).eNorm.lintegral_prod_right']
    have one (j : J) : ∫⁻ x, ∫⁻ y, ‖K (x - y) * b j y‖ₑ = (∫⁻ z, ‖K z‖ₑ) * ∫⁻ y, ‖b j y‖ₑ := by
      rw [lintegral_lintegral_swap (m j).eNorm, ← lintegral_const_mul'' _ (hb j).1.eNorm]
      refine lintegral_congr fun y => ?_
      simp_rw [eNorm_mul]
      rw [lintegral_mul_const' _ _ (by finiteness), lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ)]
    simp_rw [one]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top h.int.2.ne (ne_top_of_le_ne_top (by finiteness) norms)
  have s : ∀ᵐ x, ‖conv K (fun y => ∑' j, b j y) x‖ₑ ≤ ∑' j, ‖conv K (b j) x‖ₑ := by
    have mm := AEMeasurable.tsum (L := .unconditional J) fun j => (m j).eNorm.lintegral_prod_right'
    filter_upwards [ae_lt_top' mm fin, ae_all_iff.mpr fun j => (m j).prodMk_left] with x hx mx
    have : conv K (fun y => ∑' j, b j y) x = ∑' j, conv K (b j) x := by
      simp only [conv]
      rw [← integral_tsum mx hx.ne]
      exact integral_congr_ae (.of_forall fun y => tsum_mul_left.symm)
    rw [this]
    exact eNorm_tsum_le_tsum_eNorm
  -- the integral outside of `P`
  have out : ∫⁻ x in Pᶜ, ‖conv K (fun y => ∑' j, b j y) x‖ₑ ≤ B * (2 * N) := by
    calc _ ≤ ∫⁻ x in Pᶜ, ∑' j, ‖conv K (b j) x‖ₑ := lintegral_mono_ae (ae_restrict_of_ae s)
      _ = ∑' j, ∫⁻ x in Pᶜ, ‖conv K (b j) x‖ₑ :=
          lintegral_tsum fun j => (conv_meas h.int.1 (hb j).1).eNorm.restrict
      _ ≤ ∑' j, B * ∫⁻ x, ‖b j x‖ₑ := tsum_le_tsum fun j =>
          (lintegral_mono_set (compl_subset_compl.mpr (subset_iUnion _ j))).trans
            (piece h (hb j) (loc j) (mean j))
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; gcongr
  let E := {x | t / 2 < ‖conv K (fun y => ∑' j, b j y) x‖ₑ}
  have hE : t * volume (E \ P) ≤ 4 * B * N := by
    have h1 : (t / 2) * volume (E \ P) ≤ B * (2 * N) := by
      refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ (conv_meas h.int.1 mb).eNorm.restrict (t / 2)).trans out)
      rw [Measure.restrict_apply' mP.compl]
      gcongr
      exact fun x hx => ⟨le_of_lt (show t / 2 < _ from hx.1), hx.2⟩
    calc t * volume (E \ P) = 2 * ((t / 2) * volume (E \ P)) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by simp) (by simp)]
      _ ≤ 2 * (B * (2 * N)) := by gcongr
      _ = _ := by ring
  calc t * volume E ≤ t * (volume P + volume (E \ P)) := by
        gcongr
        refine (measure_mono fun x hx => ?_).trans (measure_union_le P (E \ P))
        by_cases k : x ∈ P
        · exact .inl k
        · exact .inr ⟨hx, k⟩
    _ ≤ ballVol n * N + 4 * B * N := by rw [mul_add]; exact add_le_add vP hE
    _ = _ := by ring

/-! ### Step 3: the weak bound and the exponents up to two -/

/-- The number `C₁ = 2^(n+2) A² + C_n + 4 B`. -/
def weakConst (n : ℕ) (A B : ℝ≥0) : ℝ≥0∞ := 2 ^ (n + 2) * A ^ 2 + (ballVol n + 4 * B)

lemma weakConst_ne (n : ℕ) (A B : ℝ≥0) : weakConst n A B ≠ ∞ := by
  have := ballVol_ne n
  unfold weakConst; finiteness

theorem weak [Nonempty (Fin n)] (h : Slow A B K) (hf : Integrable f) (t : ℝ≥0∞) :
    t * volume {x | t < ‖conv K f x‖ₑ} ≤ weakConst n A B * ∫⁻ x, ‖f x‖ₑ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp
  have hN : ∫⁻ x, ‖f x‖ₑ ≠ ∞ := hf.2.ne
  obtain ⟨J, _, c, l, g, b, hl, vol, ig, g1, g2, ib, loc, mean, norms, eq⟩ := Cubes.decomposition hf ht
  have eb : (fun y => ∑' j, b j y) = f - g := by
    funext x; rw [Pi.sub_apply, eq x, add_sub_cancel_left]
  have ib' : Integrable (fun y => ∑' j, b j y) := by rw [eb]; exact hf.sub ig
  have ef : f = g + fun y => ∑' j, b j y := funext eq
  obtain ⟨-, G⟩ := good_part h ig ht ht' g1 g2 hN
  have H := bad_part h ib'.1 hl ib loc mean hN vol norms
  have sub : volume {x | t < ‖conv K f x‖ₑ} ≤ volume {x | t / 2 < ‖conv K g x‖ₑ} +
      volume {x | t / 2 < ‖conv K (fun y => ∑' j, b j y) x‖ₑ} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [exists_one h.int ig, exists_one h.int ib'] with x h1 h2 (hx : t < ‖conv K f x‖ₑ)
    by_contra k
    have k1 : ¬ t / 2 < ‖conv K g x‖ₑ := fun z => k (.inl z)
    have k2 : ¬ t / 2 < ‖conv K (fun y => ∑' j, b j y) x‖ₑ := fun z => k (.inr z)
    refine hx.not_ge ?_
    rw [ef, conv_add h1 h2, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add (not_lt.mp k1) (not_lt.mp k2))
  refine (mul_le_mul_right sub t).trans ?_
  rw [mul_add, weakConst, add_mul]
  exact add_le_add G H

/-- Part (b) for `1 < p ≤ 2`: the theorem of Marcinkiewicz for the operator on `L¹ + L²`. -/
theorem low [Nonempty (Fin n)] (A B : ℝ≥0) {p : ℝ} (hp : 1 < p) (h2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K f : Sp n → ℂ, Slow A B K → AEStronglyMeasurable f volume →
      ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞ → ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  classical
  rcases h2.eq_or_lt with rfl | h2
  · refine ⟨A ^ 2, by finiteness, fun K f h hf fin => ?_⟩
    have hf' : MemLp f 2 := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf]
      simpa using fin.lt_top)
    simpa using two_int h hf'
  let A₀ := weakConst n A B + 1
  let A₁ : ℝ≥0∞ := A ^ 2 + 1
  have a0 : A₀ ≠ 0 := by simp [A₀]
  have a0' : A₀ ≠ ∞ := by have := weakConst_ne n A B; finiteness
  have a1 : A₁ ≠ 0 := by simp [A₁]
  refine ⟨ENNReal.ofReal (p * 1 ^ (1 - p) / (p - 1)) * (A₀ * ENNReal.ofReal ((1 / 2) ^ (-1 : ℝ))) +
        ENNReal.ofReal (p * 1 ^ (2 - p) / (2 - p)) * (A₁ * ENNReal.ofReal ((1 / 2) ^ (-2 : ℝ))),
    by finiteness, fun K f h hf fin => ?_⟩
  -- the operator, with the value `∞` where the convolution is not considered
  let T (g : Sp n → ℂ) (x : Sp n) : ℝ≥0∞ := if Sum g then ‖conv K g x‖ₑ else ∞
  have Tpos {g : Sp n → ℂ} (hg : Sum g) : T g = fun x => ‖conv K g x‖ₑ := by
    funext x; exact ite_eq_left hg
  have Tneg {g : Sp n → ℂ} (hg : ¬ Sum g) : T g = fun _ => ∞ := by
    funext x; exact ite_eq_right hg
  have hS := sum_of_p hp.le h2.le hf fin
  have main := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le (μ := volume) (ν := volume) (T := T) (v := f)
    (p := p) (p₀ := 1) (p₁ := 2) (c := 1) (d := 1 / 2) (e := 1 / 2) (A₀ := A₀) (A₁ := A₁)
    hf.aemeasurable (by rw [Tpos hS]; exact (conv_meas h.int.1 hf).eNorm) one_pos hp h2 one_pos
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rwa [Tpos hS] at main
  · intro g k _ _
    by_cases hg : Sum g
    · by_cases hk : Sum k
      · rw [Tpos hg, Tpos hk, Tpos (hg.add hk)]
        filter_upwards [hg.exists h.int, hk.exists h.int] with x h1 h2
        rw [conv_add h1 h2]
        exact eNorm_add_le _ _
      · rw [Tneg hk]; exact .of_forall fun x => by simp
    · rw [Tneg hg]; exact .of_forall fun x => by simp
  · intro g hg r
    by_cases hi : ∫⁻ x, ‖g x‖ₑ = ∞
    · simp [hi, ENNReal.mul_top a0]
    have ig : Integrable g := ⟨hg.aestronglyMeasurable, lt_top_iff_ne_top.mpr hi⟩
    rw [Tpos ⟨g, 0, ig, MemLp.zero', by simp⟩]
    simp only [ENNReal.rpow_one]
    exact (weak h ig r).trans (mul_le_mul_left le_self_add _)
  · intro g hg r
    simp only [ENNReal.rpow_two]
    by_cases hi : ∫⁻ x, ‖g x‖ₑ ^ 2 = ∞
    · simp [hi, ENNReal.mul_top a1]
    have ig : MemLp g 2 := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
      simpa using lt_top_iff_ne_top.mpr hi)
    rw [Tpos ⟨0, g, integrable_zero _ _ _, ig, by simp⟩]
    exact (cheb_two (conv_memLp h.int ig).aestronglyMeasurable r).trans
      ((two_int h ig).trans (mul_le_mul_left le_self_add _))

/-! ### Step 4: the exponents greater than two -/

/-- `Ǩ(x) = K(-x)`. -/
def refl (K : Sp n → ℂ) (x : Sp n) : ℂ := K (-x)

/-- `Ǩ` satisfies the same two conditions. -/
lemma Slow.refl (h : Slow A B K) : Slow A B (refl K) where
  int := h.int.comp_neg
  hat ξ := by
    have : 𝓕 (Kernel.refl K) ξ = 𝓕 K (-ξ) := by
      rw [fourier_def, fourier_def, ← integral_neg_eq_self]
      simp [Kernel.refl]
    rw [this]; exact h.hat _
  diff y hy := by
    have := h.diff (-y) (neg_ne_zero.mpr hy)
    have hm : MeasurableSet {x : Sp n | 2 * ‖y‖ ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
    rw [norm_neg, ← integral_indicator hm, ← integral_neg_eq_self, ] at this
    rw [← integral_indicator hm]
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) this
    simp only [indicator_apply, mem_ofPred_eq, norm_neg, Kernel.refl, sub_neg_eq_add, neg_sub]
    congr 4
    abel_nf

/-- Bounded functions that are `0` outside of a ball. -/
structure Nice (f : Sp n → ℂ) : Prop where
  meas : AEStronglyMeasurable f volume
  bdd : ∃ M, ∀ x, ‖f x‖ ≤ M
  supp : ∃ R, ∀ x, f x ≠ 0 → x ∈ Metric.closedBall 0 R

lemma Nice.int (hf : Nice f) : Integrable f := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨R, hR⟩ := hf.supp
  have : IntegrableOn f (Metric.closedBall 0 R) :=
    Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne hf.meas (.of_forall hM)
  rwa [integrableOn_iff_integrable_of_support_subset fun x hx => hR x hx] at this

lemma Nice.pow (hf : Nice f) {p : ℝ} (hp : 0 < p) : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞ := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨R, hR⟩ := hf.supp
  have hs : MeasurableSet (Metric.closedBall (0 : Sp n) R) := Metric.isClosed_closedBall.measurableSet
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := (Metric.closedBall (0 : Sp n) R).indicator
    fun _ => ENNReal.ofReal M ^ p) fun x => ?_)
  · rw [lintegral_indicator_const hs]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      measure_closedBall_lt_top.ne
  · by_cases hx : f x = 0
    · simp [hx, hp]
    · rw [indicator_of_mem (hR x hx), ← ofReal_norm]
      gcongr; exact hM x

/-- `K * f` is bounded if `f` is bounded. -/
lemma conv_bdd (hK : Integrable K) (hf : Nice f) : ∃ M, ∀ x, ‖conv K f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨∫ y, ‖K y‖ * M, fun x => ?_⟩
  rw [← integral_sub_left_eq_self (fun y => ‖K y‖ * M) volume x]
  refine norm_integral_le_of_norm_le ((hK.comp_sub_left x).norm.mul_const M) (.of_forall fun y => ?_)
  rw [norm_mul]; gcongr; exact hM y

/-- Fubini's theorem: `∫ (K * f) h = ∫ f (Ǩ * h)`. -/
lemma swap (hK : Integrable K) (hf : Integrable f) {h : Sp n → ℂ} (hh : Nice h) :
    ∫ x, conv K f x * h x = ∫ y, f y * conv (refl K) h y := by
  obtain ⟨M, hM⟩ := hh.bdd
  have i : Integrable (fun p : Sp n × Sp n => K (p.1 - p.2) * f p.2) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ).flip hK
  have i2 := i.mul_bdd (c := M) hh.meas.comp_fst (.of_forall fun p => hM p.1)
  calc _ = ∫ x, ∫ y, K (x - y) * f y * h x :=
        integral_congr_ae (.of_forall fun x => (integral_mul_const _ _).symm)
    _ = ∫ y, ∫ x, K (x - y) * f y * h x := integral_integral_swap i2
    _ = _ := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [conv]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [refl, neg_sub]; ring

/-- The bound for `p > 2` and bounded functions with bounded support, by duality. -/
lemma high_nice {p q : ℝ} (hpq : p.HolderConjugate q) (hp : 2 < p) {C : ℝ≥0∞}
    (hK : Integrable K) (low : ∀ h : Sp n → ℂ, Nice h →
      ∫⁻ x, ‖conv (refl K) h x‖ₑ ^ q ≤ C * ∫⁻ x, ‖h x‖ₑ ^ q) (hf : Nice f) :
    ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ C ^ (p / q) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  obtain ⟨M, hM⟩ := conv_bdd hK hf
  have mc := conv_meas hK.1 hf.meas
  -- the bound for the integral `J` over a ball
  have ball (R : ℕ) : ∫⁻ x in Metric.closedBall 0 R, ‖conv K f x‖ₑ ^ p ≤ C ^ (p / q) * ∫⁻ x, ‖f x‖ₑ ^ p := by
    let S := Metric.closedBall (0 : Sp n) R
    have mS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
    let h := S.indicator fun x => ((‖conv K f x‖ ^ (p - 2) : ℝ) : ℂ) * conj (conv K f x)
    have hh : Nice h := by
      refine ⟨?_, ⟨M ^ (p - 2) * M, fun x => ?_⟩, R, fun x hx => by_contra fun k => hx (indicator_of_notMem k _)⟩
      · refine AEStronglyMeasurable.indicator (AEStronglyMeasurable.mul ?_ ?_) mS
        · exact (Complex.measurable_ofReal.comp_aemeasurable
            (mc.norm.aemeasurable.pow_const _)).aestronglyMeasurable
        · exact Complex.continuous_conj.comp_aestronglyMeasurable mc
      · have hM0 := (norm_nonneg _).trans (hM x)
        refine (norm_indicator_le_norm_self _ x).trans ?_
        rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ p - 2 := by linarith
        gcongr <;> exact hM x
    let J := ∫⁻ x in S, ‖conv K f x‖ₑ ^ p
    have hJ : J ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal M ^ p * volume S) ?_ ?_
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne
      · rw [← setLIntegral_const]
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM x)) hpq.nonneg
    -- `(K * f) h = |K * f|^p` on the ball
    have e1 (x : Sp n) : conv K f x * h x = ((S.indicator (fun x => ‖conv K f x‖ ^ p) x : ℝ) : ℂ) := by
      by_cases hx : x ∈ S
      · simp only [h, indicator_of_mem hx]
        rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
        congr 1; push_cast; ring
      · simp [h, hx]
    have e2 : J = ‖∫ x, conv K f x * h x‖ₑ := by
      have pos : 0 ≤ ∫ x, S.indicator (fun x => ‖conv K f x‖ ^ p) x :=
        integral_nonneg fun x => indicator_nonneg (fun _ _ => by positivity) x
      simp_rw [e1]
      rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg pos,
        integral_indicator mS, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
          (mc.norm.aemeasurable.pow_const p).aestronglyMeasurable.restrict]
      have : ∀ x, ENNReal.ofReal (‖conv K f x‖ ^ p) = ‖conv K f x‖ₑ ^ p := fun x => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
      simp_rw [this]
      rw [ENNReal.ofReal_toReal hJ]
    have e3 : ∫⁻ x, ‖h x‖ₑ ^ q = J := by
      rw [show J = _ from (lintegral_indicator mS _).symm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ S
      · simp only [h, indicator_of_mem hx]
        have : ‖((‖conv K f x‖ ^ (p - 2) : ℝ) : ℂ) * conj (conv K f x)‖ = ‖conv K f x‖ ^ (p - 1) := by
          rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          nth_rw 2 [← Real.rpow_one ‖conv K f x‖]
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
          congr 1; ring
        rw [← ofReal_norm, this, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm,
          ← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
      · simp [h, hx, hpq.symm.pos]
    -- Hölder's inequality
    have e4 : J ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (C * J) ^ (1 / q) := by
      conv_lhs => rw [e2, swap hK hf.int hh]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [eNorm_mul]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.meas.eNorm
        (conv_meas hK.comp_neg.1 hh.meas).eNorm).trans ?_
      gcongr
      · exact hpq.symm.one_div_nonneg
      · rw [← e3]; exact low h hh
    rcases eq_or_ne J 0 with h0 | h0
    · exact (le_of_eq h0).trans zero_le
    -- divide by `J^(1/q)`
    have hq := hpq.symm.pos
    have hp0 := hpq.pos
    have e5 : J ^ (1 / p) ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * C ^ (1 / q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc] at e4
      have k0 : J ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hJ).ne'
      have k1 : J ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ
      refine (ENNReal.mul_le_mul_iff_left k0 k1).mp ?_
      rw [← ENNReal.rpow_add _ _ h0 hJ, show 1 / p + 1 / q = 1 by
        simpa [one_div] using hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
      exact e4
    have := ENNReal.rpow_le_rpow e5 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at this
    rw [mul_comm, div_eq_mul_one_div p q, mul_comm p]
    exact this
  -- let the ball grow
  have mono : Monotone fun R : ℕ => Metric.closedBall (0 : Sp n) R := fun a b hab =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
  have u : ⋃ R : ℕ, Metric.closedBall (0 : Sp n) R = univ := Metric.iUnion_closedBall_nat 0
  rw [← setLIntegral_univ, ← u, setLIntegral_iUnion_of_directed _ mono.directed_le]
  exact iSup_le ball

/-- The functions `f_j` that are `f` where `|x| ≤ j` and `|f| ≤ j`, and `0` elsewhere. -/
def trunc (f : Sp n → ℂ) (j : ℕ) (x : Sp n) : ℂ :=
  open Classical in if ‖x‖ ≤ j ∧ ‖f x‖ ≤ j then f x else 0

lemma trunc_le (f : Sp n → ℂ) (j : ℕ) (x : Sp n) : ‖trunc f j x‖ ≤ ‖f x‖ := by
  unfold trunc; split_ifs <;> simp

lemma trunc_nice (hf : AEStronglyMeasurable f volume) (j : ℕ) : Nice (trunc f j) := by
  refine ⟨?_, ⟨j, fun x => ?_⟩, j, fun x hx => ?_⟩
  · let f' := hf.mk f
    have sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
    have hs : MeasurableSet {x : Sp n | ‖x‖ ≤ j ∧ ‖f' x‖ ≤ j} :=
      (measurableSet_le measurable_norm measurable_const).inter
        (measurableSet_le sm.norm.measurable measurable_const)
    refine (sm.indicator hs).aestronglyMeasurable.congr ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    simp only [trunc, indicator_apply, mem_ofPred_eq, hx, f']
  · unfold trunc; split_ifs with h
    · exact h.2
    · simp
  · unfold trunc at hx
    by_contra k
    exact hx (ite_eq_right fun z => k (mem_closedBall_zero_iff.mpr z.1))

lemma trunc_eventually (f : Sp n → ℂ) (x : Sp n) : ∀ᶠ j in atTop, trunc f j x = f x := by
  filter_upwards [eventually_ge_atTop ⌈max ‖x‖ ‖f x‖⌉₊] with j hj
  have := Nat.ceil_le.mp hj
  exact ite_eq_left ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

/-- Part (b) for `2 < p`. -/
theorem high [Nonempty (Fin n)] (A B : ℝ≥0) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K f : Sp n → ℂ, Slow A B K → AEStronglyMeasurable f volume →
      ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞ → ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hpq := Real.HolderConjugate.conjExponent (show 1 < p by linarith)
  set q := p.conjExponent
  have q2 : q ≤ 2 := by
    have : q = p / (p - 1) := rfl
    rw [this, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C, hC, h⟩ := low (n := n) A B hpq.symm.lt q2
  refine ⟨C ^ (p / q), ENNReal.rpow_ne_top_of_nonneg (div_nonneg hpq.nonneg hpq.symm.nonneg) hC,
    fun K f hK hf fin => ?_⟩
  have nice (j : ℕ) := high_nice hpq hp hK.int
    (fun h' hh => h _ h' hK.refl hh.meas (hh.pow hpq.symm.pos)) (trunc_nice hf j)
  have le (j : ℕ) : ∫⁻ x, ‖conv K (trunc f j) x‖ₑ ^ p ≤ C ^ (p / q) * ∫⁻ x, ‖f x‖ₑ ^ p :=
    (nice j).trans (by
      gcongr with x
      · exact eNorm_le_iff_norm_le.mpr (trunc_le f j x))
  -- `K * f_j → K * f` where `|K| * |f|` is finite
  have lim : ∀ᵐ x, Tendsto (fun j => ‖conv K (trunc f j) x‖ₑ ^ p) atTop (𝓝 (‖conv K f x‖ₑ ^ p)) := by
    filter_upwards [exists_p (by linarith) hK.int hf fin,
      ae_all_iff.mpr fun j => exists_one hK.int (trunc_nice hf j).int] with x hx hj
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp ?_)
    refine tendsto_integral_of_dominated_convergence _ (fun j => (hj j).1) hx.norm
      (fun j => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · rw [norm_mul, norm_mul]; gcongr; exact trunc_le f j y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [trunc_eventually f y] with j h
      rw [h]
  -- Fatou's lemma
  calc ∫⁻ x, ‖conv K f x‖ₑ ^ p = ∫⁻ x, liminf (fun j => ‖conv K (trunc f j) x‖ₑ ^ p) atTop :=
        lintegral_congr_ae (by filter_upwards [lim] with x hx using hx.liminf_eq.symm)
    _ ≤ liminf (fun j => ∫⁻ x, ‖conv K (trunc f j) x‖ₑ ^ p) atTop := lintegral_liminf_le' fun j =>
        (conv_meas hK.int.1 (trunc_nice hf j).meas).eNorm.pow_const p
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨j, hj⟩ := hb.exists
        exact hj.trans (le j)

/-! ### The theorem -/

/-- ana.multipliers.kernel.proof. For an integrable kernel `K` on `ℝⁿ`, `n ≥ 1`, with `|K̂| ≤ A` and the
integral condition with `B`: (a) the weak bound for integrable functions, (b) the bound in `L^p` for
`1 < p < ∞`. The numbers `C₁` and `C` are chosen before `K`. -/
theorem kernel (n : ℕ) (hn : 1 ≤ n) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    -- (a)
    (∃ C₁ : ℝ, ∀ K : Sp n → ℂ, Integrable K → (∀ ξ, ‖𝓕 K ξ‖ ≤ A) →
      (∀ y, y ≠ 0 → ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ ≤ B) →
      ∀ f : Sp n → ℂ, Integrable f → ∀ t : ℝ, 0 < t →
        volume {x | t < ‖conv K f x‖} ≤ ENNReal.ofReal (C₁ / t * ∫ x, ‖f x‖)) ∧
    -- (b)
    ∀ p : ℝ, 1 < p → ∃ C : ℝ≥0, ∀ K : Sp n → ℂ, Integrable K → (∀ ξ, ‖𝓕 K ξ‖ ≤ A) →
      (∀ y, y ≠ 0 → ∫ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ ≤ B) →
      ∀ f : Sp n → ℂ, MemLp f (ENNReal.ofReal p) →
        (∀ᵐ x : Sp n, Integrable fun y => K (x - y) * f y) ∧ MemLp (conv K f) (ENNReal.ofReal p) ∧
        eLpNorm (conv K f) (ENNReal.ofReal p) ≤ C * eLpNorm f (ENNReal.ofReal p) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  refine ⟨⟨(weakConst n A B).toReal, fun K iK h1 h2 f hf t ht => ?_⟩, fun p hp => ?_⟩
  · have h := weak ⟨iK, h1, h2⟩ hf (ENNReal.ofReal t)
    have e : {x | t < ‖conv K f x‖} = {x | ENNReal.ofReal t < ‖conv K f x‖ₑ} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    have t0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
    rw [e, div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (weakConst_ne n A B), ofReal_integral_norm_eq_lintegral_eNorm hf,
      ENNReal.le_div_iff_mul_le (.inl t0) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  · obtain ⟨C, hC, h⟩ : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ K f : Sp n → ℂ, Slow A B K → AEStronglyMeasurable f volume →
        ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞ → ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
      rcases le_or_gt p 2 with h2 | h2
      · exact low A B hp h2
      · exact high A B h2
    have p0 : 0 < p := by linarith
    have q0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
    refine ⟨(C ^ (1 / p)).toNNReal, fun K iK h1 h2 f hf => ?_⟩
    have fin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top q0 ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    have mc := conv_meas iK.1 hf.aestronglyMeasurable
    have bound : eLpNorm (conv K f) (ENNReal.ofReal p) ≤
        (C ^ (1 / p)).toNNReal * eLpNorm f (ENNReal.ofReal p) := by
      rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal q0 ENNReal.ofReal_ne_top mc,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal q0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal p0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      rw [ENNReal.toReal_ofReal p0.le] at fin
      gcongr
      exact h K f ⟨iK, h1, h2⟩ hf.aestronglyMeasurable fin.ne
    rw [ENNReal.toReal_ofReal p0.le] at fin
    exact ⟨exists_p hp.le iK hf.aestronglyMeasurable fin.ne, (memLp_iff_eLpNorm_of_ne_zero q0).mpr
      (bound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)), bound⟩

end
end Arche.Lessons.Multipliers.Kernel
