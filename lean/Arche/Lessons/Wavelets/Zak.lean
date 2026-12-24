import Arche.Lessons.Wavelets.ZakIsometry

/-! The Zak transform on the whole plane: steps 3 and 4 of `ana.wavelets.zak.proof`, and the
theorem. Steps 1 and 2 are in `ZakIsometry.lean`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.Zak

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative
open Arche.Lessons.Wavelets.BalianLowBox Arche.Lessons.Wavelets.ZakIsometry

/-- The square `(a,a+1] × (b,b+1]`. -/
def sq (a b : ℤ) : Set (ℝ × ℝ) := Ioc (a:ℝ) (a+1) ×ˢ Ioc (b:ℝ) (b+1)

lemma sq_meas (a b : ℤ) : MeasurableSet (sq a b) := measurableSet_Ioc.prod measurableSet_Ioc

/-- An integral over a shifted square. -/
lemma sq_int (a b : ℤ) (φ : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in sq a b, φ p = ∫⁻ p, φ (p.1 + a, p.2 + b) ∂Q := by
  have q : Q = (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 1 ×ˢ Ioc 0 1) := by
    rw [Q_prod, J_Ioc, Measure.prod_restrict]; rfl
  rw [q, ← (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) ((a:ℝ), (b:ℝ))).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _)]
  have e : (fun p : ℝ × ℝ => p + ((a:ℝ), (b:ℝ))) ⁻¹' sq a b = Ioc 0 1 ×ˢ Ioc 0 1 := by
    ext ⟨x, y⟩
    simp only [sq, mem_preimage, Prod.mk_add_mk, mem_prod, mem_Ioc]
    constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [e]; rfl

/-- The partial sums converge to `H` in `L²` on each square with integer corners. -/
def Conv (f : ℝ → ℂ) (H : ℝ × ℝ → ℂ) : Prop := ∀ a b : ℤ,
  Tendsto (fun s : Finset ℤ => ∫⁻ p in sq a b, ‖H p - ∑ k ∈ s, term f k p‖ₑ^2) atTop (𝓝 0)

lemma sh {f : ℝ → ℂ} (hf : MemLp f 2 volume) (a : ℤ) : MemLp (fun t => f (t + a)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume (a:ℝ))

lemma term_shift (f : ℝ → ℂ) (k a b : ℤ) (p : ℝ × ℝ) :
    term f k (p.1 + a, p.2 + b) = term (fun t => f (t + a)) k p := by
  simp only [term, w_int]; congr 2; ring

/-- The first step for the shift by `a`, moved to the square with the corner `(a,b)`. -/
def piece {f : ℝ → ℂ} (hf : MemLp f 2 volume) (a b : ℤ) (p : ℝ × ℝ) : ℂ :=
  Z ((sh hf a).toLp _) (p.1 - a, p.2 - b)

/-- The sum of the series on the whole plane: on each square use the first step for a shift. -/
def ext {f : ℝ → ℂ} (hf : MemLp f 2 volume) (p : ℝ × ℝ) : ℂ :=
  piece hf (⌈p.1⌉ - 1) (⌈p.2⌉ - 1) p

lemma ceil_add {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (a : ℤ) : ⌈x + a⌉ - 1 = a := by
  have : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hx.2⟩
  rw [Int.ceil_add_intCast, this]; ring

lemma ext_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) (a b : ℤ) :
    ∀ᵐ p ∂Q, ext hf (p.1 + a, p.2 + b) = Z ((sh hf a).toLp _) p := by
  refine ae_Q fun x hx ξ hξ => ?_
  simp only [ext]
  rw [ceil_add hx, ceil_add hξ, piece, add_sub_cancel_right, add_sub_cancel_right]

lemma ext_Q {f : ℝ → ℂ} (hf : MemLp f 2 volume) : ext hf =ᵐ[Q] Z (hf.toLp f) := by
  filter_upwards [ext_sq hf 0 0] with p h
  simpa using h

lemma ext_meas {f : ℝ → ℂ} (hf : MemLp f 2 volume) : Measurable (ext hf) := by
  let c : (ℝ × ℝ) × (ℤ × ℤ) → ℂ := fun q => piece hf q.2.1 q.2.2 q.1
  have h : Measurable c := measurable_from_prod_countable_left (f := c) fun k =>
    (Lp.stronglyMeasurable (Z ((sh hf k.1).toLp _))).measurable.comp
      (g := Z ((sh hf k.1).toLp _)) (f := fun p : ℝ × ℝ => (p.1 - k.1, p.2 - k.2)) (by fun_prop)
  have e : ext hf = fun p => c (p, (⌈p.1⌉ - 1, ⌈p.2⌉ - 1)) := rfl
  rw [e]
  refine h.comp (measurable_id.prodMk (Measurable.prodMk ?_ ?_))
  · exact (Int.measurable_ceil.comp measurable_fst).sub_const 1
  · exact (Int.measurable_ceil.comp measurable_snd).sub_const 1

/-- Step 3: the series converges in `L²` on each square. -/
lemma ext_conv {f : ℝ → ℂ} (hf : MemLp f 2 volume) : Conv f (ext hf) := by
  intro a b
  refine ((hasSum_iff (sh hf a) _).mp (Z_hasSum (sh hf a))).congr fun s => ?_
  rw [sq_int]
  apply lintegral_congr_ae
  filter_upwards [ext_sq hf a b] with p h
  simp only [h, term_shift]

lemma enorm_two (u v : ℂ) : ‖u - v‖ₑ^2 ≤ 4 * (‖u‖ₑ^2 + ‖v‖ₑ^2) := by
  have h : ‖u - v‖ₑ ≤ 2 * max ‖u‖ₑ ‖v‖ₑ := by
    refine (eNorm_sub_le).trans ?_
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc ‖u - v‖ₑ^2 ≤ (2 * max ‖u‖ₑ ‖v‖ₑ)^2 := by gcongr
    _ = 4 * (max ‖u‖ₑ ‖v‖ₑ)^2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      gcongr
      rcases max_cases ‖u‖ₑ ‖v‖ₑ with h | h
      · rw [h.1]; exact le_self_add
      · rw [h.1]; exact le_add_self

lemma ae_plane {P : ℝ × ℝ → Prop} (h : ∀ a b : ℤ, ∀ᵐ p ∂(volume.restrict (sq a b)), P p) :
    ∀ᵐ p, P p := by
  have u : ⋃ i : ℤ × ℤ, sq i.1 i.2 = univ := by
    rw [eq_univ_iff_forall]; rintro ⟨x, y⟩
    refine mem_iUnion.mpr ⟨(⌈x⌉ - 1, ⌈y⌉ - 1), ?_⟩
    simp only [sq, mem_prod, mem_Ioc, Int.cast_sub, Int.cast_one]
    have := Int.ceil_lt_add_one x; have := Int.le_ceil x
    have := Int.ceil_lt_add_one y; have := Int.le_ceil y
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ))), ← u, ae_restrict_iUnion_iff]
  exact fun i => h i.1 i.2

lemma term_plane {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (k : ℤ) :
    AEStronglyMeasurable (term f k) volume := by
  rw [Measure.volume_eq_prod]
  exact (hf.comp_quasiMeasurePreserving ((measurePreserving_add_right volume (k:ℝ)).quasiMeasurePreserving.comp
    Measure.quasiMeasurePreserving_fst)).mul
    ((w_cont _).comp continuous_snd).aestronglyMeasurable

/-- Limits in `L²` on all squares are determined almost everywhere. -/
lemma conv_unique {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {H H' : ℝ × ℝ → ℂ}
    (m : AEStronglyMeasurable H volume) (m' : AEStronglyMeasurable H' volume)
    (h : Conv f H) (h' : Conv f H') : H =ᵐ[volume] H' := by
  refine ae_plane fun a b => ?_
  have z : ∫⁻ p in sq a b, ‖H p - H' p‖ₑ^2 = 0 := by
    have t := ENNReal.Tendsto.const_mul (a := 4) ((h a b).add (h' a b)) (Or.inr (by norm_num))
    rw [add_zero, mul_zero] at t
    refine le_antisymm (ge_of_tendsto t (Eventually.of_forall fun s => ?_)) zero_le
    have ms : AEStronglyMeasurable (fun p => H p - ∑ k ∈ s, term f k p) volume :=
      m.sub (Finset.aestronglyMeasurable_fun_sum _ fun k _ => term_plane hf k)
    rw [← lintegral_add_left' (ms.restrict.eNorm.pow_const 2), ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun p => ?_
    simpa using enorm_two (H p - ∑ k ∈ s, term f k p) (H' p - ∑ k ∈ s, term f k p)
  have me : AEStronglyMeasurable (fun p => H p - H' p) volume := m.sub m'
  rw [lintegral_eq_zero_iff' (me.restrict.eNorm.pow_const 2)] at z
  filter_upwards [z] with p hp
  simpa [sub_eq_zero] using hp

/-- If the terms of `g` are those of `f`, shifted, multiplied by numbers of absolute value one and
in another order, the sums correspond. -/
lemma conv_move {f g : ℝ → ℂ} {H : ℝ × ℝ → ℂ} (h : Conv f H) (σ : ℤ ≃ ℤ) (i j : ℤ)
    (c : ℝ × ℝ → ℂ) (hc : ∀ p, ‖c p‖ₑ = 1)
    (e : ∀ k p, term g k p = c p * term f (σ k) (p.1 + i, p.2 + j)) :
    Conv g (fun p => c p * H (p.1 + i, p.2 + j)) := by
  intro a b
  have t : Tendsto (fun s : Finset ℤ => s.map σ.toEmbedding) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => Finset.map_subset_map.mpr h)
      fun k => ⟨{σ.symm k}, by simp⟩
  have key (s : Finset ℤ) :
      ∫⁻ p in sq (a + i) (b + j), ‖H p - ∑ k ∈ s.map σ.toEmbedding, term f k p‖ₑ^2 =
      ∫⁻ p in sq a b, ‖c p * H (p.1 + i, p.2 + j) - ∑ k ∈ s, term g k p‖ₑ^2 := by
    rw [sq_int, sq_int]
    refine lintegral_congr fun p => ?_
    rw [Finset.sum_map]
    simp only [e, Equiv.coe_toEmbedding]
    rw [← Finset.mul_sum, ← mul_sub, eNorm_mul, hc, one_mul]
    push_cast
    simp only [add_assoc]
  exact ((h (a + i) (b + j)).comp t).congr key

/-- Step 3, the first rule of (b). -/
lemma rule1 {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ p : ℝ × ℝ, ext hf (p.1 + 1, p.2) = w 1 p.2 * ext hf p := by
  have h := conv_move (g := f) (ext_conv hf) (Equiv.subRight 1) 1 0 (fun p => w (-1) p.2)
    (fun p => w_enorm _ _) fun k p => by
      simp only [term, Equiv.subRight_apply]
      rw [show p.1 + (1:ℤ) + (k - 1 : ℤ) = p.1 + k by push_cast; ring, Int.cast_zero, add_zero,
        show -k = -1 + -(k-1) by ring, w_add]
      ring
  have m : Measurable fun p : ℝ × ℝ => w (-1) p.2 * ext hf (p.1 + (1:ℤ), p.2 + (0:ℤ)) :=
    ((w_cont _).measurable.comp measurable_snd).mul ((ext_meas hf).comp (by fun_prop))
  filter_upwards [conv_unique hf.aestronglyMeasurable m.aestronglyMeasurable
    (ext_meas hf).aestronglyMeasurable h (ext_conv hf)] with p hp
  rw [← hp, ← mul_assoc, ← w_add]; simp [w_zero]

/-- Step 3, the second rule of (b). -/
lemma rule2 {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ p : ℝ × ℝ, ext hf (p.1, p.2 + 1) = ext hf p := by
  have h := conv_move (g := f) (ext_conv hf) (Equiv.refl ℤ) 0 1 (fun _ => 1) (by simp)
    fun k p => by simp only [term, w_int]; simp
  have m : Measurable fun p : ℝ × ℝ => 1 * ext hf (p.1 + (0:ℤ), p.2 + (1:ℤ)) :=
    measurable_const.mul ((ext_meas hf).comp (by fun_prop))
  filter_upwards [conv_unique hf.aestronglyMeasurable m.aestronglyMeasurable
    (ext_meas hf).aestronglyMeasurable h (ext_conv hf)] with p hp
  rw [← hp]; simp

/-- The wave `E_{m,n}(x,ξ) = e^{2πi(mx-nξ)}`. -/
def E (q : ℤ × ℤ) (p : ℝ × ℝ) : ℂ := Complex.exp (2 * π * I * (q.1 * p.1 - q.2 * p.2))

lemma E_eq (q : ℤ × ℤ) (p : ℝ × ℝ) : E q p = w q.1 p.1 * w (-q.2) p.2 := by
  rw [E, w, w, ← Complex.exp_add]; congr 1; push_cast; ring

lemma E_cont (q : ℤ × ℤ) : Continuous (E q) := by unfold E; fun_prop

/-- Step 3, part (c). -/
lemma waves {f : ℝ → ℂ} (hf : MemLp f 2 volume) (q : ℤ × ℤ) :
    ext (gab_memLp hf q) =ᵐ[volume] fun p => E q p * ext hf p := by
  have h := conv_move (g := gab f q) (ext_conv hf) (Equiv.subRight q.2) 0 0 (E q)
    (fun p => by rw [E_eq, eNorm_mul, w_enorm, w_enorm, one_mul]) fun k p => by
      simp only [term, Equiv.subRight_apply, gab, Int.cast_zero, add_zero, E_eq]
      rw [show Complex.exp (2 * π * I * q.1 * (p.1 + k : ℝ)) = w q.1 (p.1 + k) from rfl, w_int,
        show p.1 + ((k - q.2 : ℤ) : ℝ) = p.1 + k - q.2 by push_cast; ring,
        show -k = -q.2 + -(k-q.2) by ring, w_add]
      ring
  simp only [Int.cast_zero, add_zero, Prod.mk.eta] at h
  exact conv_unique (gab_memLp hf q).aestronglyMeasurable (ext_meas _).aestronglyMeasurable
    ((E_cont q).measurable.mul (ext_meas hf)).aestronglyMeasurable (ext_conv _) h

/-- Part (c) on the square. -/
lemma waves_Q {f : ℝ → ℂ} (hf : MemLp f 2 volume) (q : ℤ × ℤ) :
    Z (vec hf q) =ᵐ[Q] fun p => E q p * Z (hf.toLp f) p := by
  filter_upwards [ext_Q (gab_memLp hf q), ext_Q hf, ae_restrict_of_ae (waves hf q)] with p h1 h2 h3
  rw [← h2, ← h3, h1]; rfl

/-! ### Bounded parts of the plane -/

lemma cover {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B) :
    ∃ t : Finset (ℤ × ℤ), B ⊆ ⋃ i ∈ t, sq i.1 i.2 := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine ⟨Finset.Icc (-⌈R⌉ - 1) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉ - 1) ⌈R⌉, fun p hp => ?_⟩
  have h := hR hp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_le, abs_le] at h
  have key {x : ℝ} (h1 : -R ≤ x) (h2 : x ≤ R) : ⌈x⌉ - 1 ∈ Finset.Icc (-⌈R⌉ - 1) ⌈R⌉ := by
    rw [Finset.mem_Icc]
    have a : ⌈x⌉ ≤ ⌈R⌉ := Int.ceil_mono h2
    have b : -⌈R⌉ ≤ ⌈x⌉ := by
      have : (-(⌈R⌉:ℝ)) ≤ ⌈x⌉ := by linarith [Int.le_ceil R, Int.le_ceil x]
      exact_mod_cast this
    omega
  refine mem_iUnion₂.mpr ⟨(⌈p.1⌉ - 1, ⌈p.2⌉ - 1),
    Finset.mem_product.mpr ⟨key h.1.1 h.1.2, key h.2.1 h.2.2⟩, ?_⟩
  simp only [sq, mem_prod, mem_Ioc, Int.cast_sub, Int.cast_one]
  have := Int.ceil_lt_add_one p.1; have := Int.le_ceil p.1
  have := Int.ceil_lt_add_one p.2; have := Int.le_ceil p.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma cover_int (t : Finset (ℤ × ℤ)) {B : Set (ℝ × ℝ)} (h : B ⊆ ⋃ i ∈ t, sq i.1 i.2)
    (φ : ℝ × ℝ → ℝ≥0∞) : ∫⁻ p in B, φ p ≤ ∑ i ∈ t, ∫⁻ p in sq i.1 i.2, φ p := by
  refine (lintegral_mono_set h).trans ?_
  clear h
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

lemma bounded {f : ℝ → ℂ} (hf : MemLp f 2 volume) {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B) :
    MemLp (ext hf) 2 (volume.restrict B) ∧
      Tendsto (fun s : Finset ℤ => eLpNorm (fun p => ext hf p - ∑ k ∈ s, term f k p) 2
        (volume.restrict B)) atTop (𝓝 0) := by
  obtain ⟨t, ht⟩ := cover hB
  constructor
  · refine memLp_of_lintegral (ext_meas hf).aestronglyMeasurable (ne_top_of_le_ne_top ?_
      (cover_int t ht _))
    refine ENNReal.sum_ne_top.mpr fun i _ => ?_
    have e : ∫⁻ p in sq i.1 i.2, ‖ext hf p‖ₑ^2 = ‖Z ((sh hf i.1).toLp _)‖ₑ^2 := by
      rw [sq_int, enorm_sq']
      apply lintegral_congr_ae
      filter_upwards [ext_sq hf i.1 i.2] with p h
      rw [h]
    rw [e]; exact ENNReal.pow_ne_top eNorm_ne_top
  · have l : Tendsto (fun s : Finset ℤ => ∫⁻ p in B, ‖ext hf p - ∑ k ∈ s, term f k p‖ₑ^2)
        atTop (𝓝 0) := by
      have h := tendsto_finsetSum t fun i _ => ext_conv hf i.1 i.2
      rw [Finset.sum_const_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun s => cover_int t ht _
    have r := (ENNReal.continuous_rpow_const (y := 1/2)).continuousAt.tendsto.comp l
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at r
    refine r.congr fun s => ?_
    have m : AEStronglyMeasurable (fun p => ext hf p - ∑ k ∈ s, term f k p) (volume.restrict B) :=
      ((ext_meas hf).aestronglyMeasurable.sub
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ => term_plane hf.aestronglyMeasurable k)).restrict
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top m]
    simp

/-! ### Step 4: continuous functions that decay -/

/-- The sum of the series at each point. -/
def zak (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := ∑' k : ℤ, term f k p

/-- `f` is continuous and `|f(x)| ≤ C (1+|x|)^{-2}`. -/
def Decay (f : ℝ → ℂ) (C : ℝ) : Prop := Continuous f ∧ ∀ x, ‖f x‖ ≤ C * (1 + |x|)^(-2:ℤ)

lemma Decay.nonneg {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h.2 0)

lemma Decay.memLp {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (C^2)).mono'
    (h.1.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have p : (0:ℝ) < 1 + |x| := by positivity
  calc ‖f x‖^2 ≤ (C * (1 + |x|)^(-2:ℤ))^2 := by gcongr; exact h.2 x
    _ = C^2 * (((1 + |x|)^2)^2)⁻¹ := by
      rw [mul_pow, zpow_neg, ← inv_pow]; norm_cast
    _ ≤ C^2 * (1 + x^2)⁻¹ := by
      gcongr
      have a : 1 + x^2 ≤ (1 + |x|)^2 := by nlinarith [abs_nonneg x, sq_abs x]
      nlinarith [sq_nonneg x]

lemma decay_sum : Summable fun k : ℤ => (1 + |(k:ℝ)|)^(-2:ℤ) := by
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => 1 / (k:ℝ)^2) h ?_
  filter_upwards [(finite_singleton (0:ℤ)).compl_mem_cofinite] with k hk
  have p : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  rw [Real.norm_of_nonneg (by positivity), zpow_neg, one_div, ← sq_abs (k:ℝ)]
  refine inv_anti₀ (by positivity) ?_
  norm_cast
  gcongr
  linarith

/-- Step 4, the bound: for `|x| ≤ M` and `|k| ≥ 2M` the terms are at most `4C(1+|k|)^{-2}`. -/
lemma term_bound {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) {M : ℝ} {k : ℤ} (hk : 2 * M ≤ |(k:ℝ)|)
    {p : ℝ × ℝ} (hp : |p.1| ≤ M) : ‖term f k p‖ ≤ 4 * C * (1 + |(k:ℝ)|)^(-2:ℤ) := by
  have half : |(k:ℝ)| / 2 ≤ |p.1 + k| := by
    have := abs_sub_abs_le_abs_sub (k:ℝ) (-p.1)
    rw [abs_neg, sub_neg_eq_add, add_comm (k:ℝ)] at this
    linarith
  rw [term, norm_mul, w_norm, mul_one]
  refine (h.2 _).trans ?_
  rw [mul_comm 4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  have a : (0:ℝ) < 1 + |(k:ℝ)| := by positivity
  have b : (1 + |(k:ℝ)|)/2 ≤ 1 + |p.1 + k| := by linarith
  calc (1 + |p.1 + k|)^(-2:ℤ) ≤ ((1 + |(k:ℝ)|)/2)^(-2:ℤ) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (by positivity) (zpow_le_zpow_left₀ (by norm_num) (by positivity) b)
    _ = _ := by rw [div_zpow]; norm_num; ring

lemma zak_uniform {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) (M : ℝ) :
    TendstoUniformlyOn (fun s : Finset ℤ => fun p => ∑ k ∈ s, term f k p) (zak f) atTop
      {p | |p.1| ≤ M} := by
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually (decay_sum.mul_left (4*C)) ?_
  have fin : {k : ℤ | |(k:ℝ)| < 2 * M}.Finite := by
    refine (Set.finite_Icc (-⌈2*M⌉) ⌈2*M⌉).subset fun k hk => ?_
    have hk := abs_lt.mp (show |(k:ℝ)| < 2*M from hk)
    have := Int.le_ceil (2*M)
    constructor
    · have : (-(⌈2*M⌉:ℝ)) ≤ k := by linarith
      exact_mod_cast this
    · have : (k:ℝ) ≤ ⌈2*M⌉ := by linarith
      exact_mod_cast this
  filter_upwards [fin.compl_mem_cofinite] with k hk p hp
  exact term_bound h (not_lt.mp hk) hp

lemma term_cont {f : ℝ → ℂ} (h : Continuous f) (k : ℤ) : Continuous (term f k) :=
  (h.comp (by fun_prop)).mul ((w_cont _).comp continuous_snd)

lemma zak_cont {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) : Continuous (zak f) := by
  rw [continuous_iff_continuousAt]
  intro p
  have c := (zak_uniform h (|p.1| + 1)).continuousOn (Eventually.of_forall fun s =>
    (continuous_finsetSum s fun k _ => term_cont h.1 k).continuousOn).frequently
  refine c.continuousAt ?_
  have o : IsOpen {q : ℝ × ℝ | |q.1| < |p.1| + 1} := isOpen_lt (by fun_prop) continuous_const
  exact mem_of_superset (o.mem_nhds (by simp)) fun q hq => show |q.1| ≤ |p.1| + 1 from le_of_lt hq

/-- The sum at each point is the limit in `L²`. -/
lemma zak_ae {f : ℝ → ℂ} {C : ℝ} (h : Decay f C) (hf : MemLp f 2 volume) :
    zak f =ᵐ[volume] ext hf := by
  refine conv_unique hf.aestronglyMeasurable (zak_cont h).aestronglyMeasurable
    (ext_meas hf).aestronglyMeasurable (fun a b => ?_) (ext_conv hf)
  have u := (zak_uniform h (|(a:ℝ)| + 1)).mono (s' := sq a b) (by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, _⟩
    simp only [mem_ofPred_eq]
    rw [abs_le]
    constructor <;> cases abs_cases (a:ℝ) <;> linarith)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨δ, d0, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ^ 2 ≤ ε := by
    have c : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal).tendsto 0
      simp only [Function.comp_apply, ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((ENNReal.tendsto_nhds_zero.mp c ε he).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u δ d0] with s hs
  calc ∫⁻ p in sq a b, ‖zak f p - ∑ k ∈ s, term f k p‖ₑ^2
      ≤ ∫⁻ p in sq a b, ε := by
        refine setLIntegral_mono' (sq_meas a b) fun p hp => le_trans ?_ hd
        gcongr
        rw [← ofReal_norm, ← dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (hs p hp).le
    _ = ε := by rw [sq_int, lintegral_const, measure_univ, mul_one]

/-- ana.wavelets.zak.proof. The map `Z` from `L²(ℝ)` onto `L²(Q)`, `Q = [0,1]²`, linear and
preserving the norm, with (a) the series, (b) the sum on the whole plane and its two rules,
(c) the shifted waves, and (d) continuous functions that decay. -/
theorem zakTransform :
    ∃ Z : L2 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)),
      ∀ (f : ℝ → ℂ) (hf : MemLp f 2 volume),
        (∃ h : ∀ k : ℤ, MemLp (fun p : ℝ × ℝ => f (p.1 + k) * Complex.exp (-(2 * π * I * k * p.2))) 2
            (volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)),
          HasSum (fun k => (h k).toLp _) (Z (hf.toLp f))) ∧
        (∃ F : ℝ × ℝ → ℂ, Measurable F ∧
          F =ᵐ[volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)] Z (hf.toLp f) ∧
          (∀ B : Set (ℝ × ℝ), Bornology.IsBounded B → MemLp F 2 (volume.restrict B) ∧
            Tendsto (fun s : Finset ℤ => eLpNorm (fun p =>
              F p - ∑ k ∈ s, f (p.1 + k) * Complex.exp (-(2 * π * I * k * p.2))) 2
              (volume.restrict B)) atTop (𝓝 0)) ∧
          (∀ᵐ p : ℝ × ℝ, F (p.1 + 1, p.2) = Complex.exp (2 * π * I * p.2) * F p) ∧
          (∀ᵐ p : ℝ × ℝ, F (p.1, p.2 + 1) = F p)) ∧
        (∀ m n : ℤ, Z (vec hf (m, n)) =ᵐ[volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)]
          fun p => Complex.exp (2 * π * I * (m * p.1 - n * p.2)) * Z (hf.toLp f) p) ∧
        (∀ C : ℝ, Continuous f → (∀ x, ‖f x‖ ≤ C * (1 + |x|)^(-2:ℤ)) →
          ∃ F : ℝ × ℝ → ℂ, Continuous F ∧
            F =ᵐ[volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)] Z (hf.toLp f) ∧
            ∀ B : Set (ℝ × ℝ), Bornology.IsBounded B → TendstoUniformlyOn (fun s : Finset ℤ =>
              fun p => ∑ k ∈ s, f (p.1 + k) * Complex.exp (-(2 * π * I * k * p.2))) F atTop B) := by
  have te (f : ℝ → ℂ) (k : ℤ) : (fun p : ℝ × ℝ => f (p.1 + k) *
      Complex.exp (-(2 * π * I * k * p.2))) = term f k := by
    funext p; rw [term, w]; congr 2; push_cast; ring
  have te' (f : ℝ → ℂ) (k : ℤ) (p : ℝ × ℝ) : f (p.1 + k) *
      Complex.exp (-(2 * π * I * k * p.2)) = term f k p := congrFun (te f k) p
  have w1 (x : ℝ) : Complex.exp (2 * π * I * x) = w 1 x := by simp [w]
  refine ⟨Z, fun f hf => ⟨?_, ⟨ext hf, ext_meas hf, ext_Q hf, fun B hB => ?_, ?_, rule2 hf⟩,
    fun m n => waves_Q hf (m, n), fun C c d => ⟨zak f, zak_cont ⟨c, d⟩, ?_, fun B hB => ?_⟩⟩⟩
  · simp only [te]; exact ⟨term_memLp hf, Z_hasSum hf⟩
  · simp only [te']; exact bounded hf hB
  · simp only [w1]; exact rule1 hf
  · have h : zak f =ᵐ[Q] ext hf := ae_restrict_of_ae (zak_ae ⟨c, d⟩ hf)
    exact h.trans (ext_Q hf)
  · simp only [te']
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    refine (zak_uniform ⟨c, d⟩ R).mono fun p hp => ?_
    have h := hR hp
    rw [mem_closedBall_zero_iff] at h
    exact (norm_fst_le p).trans h

end
end Arche.Lessons.Wavelets.Zak
