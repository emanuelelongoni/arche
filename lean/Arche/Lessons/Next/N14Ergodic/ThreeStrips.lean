import Arche.Lessons.Next.N14Ergodic.Dough

/-! `x.ana.orbit-means.three-strips.solution`: dough that is cut into `k` strips, and dough that is
not pressed. Steps 2 to 4 of the proof for two strips are taken from `Dough`, as the prose says. -/

open MeasureTheory Filter Topology Set

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.ThreeStrips
open Dough

/-! ### Part (a) -/

/-- The strip number `i` begins at `t p i`, the sum of the widths before it. -/
def t {k : ℕ} (p : Fin k → ℝ) (i : Fin k) : ℝ := ∑ j ∈ Finset.Iio i, p j

/-- The map: on `t_i ≤ x < t_i + p_i` it is `((x - t_i) / p_i, t_i + p_i y)`. -/
def IsStrips {k : ℕ} (p : Fin k → ℝ) (T : Q → Q) : Prop :=
  ∀ (i : Fin k) (z : Q), t p i ≤ z.1 → (z.1 : ℝ) < t p i + p i →
    ((T z).1 : ℝ) = (z.1 - t p i) / p i ∧ ((T z).2 : ℝ) = t p i + p i * z.2

variable {k : ℕ} {p : Fin k → ℝ}

lemma t_add (i : Fin k) : t p i + p i = ∑ j ∈ Finset.Iic i, p j := by
  rw [t, ← Finset.insert_Iio, Finset.sum_insert (by simp), add_comm]

lemma t_le (hp : ∀ i, 0 < p i) {i j : Fin k} (h : i < j) : t p i + p i ≤ t p j := by
  rw [t_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun l hl => Finset.mem_Iio.2 ((Finset.mem_Iic.1 hl).trans_lt h)) fun l _ _ => (hp l).le

/-- The strip number `i`. -/
def strip (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (i : Fin k) : Strip where
  t := t p i
  p := p i
  ht := Finset.sum_nonneg fun j _ => (hp j).le
  hp := hp i
  hs := by
    rw [t_add, ← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => (hp l).le

/-- The strips cover the interval: take the last one that begins at `x` or before. -/
lemma cover (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (x : I) : ∃ i, x ∈ (strip hp h1 i).J := by
  have ne : (Finset.univ.filter fun i : Fin k => t p i ≤ x).Nonempty := by
    have : NeZero k := ⟨by rintro rfl; simp at h1⟩
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have : t p 0 = 0 := Finset.sum_eq_zero fun j hj => absurd (Finset.mem_Iio.1 hj) (by simp)
    rw [this]; exact x.2.1
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id ne
  refine ⟨i, (Finset.mem_filter.1 hi).2, ?_⟩
  by_contra! hx
  change t p i + p i ≤ x at hx
  by_cases hl : (i : ℕ) + 1 < k
  · let j : Fin k := ⟨i + 1, hl⟩
    have e : t p j = t p i + p i := by
      rw [t_add, t]
      congr 1
      ext l
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, j]
      omega
    have := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ hx⟩)
    simp only [id, Fin.le_def, j] at this
    omega
  · have e : t p i + p i = 1 := by
      rw [t_add, ← h1]
      congr 1
      ext l
      simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
      omega
    linarith [x.2.2]

lemma disjoint (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    Pairwise (Function.onFun Disjoint fun i => (strip hp h1 i).J) := by
  have aux {i j : Fin k} (h : i < j) : Disjoint (strip hp h1 i).J (strip hp h1 j).J :=
    disjoint_left.2 fun x hx hy => absurd (hx.2.trans_le (t_le hp h)) hy.1.not_gt
  intro i j h
  exact (lt_or_gt_of_ne h).elim aux fun h => (aux h).symm

lemma isStrips_iff (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (T : Q → Q) :
    IsStrips p T ↔ ∀ i, (strip hp h1 i).LinearOn T := by
  refine forall_congr' fun i => forall_congr' fun z => ?_
  constructor
  · intro h hz
    obtain ⟨a, b⟩ := h hz.1 hz.2
    exact Prod.ext (Subtype.ext (a.trans ((strip hp h1 i).stretch_coe hz).symm)) (Subtype.ext b)
  · intro h a b
    rw [h ⟨a, b⟩]
    exact ⟨(strip hp h1 i).stretch_coe ⟨a, b⟩, rfl⟩

/-- Step 1: the map preserves area, since it keeps the area of the rectangles in each strip. -/
lemma preserves (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {T : Q → Q}
    (hT : ∀ i, (strip hp h1 i).LinearOn T) : MeasurePreserving T volume volume := by
  let S (i : Fin k) : Set Q := {z | z.1 ∈ (strip hp h1 i).J}
  have mS (i : Fin k) : MeasurableSet (S i) := measurable_fst (strip hp h1 i).measurableSet_J
  have cS (A : Set Q) : A = ⋃ i, A ∩ S i := by
    ext z
    simpa [S] using fun _ => cover hp h1 z.1
  have mT : Measurable T := by
    intro U hU
    rw [cS (T ⁻¹' U)]
    refine MeasurableSet.iUnion fun i => ?_
    have := (mS i).subtype_image ((strip hp h1 i).measurable_on (hT i) hU)
    convert this using 1
    ext z
    simp [S, and_comm, Set.domRestrict]
  refine ⟨mT, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have dS : Pairwise (Function.onFun Disjoint fun i => T ⁻¹' (A ×ˢ B) ∩ S i) := fun i j h =>
    disjoint_left.2 fun z hz hw => disjoint_left.1 (disjoint hp h1 h) hz.2 hw.2
  have cB : B = ⋃ i, B ∩ (strip hp h1 i).J := by
    ext y
    simpa using fun _ => cover hp h1 y
  have dB : Pairwise (Function.onFun Disjoint fun i => B ∩ (strip hp h1 i).J) := fun i j h =>
    disjoint_left.2 fun z hz hw => disjoint_left.1 (disjoint hp h1 h) hz.2 hw.2
  rw [Measure.map_apply mT (hA.prod hB), ← Measure.volume_eq_prod, cS (T ⁻¹' _),
    measure_iUnion dS fun i => (mT (hA.prod hB)).inter (mS i)]
  conv_rhs => rw [cB, measure_iUnion dB fun i => hB.inter (strip hp h1 i).measurableSet_J]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (strip hp h1 i).area (hT i) A B

/-- All of part (a). -/
theorem many_strips (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hk : 2 ≤ k) :
    (∃! T : Q → Q, IsStrips p T) ∧ ∀ T : Q → Q, IsStrips p T →
      Function.Bijective T ∧ MeasurePreserving T volume volume ∧ Ergodic T volume := by
  choose i hi using cover hp h1
  refine ⟨⟨fun z => ((strip hp h1 (i z.1)).stretch z.1, (strip hp h1 (i z.1)).press z.2),
    (isStrips_iff hp h1 _).2 fun j z hz => ?_, fun T hT => ?_⟩, fun T hT => ?_⟩
  · have : i z.1 = j := by
      by_contra h
      exact disjoint_left.1 (disjoint hp h1 h) (hi z.1) hz
    simp only [this]
  · funext z
    exact (isStrips_iff hp h1 T).1 hT _ z (hi z.1)
  have lin := (isStrips_iff hp h1 T).1 hT
  have rev (z : Q) : mirror T (T z) = z := (strip hp h1 _).back (lin _) (hi z.1)
  have pres := preserves hp h1 lin
  -- the largest width `q` is smaller than `1`, because there are two strips
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max p
  have q1 : p m < 1 := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨j, hj⟩ := exists_ne m
    have : p j + p m ≤ ∑ i, p i := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => (hp l).le
    linarith [hp j]
  have near : Nearer T (p m) := fun z w hzw => by
    have := (strip hp h1 (i z.1)).nearer (lin _) (hi z.1) hzw
    exact ⟨this.1, this.2.trans_le (mul_le_mul_of_nonneg_right (hm _) dist_nonneg)⟩
  refine ⟨⟨Function.LeftInverse.injective rev, fun z => ⟨mirror T z, ?_⟩⟩, pres,
    ergodic pres rev (hp m).le q1 near⟩
  have := congrArg Prod.swap (rev z.swap)
  simpa [mirror] using this

/-! ### Part (b) -/

/-- Doubling modulo `1` on `[0,1)`. -/
def double (x : I) : I := ⟨Int.fract (2 * (x : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `R(x,y) = (2x - ⌊2x⌋, y)`. -/
def R (z : Q) : Q := (double z.1, z.2)

/-- Doubling preserves length: each half is stretched to the full width. -/
lemma double_preserves : MeasurePreserving double volume volume := by
  let l : Strip := ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num⟩
  let r : Strip := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num⟩
  have hl {x : I} (hx : x ∈ l.J) : l.stretch x = double x := by
    apply Subtype.ext
    have h2 : (x : ℝ) < 0 + 1 / 2 := hx.2
    rw [l.stretch_coe hx]
    simp only [double, l]
    rw [Int.fract_eq_self.2 ⟨by linarith [x.2.1], by linarith⟩]
    ring
  have hr {x : I} (hx : x ∈ r.J) : r.stretch x = double x := by
    apply Subtype.ext
    have h1 : 1 / 2 ≤ (x : ℝ) := hx.1
    rw [r.stretch_coe hx]
    simp only [double, r]
    rw [← Int.fract_sub_one, Int.fract_eq_self.2 ⟨by linarith, by linarith [x.2.2]⟩]
    ring
  have rJ : r.J = l.Jᶜ := by
    ext x
    simp only [Strip.J, l, r, mem_ofPred_eq, mem_compl_iff, not_and, not_lt]
    exact ⟨fun h _ => by linarith [h.1], fun h => ⟨by linarith [h x.2.1], by linarith [x.2.2]⟩⟩
  refine ⟨Measurable.subtype_mk
    (measurable_fract.comp (measurable_const.mul measurable_subtypeVal)), ?_⟩
  ext A hA
  have m : Measurable double := Measurable.subtype_mk
    (measurable_fract.comp (measurable_const.mul measurable_subtypeVal))
  have el : double ⁻¹' A ∩ l.J = l.J ∩ l.stretch ⁻¹' A := by
    ext x
    rw [inter_comm, mem_inter_iff, mem_inter_iff]
    exact and_congr_right fun hx => by rw [mem_preimage, mem_preimage, hl hx]
  have er : double ⁻¹' A \ l.J = r.J ∩ r.stretch ⁻¹' A := by
    rw [sdiff_eq, ← rJ]
    ext x
    rw [inter_comm, mem_inter_iff, mem_inter_iff]
    exact and_congr_right fun hx => by rw [mem_preimage, mem_preimage, hr hx]
  rw [Measure.map_apply m hA, ← measure_inter_add_sdiff _ l.measurableSet_J, el, er, l.width,
    r.width, ← add_mul, ← ENNReal.ofReal_add (by norm_num [l]) (by norm_num [r])]
  norm_num [l, r]

/-- By Fubini `R` preserves area, because for each fixed `y` it is doubling. -/
lemma R_preserves : MeasurePreserving R volume volume := by
  have mR : Measurable R := (double_preserves.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨mR, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply mR hA, Measure.volume_eq_prod, Measure.prod_apply_symm (mR hA),
    Measure.prod_apply_symm hA]
  refine lintegral_congr fun y => ?_
  exact double_preserves.measure_preimage (measurable_prodMk_right hA).nullMeasurableSet

lemma R_iterate (n : ℕ) (z : Q) : (R^[n] z).2 = z.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', R, ih]

/-- The half `y < 1/2`. -/
def half : Set Q := {z | (z.2 : ℝ) < 1 / 2}

lemma half_area : volume half = 1 / 2 := by
  let l : Strip := ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num⟩
  have e : half = univ ×ˢ l.J := by
    ext z
    simp only [half, Strip.J, l, mem_ofPred_eq, mem_prod, mem_univ, true_and, zero_add]
    exact ⟨fun h => ⟨z.2.2.1, h⟩, fun h => h.2⟩
  have h := l.width univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at h
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, measure_univ, one_mul, h]
  simp only [l]
  rw [ENNReal.ofReal_div_of_pos two_pos]
  simp

/-- x.ana.orbit-means.three-strips.solution. (a) The formula describes one map; it is a bijection,
preserves area and is ergodic. (b) `R` preserves area and is not ergodic: the half `y < 1/2` is equal
to its preimage and has the area `1/2`. The second step fails in two ways: points on one vertical
line keep their distance, so that averages over the future depend on `y`; and `R` has no inverse. -/
theorem three_strips :
    (∀ (k : ℕ) (p : Fin k → ℝ), 2 ≤ k → (∀ i, 0 < p i) → ∑ i, p i = 1 →
      (∃! T : Q → Q, IsStrips p T) ∧ ∀ T : Q → Q, IsStrips p T →
        Function.Bijective T ∧ MeasurePreserving T volume volume ∧ Ergodic T volume) ∧
    MeasurePreserving R volume volume ∧
    (MeasurableSet half ∧ R ⁻¹' half = half ∧ volume half = 1 / 2 ∧ ¬ Ergodic R volume) ∧
    (∀ (z w : Q), z.1 = w.1 → ∀ n, dist (R^[n] z) (R^[n] w) = dist z w) ∧
    (∃ f : Q → ℝ, UniformContinuous f ∧ ∀ z w : Q, z.1 = w.1 → upper R f z = upper R f w → z = w) ∧
    ¬ Function.Injective R := by
  have mh : MeasurableSet half :=
    measurableSet_lt (measurable_subtypeVal.comp measurable_snd) measurable_const
  refine ⟨fun k p hk hp h1 => many_strips hp h1 hk, R_preserves, ⟨mh, rfl, half_area, fun h => ?_⟩,
    fun z w h n => ?_, ⟨fun z => z.2, ?_, fun z w h1 h2 => ?_⟩, fun h => ?_⟩
  · have inv : R ⁻¹' half =ᵐ[volume] half := by rw [show R ⁻¹' half = half from rfl]
    rcases h.toPreErgodic.prob_eq_zero_or_one mh.nullMeasurableSet inv with h | h <;>
      · rw [half_area] at h
        simp at h
  · have h1 : (R^[n] z).1 = (R^[n] w).1 := by
      induction n with
      | zero => exact h
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', R, R, ih]
    rw [Prod.dist_eq, Prod.dist_eq, R_iterate, R_iterate, h1, h, dist_self, dist_self]
  · exact uniformContinuous_subtypeVal.comp uniformContinuous_snd
  · have e (z : Q) : upper R (fun z => (z.2 : ℝ)) z = z.2 := by
      refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      simp only [Arche.Lessons.Ergodic.Birkhoff.mean, birkhoffSum, R_iterate, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [e, e] at h2
    exact Prod.ext h1 (Subtype.ext h2)
  · let a : I := ⟨0, by norm_num, by norm_num⟩
    let b : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have : R (a, a) = R (b, a) := Prod.ext (Subtype.ext (by simp [R, double, a, b])) rfl
    have := congrArg (fun z : Q => (z.1 : ℝ)) (h this)
    norm_num [a, b] at this

end Arche.Lessons.Next.N14Ergodic.ThreeStrips
