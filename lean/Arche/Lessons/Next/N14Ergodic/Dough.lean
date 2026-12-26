import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

/-! `ana.orbit-means.dough.proof`: the unit square is stretched, cut and stacked. The averages over
the future depend only on `x`, those over the past only on `y`, and they are equal almost everywhere.
Steps 2, 3 and 4 are stated for every map that keeps the area, brings points with the same `x`
nearer, and has its mirror image as inverse; so they serve several strips too. -/

open MeasureTheory Filter Topology Set
open scoped Pointwise
open Arche.Lessons.Ergodic.Birkhoff (mean birkhoff)

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Dough

/-- The interval `[0,1)`. -/
abbrev I := Set.Ico (0 : ℝ) 1

/-- The square `[0,1) × [0,1)`; its `volume` is the area. -/
abbrev Q := I × I

attribute [scoped instance] Measure.Subtype.measureSpace

instance : IsProbabilityMeasure (volume : Measure I) := ⟨by
  rw [← volume_image_subtypeVal measurableSet_Ico, image_univ, Subtype.range_coe]; simp⟩

instance : IsProbabilityMeasure (volume : Measure Q) :=
  inferInstanceAs (IsProbabilityMeasure ((volume : Measure I).prod volume))

instance : LocallyCompactSpace I :=
  (isLocallyClosed_Ico : IsLocallyClosed (Set.Ico (0 : ℝ) 1)).locallyCompactSpace

/-! ### Step 1: one strip -/

/-- A strip that begins at `t` and has the width `p`. -/
structure Strip where
  t : ℝ
  p : ℝ
  ht : 0 ≤ t
  hp : 0 < p
  hs : t + p ≤ 1

namespace Strip
variable (s : Strip)

/-- The places in the strip. -/
def J : Set I := {x | s.t ≤ x ∧ (x : ℝ) < s.t + s.p}

lemma measurableSet_J : MeasurableSet s.J :=
  (measurableSet_le measurable_const measurable_subtypeVal).inter
    (measurableSet_lt measurable_subtypeVal measurable_const)

open Classical in
/-- The width of the strip is stretched to the full width. -/
def stretch (x : I) : I :=
  if h : x ∈ s.J then ⟨(x - s.t) / s.p, div_nonneg (sub_nonneg.2 h.1) s.hp.le,
    (div_lt_one s.hp).2 (by linarith [h.2])⟩ else x

/-- The full height is pressed to the height of the strip. -/
def press (y : I) : I := ⟨s.t + s.p * y, by have := s.ht; have := s.hp; have := y.2.1; positivity, by
  have := mul_lt_mul_of_pos_left y.2.2 s.hp; linarith [s.hs]⟩

lemma stretch_coe {x : I} (h : x ∈ s.J) : (s.stretch x : ℝ) = (x - s.t) / s.p := by
  simp [stretch, h]

lemma press_mem (y : I) : s.press y ∈ s.J := by
  have := mul_lt_mul_of_pos_left y.2.2 s.hp
  have := mul_nonneg s.hp.le y.2.1
  constructor <;> simp only [press] <;> linarith

lemma press_stretch {x : I} (h : x ∈ s.J) : s.press (s.stretch x) = x := by
  apply Subtype.ext
  have := s.hp.ne'
  simp only [press, s.stretch_coe h]
  field_simp
  ring

lemma stretch_press (y : I) : s.stretch (s.press y) = y := by
  apply Subtype.ext
  have := s.hp.ne'
  rw [s.stretch_coe (s.press_mem y)]
  simp only [press]
  field_simp
  ring

lemma measurable_press : Measurable s.press :=
  Measurable.subtype_mk (measurable_const.add (measurable_const.mul measurable_subtypeVal))

/-- The widths are divided by `p`. -/
lemma width (A : Set I) : volume (s.J ∩ s.stretch ⁻¹' A) = ENNReal.ofReal s.p * volume A := by
  have e : ((↑) : I → ℝ) '' (s.J ∩ s.stretch ⁻¹' A) = s.t +ᵥ (s.p • (((↑) : I → ℝ) '' A) : Set ℝ) := by
    ext r
    simp only [mem_image, mem_inter_iff, mem_preimage, Set.mem_vadd_set, Set.mem_smul_set,
      vadd_eq_add, smul_eq_mul]
    constructor
    · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨_, hA, rfl⟩, rfl⟩, congrArg Subtype.val (s.press_stretch hx)⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨s.press y, ⟨s.press_mem y, by rwa [s.stretch_press]⟩, rfl⟩
  rw [← volume_image_subtypeVal measurableSet_Ico, e, measure_vadd,
    Measure.addHaar_smul, volume_image_subtypeVal measurableSet_Ico]
  simp [abs_of_pos s.hp]

/-- The heights are multiplied by `p`. -/
lemma height (B : Set I) : ENNReal.ofReal s.p * volume (s.press ⁻¹' B) = volume (B ∩ s.J) := by
  rw [← s.width]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h, hB⟩
    exact ⟨by rwa [s.press_stretch h] at hB, h⟩
  · rintro ⟨hB, h⟩
    exact ⟨h, by rwa [s.press_stretch h]⟩

/-- `T` is linear on the standing strip: it divides the widths by `p`, multiplies the heights by
`p`, and puts the strip on the lying strip. -/
def LinearOn (T : Q → Q) : Prop :=
  ∀ z : Q, z.1 ∈ s.J → T z = (s.stretch z.1, s.press z.2)

lemma measurable_on {T : Q → Q} (hT : s.LinearOn T) :
    Measurable (({z : Q | z.1 ∈ s.J}).domRestrict T) := by
  have hJ (z : {z : Q | z.1 ∈ s.J}) : z.1.1 ∈ s.J := z.2
  have : ({z : Q | z.1 ∈ s.J}).domRestrict T = fun z => ((⟨(z.1.1 - s.t) / s.p,
      div_nonneg (sub_nonneg.2 (hJ z).1) s.hp.le,
      (div_lt_one s.hp).2 (by linarith [(hJ z).2])⟩ : I), s.press z.1.2) := by
    funext z
    exact (hT z.1 (hJ z)).trans (Prod.ext (Subtype.ext (s.stretch_coe (hJ z))) rfl)
  rw [this]
  refine Measurable.prodMk (Measurable.subtype_mk ?_) (s.measurable_press.comp (by fun_prop))
  fun_prop

/-- So the area of each rectangle in the strip is kept: the part of the preimage of `A × B` in the
standing strip has the area of the part of `A × B` in the lying strip. -/
lemma area {T : Q → Q} (hT : s.LinearOn T) (A B : Set I) :
    volume (T ⁻¹' (A ×ˢ B) ∩ {z | z.1 ∈ s.J}) = volume A * volume (B ∩ s.J) := by
  have e : T ⁻¹' (A ×ˢ B) ∩ {z | z.1 ∈ s.J} = (s.J ∩ s.stretch ⁻¹' A) ×ˢ (s.press ⁻¹' B) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod]
    constructor
    · rintro ⟨h, hz⟩
      rw [hT z hz] at h
      exact ⟨⟨hz, h.1⟩, h.2⟩
    · rintro ⟨⟨hz, h1⟩, h2⟩
      rw [hT z hz]
      exact ⟨⟨h1, h2⟩, hz⟩
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, s.width, ← s.height]
  ring

/-- The mirror image of `T` takes back what `T` does on the strip. -/
lemma back {T : Q → Q} (hT : s.LinearOn T) {z : Q} (hz : z.1 ∈ s.J) :
    (T (T z).swap).swap = z := by
  rw [hT z hz, hT _ (s.press_mem z.2)]
  simp [s.press_stretch hz, s.stretch_press]

/-- Two points of the strip with the same `x`: their images have the same first coordinate, and the
distance is multiplied by `p`. -/
lemma nearer {T : Q → Q} (hT : s.LinearOn T) {z w : Q} (hz : z.1 ∈ s.J) (h : z.1 = w.1) :
    (T z).1 = (T w).1 ∧ dist (T z).2 (T w).2 = s.p * dist z.2 w.2 := by
  rw [hT z hz, hT w (h ▸ hz), h]
  refine ⟨rfl, ?_⟩
  simp only [Subtype.dist_eq, press, Real.dist_eq]
  rw [← abs_of_pos s.hp, ← abs_mul, abs_of_pos s.hp]
  ring_nf

end Strip

/-! ### Step 2: the average over the future depends only on `x` -/

/-- Points on one vertical line stay on one vertical line, and come nearer by the factor `q`. -/
def Nearer (T : Q → Q) (q : ℝ) : Prop :=
  ∀ z w : Q, z.1 = w.1 → (T z).1 = (T w).1 ∧ dist (T z).2 (T w).2 ≤ q * dist z.2 w.2

/-- The upper limit of the averages of `f` along the orbit of `z`. -/
def upper (T : Q → Q) (f : Q → ℝ) (z : Q) : ℝ := limsup (mean T f z) atTop

/-- The map with `x` and `y` exchanged. -/
def mirror (T : Q → Q) : Q → Q := fun z => (T z.swap).swap

variable {T : Q → Q} {q : ℝ} {f : Q → ℝ}

lemma dist_le_pow (h0 : 0 ≤ q) (h : Nearer T q) {z w : Q} (hzw : z.1 = w.1) (n : ℕ) :
    dist (T^[n] z) (T^[n] w) ≤ q ^ n := by
  have key : (T^[n] z).1 = (T^[n] w).1 ∧ dist (T^[n] z).2 (T^[n] w).2 ≤ q ^ n := by
    induction n with
    | zero =>
      refine ⟨hzw, ?_⟩
      simp only [Function.iterate_zero, id, pow_zero, Subtype.dist_eq, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [z.2.2.1, z.2.2.2, w.2.2.1, w.2.2.2]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨(h _ _ ih.1).1, (h _ _ ih.1).2.trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih.2 h0
  rw [Prod.dist_eq, key.1, dist_self]
  exact max_le (pow_nonneg h0 n) key.2

lemma abs_mean_le {C : ℝ} (hC : ∀ z, |f z| ≤ C) (z : Q) (n : ℕ) : |mean T f z n| ≤ C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC z)
  rw [mean, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ n.cast_nonneg C0 ?_
  calc |birkhoffSum T f n z| ≤ ∑ i ∈ Finset.range n, |f (T^[i] z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, C := Finset.sum_le_sum fun i _ => hC _
    _ = C * n := by simp [mul_comm]

lemma upper_le {C : ℝ} (hC : ∀ z, |f z| ≤ C) {z w : Q}
    (h : Tendsto (fun n => mean T f z n - mean T f w n) atTop (𝓝 0)) :
    upper T f z ≤ upper T f w := by
  have bd (z : Q) : IsBoundedUnder (· ≤ ·) atTop (mean T f z) :=
    isBoundedUnder_of ⟨C, fun n => (abs_le.1 (abs_mean_le hC z n)).2⟩
  have cb (z : Q) : IsBoundedUnder (· ≥ ·) atTop (mean T f z) :=
    isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (abs_mean_le hC z n)).1⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  refine limsup_le_of_le (cb z).isCoboundedUnder_le ?_
  filter_upwards [eventually_lt_of_limsup_lt (show upper T f w < upper T f w + ε / 2 by linarith)
    (bd w), (tendsto_order.1 h).2 (ε / 2) (by linarith)] with n h1 h2
  linarith

/-- `f⁺` depends only on `x`. -/
theorem upper_eq (h0 : 0 ≤ q) (h1 : q < 1) (h : Nearer T q) (hf : UniformContinuous f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) {z w : Q} (hzw : z.1 = w.1) : upper T f z = upper T f w := by
  have key {z w : Q} (hzw : z.1 = w.1) :
      Tendsto (fun n => mean T f z n - mean T f w n) atTop (𝓝 0) := by
    have d : Tendsto (fun n => f (T^[n] z) - f (T^[n] w)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε he => ?_
      obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.1 hf ε he
      filter_upwards [(tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)).2 δ hd]
        with n hn
      rw [dist_zero_right, ← dist_eq_norm]
      exact hδ ((dist_le_pow h0 h hzw n).trans_lt hn)
    refine d.cesaro.congr fun n => ?_
    simp only [mean, birkhoffSum, Finset.sum_sub_distrib]
    ring
  exact le_antisymm (upper_le hC (key hzw)) (upper_le hC (key hzw.symm))

lemma upper_mirror (T : Q → Q) (f : Q → ℝ) (z : Q) :
    upper (mirror T) f z = upper T (f ∘ Prod.swap) z.swap := by
  have e (n : ℕ) : (mirror T)^[n] z = (T^[n] z.swap).swap := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have : mean (mirror T) f z = mean T (f ∘ Prod.swap) z.swap := by
    funext n
    simp only [mean, birkhoffSum, e, Function.comp_apply]
  rw [upper, upper, this]

/-- `f⁻` depends only on `y`: the same argument with `x` and `y` exchanged. -/
theorem lower_eq (h0 : 0 ≤ q) (h1 : q < 1) (h : Nearer T q) (hf : UniformContinuous f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) {z w : Q} (hzw : z.2 = w.2) :
    upper (mirror T) f z = upper (mirror T) f w := by
  rw [upper_mirror, upper_mirror]
  exact upper_eq h0 h1 h (hf.comp uniformContinuous_swap) (fun z => hC z.swap) hzw

/-! ### Step 3: both are equal to one constant almost everywhere -/

section projection
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T S : X → X}

/-- The operator `g ↦ g ∘ T` on `L²`. -/
def op (ht : MeasurePreserving T μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ T ht).toContinuousLinearMap

/-- The functions `g` with `g ∘ T = g`. -/
abbrev fixed (ht : MeasurePreserving T μ μ) := (op ht).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)

omit [IsProbabilityMeasure μ] in
/-- A map and its inverse have the same fixed functions. -/
lemma fixed_inverse (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (h1 : ∀ x, T (S x) = x) (h2 : ∀ x, S (T x) = x) : fixed ht = fixed hs := by
  have aux {F G : X → X} (hf : MeasurePreserving F μ μ) (hg : MeasurePreserving G μ μ)
      (e : ∀ x, F (G x) = x) : fixed hf ≤ fixed hg := by
    intro f h
    have a : ⇑(op hf f) =ᵐ[μ] f ∘ F := Lp.coeFn_compMeasurePreserving f hf
    rw [show op hf f = f from h] at a
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving f hg).trans ?_)
    filter_upwards [hg.quasiMeasurePreserving.ae_eq_comp a] with x hx
    simpa [Function.comp_def, e] using hx
  exact le_antisymm (aux ht hs h1) (aux hs ht h2)

/-- By Birkhoff's theorem the averages converge almost everywhere, and by the mean ergodic theorem
they converge in `L²` to the projection. So the limit is the projection. -/
lemma limit_is_projection (ht : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 ((fixed ht).starProjection (hf.toLp f) x)) := by
  have b : ‖op ht‖ ≤ 1 := (op ht).opNorm_le_bound zero_le_one fun z => by simp [op]
  obtain ⟨φ, hφ, hp⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((op ht).tendsto_birkhoffAverage_orthogonalProjection b (hf.toLp f))).exists_seq_tendsto_ae
  have iter (n : ℕ) : ⇑((op ht)^[n] (hf.toLp f)) =ᵐ[μ] f ∘ T^[n] := by
    induction n with
    | zero => exact hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ T]
      exact (Lp.coeFn_compMeasurePreserving _ ht).trans (ht.quasiMeasurePreserving.ae_eq_comp ih)
  have link (n : ℕ) :
      ∀ᵐ x ∂μ, birkhoffAverage ℝ (op ht) id n (hf.toLp f) x = mean T f x n := by
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (birkhoffSum (op ht) id n (hf.toLp f)),
      Lp.coeFn_fun_finsetSum (Finset.range n) (fun i => (op ht)^[i] (hf.toLp f)),
      ae_all_iff.2 iter] with x hx hy hz
    unfold birkhoffAverage
    rw [hx, Pi.smul_apply]
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (op ht)^[i] (hf.toLp f)) x = _
    rw [hy, mean, div_eq_inv_mul]
    exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => hz i)
  obtain ⟨g, hg, -⟩ := birkhoff ht (hf.integrable one_le_two)
  filter_upwards [hp, ae_all_iff.2 link, hg] with x hx he hy
  simp_rw [he] at hx
  exact (tendsto_nhds_unique (hy.comp hφ.tendsto_atTop) hx) ▸ hy

end projection

lemma mirror_preserves (ht : MeasurePreserving T volume volume) :
    MeasurePreserving (mirror T) volume volume :=
  (Measure.measurePreserving_swap (μ := (volume : Measure I)) (ν := volume)).comp
    (ht.comp (Measure.measurePreserving_swap (μ := (volume : Measure I)) (ν := volume)))

/-- The projection of `f` to the fixed functions is constant. -/
theorem projection_constant (ht : MeasurePreserving T volume volume)
    (rev : ∀ z, mirror T (T z) = z) (h0 : 0 ≤ q) (h1 : q < 1) (h : Nearer T q)
    (hf : UniformContinuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hL : MemLp f 2 (volume : Measure Q)) :
    ∃ c : ℝ, ∀ᵐ z ∂(volume : Measure Q), (fixed ht).starProjection (hL.toLp f) z = c := by
  have rev' (z : Q) : T (mirror T z) = z := by
    have := congrArg Prod.swap (rev z.swap)
    simpa [mirror] using this
  have hs := mirror_preserves ht
  have plus : ∀ᵐ z, upper T f z = (fixed ht).starProjection (hL.toLp f) z := by
    filter_upwards [limit_is_projection ht hL] with z hz using hz.limsup_eq
  have minus : ∀ᵐ z, upper (mirror T) f z = (fixed ht).starProjection (hL.toLp f) z := by
    have cong (K L : Submodule ℝ (Lp ℝ 2 (volume : Measure Q))) [K.HasOrthogonalProjection]
        [L.HasOrthogonalProjection] (e : K = L) : K.starProjection = L.starProjection := by
      subst L; rfl
    rw [cong _ _ (fixed_inverse ht hs rev' rev)]
    filter_upwards [limit_is_projection hs hL] with z hz using hz.limsup_eq
  have eq : ∀ᵐ z, upper T f z = upper (mirror T) f z := by
    filter_upwards [plus, minus] with z h1 h2 using h1.trans h2.symm
  -- Fubini gives one `y₀` that serves almost all `x`
  have eq' : ∀ᵐ y : I, ∀ᵐ x : I, upper T f (x, y) = upper (mirror T) f (x, y) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := (volume : Measure I)) (ν := volume)).quasiMeasurePreserving.ae eq)
  obtain ⟨y₀, hy⟩ := eq'.exists
  refine ⟨upper (mirror T) f (y₀, y₀), ?_⟩
  filter_upwards [plus, (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure I)) (ν := (volume : Measure I))).ae hy] with z h1 h2
  have h3 : upper T f z = upper T f (z.1, y₀) := upper_eq h0 ‹q < 1› h hf hC rfl
  rw [← h1, h3, h2]
  exact lower_eq h0 ‹q < 1› h hf hC rfl

/-! ### Step 4: the map is ergodic -/

/-- Steps 2 to 4 together. -/
theorem ergodic (ht : MeasurePreserving T volume volume) (rev : ∀ z, mirror T (T z) = z)
    (h0 : 0 ≤ q) (h1 : q < 1) (h : Nearer T q) : Ergodic T (volume : Measure Q) := by
  refine Ergodic.of_preimage_eq ht fun A hA hi => ?_
  let g : Lp ℝ 2 (volume : Measure Q) := indicatorConstLp 2 hA (measure_ne_top _ A) (1 : ℝ)
  have hg : (fixed ht).starProjection g = g := by
    refine Submodule.starProjection_eq_self_iff.2 ?_
    change indicatorConstLp 2 (hA.preimage ht.measurable) (measure_ne_top volume _) (1 : ℝ) = _
    simp [hi, g]
  -- the constants form a closed set
  let o : Lp ℝ 2 (volume : Measure Q) := Lp.const 2 volume (1 : ℝ)
  let K := Submodule.span ℝ ({o} : Set (Lp ℝ 2 (volume : Measure Q)))
  have mem : g ∈ K := by
    rw [← SetLike.mem_coe, ← K.isClosed_of_finiteDimensional.closure_eq, Metric.mem_closure_iff]
    intro ε he
    obtain ⟨f, fs, fe, fc, fL⟩ := (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp) (ε := ENNReal.ofReal (ε / 2)) (by simpa using he)
    obtain ⟨C, hC⟩ := fs.exists_bound_of_continuous fc
    obtain ⟨c, hc⟩ := projection_constant ht rev h0 h1 h
      (fs.uniformContinuous_of_continuous fc) hC fL
    have dist1 : ‖g - fL.toLp f‖ ≤ ε / 2 := by
      rw [← Lp.toLp_coeFn g (Lp.memLp g), ← MemLp.toLp_sub, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) fe
    have dist2 : ‖g - (fixed ht).starProjection (fL.toLp f)‖ ≤ ε / 2 := by
      nth_rewrite 1 [← hg]
      rw [← map_sub]
      exact ((fixed ht).norm_starProjection_apply_le _).trans dist1
    refine ⟨(fixed ht).starProjection (fL.toLp f), ?_, by rw [dist_eq_norm]; linarith⟩
    refine Submodule.mem_span_singleton.2 ⟨c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul c o, Lp.coeFn_const 2 (volume : Measure Q) (1 : ℝ), hc]
      with z hz ho hy
    rw [hz, Pi.smul_apply, ho, hy]
    simp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 mem
  have a : ∀ᵐ z ∂(volume : Measure Q), A.indicator (fun _ => (1 : ℝ)) z = c := by
    have e : ⇑g =ᵐ[volume] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    rw [← hc] at e
    filter_upwards [e, Lp.coeFn_smul c o, Lp.coeFn_const 2 (volume : Measure Q) (1 : ℝ)]
      with z he hz ho
    rw [← he, hz, Pi.smul_apply, ho]
    simp
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h : c = 1
  · left
    filter_upwards [a] with z hz
    by_contra hn
    simp [hn, h] at hz
  · right
    filter_upwards [a] with z hz hn
    exact h (by simpa [hn] using hz.symm)

/-! ### The two strips -/

/-- The formula of the statement. -/
def IsDough (p : ℝ) (T : Q → Q) : Prop := ∀ z : Q,
  ((z.1 : ℝ) < p → ((T z).1 : ℝ) = z.1 / p ∧ ((T z).2 : ℝ) = p * z.2) ∧
  (p ≤ (z.1 : ℝ) → ((T z).1 : ℝ) = (z.1 - p) / (1 - p) ∧ ((T z).2 : ℝ) = p + (1 - p) * z.2)

/-- ana.orbit-means.dough.proof. For `0 < p < 1` the formula describes one map of `Q` to itself; it is
a bijection, it preserves area, and it is ergodic. -/
theorem dough {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    (∃! T : Q → Q, IsDough p T) ∧ ∀ T : Q → Q, IsDough p T →
      Function.Bijective T ∧ MeasurePreserving T volume volume ∧ Ergodic T volume := by
  let l : Strip := ⟨0, p, le_rfl, h0, by linarith⟩
  let r : Strip := ⟨p, 1 - p, h0.le, by linarith, by linarith⟩
  have ml (x : I) : x ∈ l.J ↔ (x : ℝ) < p := by simp [Strip.J, l, x.2.1]
  have mr (x : I) : x ∈ r.J ↔ p ≤ (x : ℝ) := by simp [Strip.J, r, x.2.2]
  have lin (T : Q → Q) : IsDough p T ↔ l.LinearOn T ∧ r.LinearOn T := by
    refine Iff.trans (forall_and (p := fun z : Q => (z.1 : ℝ) < p → _)) ?_
    simp only [Strip.LinearOn, ml, mr]
    refine and_congr (forall_congr' fun z => forall_congr' fun hz => ?_)
      (forall_congr' fun z => forall_congr' fun hz => ?_)
    · rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, l.stretch_coe ((ml _).2 hz)]
      simp [Strip.press, l]
    · rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, r.stretch_coe ((mr _).2 hz)]
      simp [Strip.press, r]
  refine ⟨⟨fun z => if (z.1 : ℝ) < p then (l.stretch z.1, l.press z.2) else
    (r.stretch z.1, r.press z.2), (lin _).2 ⟨fun z hz => ite_eq_left ((ml _).1 hz),
      fun z hz => ite_eq_right ((mr _).1 hz).not_gt⟩, fun T hT => ?_⟩, fun T hT => ?_⟩
  · funext z
    split_ifs with h
    · exact ((lin T).1 hT).1 z ((ml _).2 h)
    · exact ((lin T).1 hT).2 z ((mr _).2 (not_lt.1 h))
  obtain ⟨hl, hr⟩ := (lin T).1 hT
  have cases (x : I) : x ∈ l.J ∨ x ∈ r.J := by rw [ml, mr]; exact lt_or_ge _ _
  have rev (z : Q) : mirror T (T z) = z := (cases z.1).elim (l.back hl) (r.back hr)
  have rJ : r.J = l.Jᶜ := by ext x; rw [mr, mem_compl_iff, ml, not_lt]
  have mT : Measurable T := by
    refine measurable_of_restrict_of_restrict_compl
      (measurable_fst l.measurableSet_J) (l.measurable_on hl) ?_
    have := r.measurable_on hr
    rwa [rJ] at this
  have pres : MeasurePreserving T volume volume := by
    refine ⟨mT, ?_⟩
    rw [Measure.volume_eq_prod]
    refine (Measure.prod_eq fun A B hA hB => ?_).symm
    have mJ : MeasurableSet {z : Q | z.1 ∈ l.J} := measurable_fst l.measurableSet_J
    have e : T ⁻¹' (A ×ˢ B) \ {z : Q | z.1 ∈ l.J} = T ⁻¹' (A ×ˢ B) ∩ {z | z.1 ∈ r.J} := by
      rw [rJ]; rfl
    rw [Measure.map_apply mT (hA.prod hB), ← Measure.volume_eq_prod,
      ← measure_inter_add_sdiff _ mJ]
    rw [e, l.area hl, r.area hr, ← mul_add, rJ, ← sdiff_eq, measure_inter_add_sdiff _ l.measurableSet_J]
  have near : Nearer T (max p (1 - p)) := by
    intro z w hzw
    rcases cases z.1 with hz | hz
    · have := l.nearer hl hz hzw
      exact ⟨this.1, this.2.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · have := r.nearer hr hz hzw
      exact ⟨this.1, this.2.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  refine ⟨?_, pres, ergodic pres rev (le_max_of_le_left h0.le) (max_lt h1 (by linarith)) near⟩
  refine ⟨Function.LeftInverse.injective rev, fun z => ⟨mirror T z, ?_⟩⟩
  have := congrArg Prod.swap (rev z.swap)
  simpa [mirror] using this

end Arche.Lessons.Next.N14Ergodic.Dough
