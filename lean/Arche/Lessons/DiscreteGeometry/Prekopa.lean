import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# The inequality of Prékopa and Leindler

The certificate for `geo.discrete.prekopa.proof`: level sets on the line, then induction.
-/

namespace Arche.Lessons.DiscreteGeometry.Prekopa

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

/-! ### Step 1: sums of sets on the line -/

/-- Step 1 for compact sets: move them such that `max A = 0 = min B`; then `A + B` contains
`A ∪ B`, and `A ∩ B ⊆ {0}`. -/
lemma compact_sum {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (nA : A.Nonempty)
    (nB : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a, haA, ha⟩ := hA.exists_isGreatest nA
  obtain ⟨b, hbB, hb⟩ := hB.exists_isLeast nB
  let A' := (fun x => x + -a) '' A
  let B' := (fun x => x + -b) '' B
  have vA : volume A' = volume A := by simp [A', image_add_right]
  have vB : volume B' = volume B := by simp [B', image_add_right]
  have vS : volume (A' + B') = volume (A + B) := by
    have : A' + B' = (fun x => x + -(a + b)) '' (A + B) := by
      ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by simp; ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by simp; ring⟩
    rw [this]; simp [image_add_right]
  have zA : (0 : ℝ) ∈ A' := ⟨a, haA, by simp⟩
  have zB : (0 : ℝ) ∈ B' := ⟨b, hbB, by simp⟩
  have hU : A' ∪ B' ⊆ A' + B' := by
    rintro z (hz | hz)
    · exact ⟨z, hz, 0, zB, by simp⟩
    · exact ⟨0, zA, z, hz, by simp⟩
  have hI : A' ∩ B' ⊆ {0} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 := ha hx
    have h2 := hb hy
    simp only at hxy
    simp only [mem_singleton_iff]; linarith
  have mB : MeasurableSet B' := (hB.image (by fun_prop)).measurableSet
  rw [← vA, ← vB, ← vS, ← measure_union_add_inter A' mB, measure_mono_null hI (by simp), add_zero]
  exact measure_mono hU

/-- A measurable set of positive measure contains nonempty compact sets of almost its measure. -/
lemma exists_compact {A : Set ℝ} (mA : MeasurableSet A) {r : ℝ≥0∞}
    (hr : r < volume A) : ∃ K ⊆ A, IsCompact K ∧ K.Nonempty ∧ r < volume K := by
  obtain ⟨K, hKA, hK, hrK⟩ := mA.exists_lt_isCompact hr
  exact ⟨K, hKA, hK, nonempty_of_measure_ne_zero (ne_bot_of_gt hrK), hrK⟩

/-- **Step 1.** `λ(C) ≥ λ(A) + λ(B)` if `A + B ⊆ C`. -/
lemma step1 {A B C : Set ℝ} (mA : MeasurableSet A) (mB : MeasurableSet B) (nA : A.Nonempty)
    (nB : B.Nonempty) (h : A + B ⊆ C) : volume A + volume B ≤ volume C := by
  -- approximation of one set from inside
  have key : ∀ {S : Set ℝ}, MeasurableSet S → S.Nonempty →
      volume S = ⨆ K : {K : Set ℝ // K ⊆ S ∧ IsCompact K ∧ K.Nonempty}, volume K.1 := by
    intro S mS nS
    refine le_antisymm (le_of_forall_lt fun r hr => ?_) (iSup_le fun K => measure_mono K.2.1)
    obtain ⟨K, h1, h2, h3, h4⟩ := exists_compact mS hr
    exact h4.trans_le (le_iSup (fun K : {K : Set ℝ // K ⊆ S ∧ IsCompact K ∧ K.Nonempty} =>
      volume K.1) ⟨K, h1, h2, h3⟩)
  have ne : ∀ {S : Set ℝ}, S.Nonempty →
      Nonempty {K : Set ℝ // K ⊆ S ∧ IsCompact K ∧ K.Nonempty} := by
    rintro S ⟨x, hx⟩
    exact ⟨⟨{x}, by simpa using hx, isCompact_singleton, singleton_nonempty x⟩⟩
  have := ne nA
  have := ne nB
  rw [key mA nA, key mB nB]
  refine ENNReal.iSup_add_iSup_le fun K L => ?_
  exact (compact_sum K.2.2.1 L.2.2.1 K.2.2.2 L.2.2.2).trans
    (measure_mono ((add_subset_add K.2.1 L.2.1).trans h))

/-! ### Step 2: one variable -/

/-- The integral of a function with values at most `1` by its level sets. -/
lemma layers {F : ℝ → ℝ≥0∞} (mF : Measurable F) (h1 : ∀ x, F x ≤ 1) :
    ∫⁻ x, F x = ∫⁻ s in Ioo (0 : ℝ) 1, volume {x | ENNReal.ofReal s < F x} := by
  have fin : ∀ x, F x ≠ ⊤ := fun x => ((h1 x).trans_lt ENNReal.one_lt_top).ne
  have e := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ) (f := fun x => (F x).toReal)
    (Eventually.of_forall fun x => ENNReal.toReal_nonneg) mF.ennreal_toReal.aemeasurable
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [e, ← Ioo_union_Ici_eq_Ioi (zero_lt_one' ℝ), lintegral_union measurableSet_Ici]
  · have h0 : ∫⁻ s in Ici (1 : ℝ), volume {x | s < (F x).toReal} = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ => 0)]
      · simp
      · intro s hs
        have : {x | s < (F x).toReal} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top (h1 x)).trans (by simpa using hs)
        simp [this]
    rw [h0, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    congr 1; ext x
    simp only [mem_ofPred_eq]
    rw [ENNReal.ofReal_lt_iff_lt_toReal hs.1.le (fin x)]
  · rw [disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.2 hx')

/-- If `f(x)` and `g(y)` are larger than `s`, so is `f(x)^(1-t) g(y)^t`. -/
lemma lt_mean {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {a b s : ℝ≥0∞} (ha : s < a) (hb : s < b) :
    s < a ^ (1 - t) * b ^ t := by
  calc s < min a b := lt_min ha hb
    _ = min a b ^ (1 - t) * min a b ^ t := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) h0.le]; simp
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
      (ENNReal.rpow_le_rpow (min_le_right _ _) h0.le)

/-- Step 2 if `sup f = sup g = 1`: the level sets are added. -/
lemma normalised {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {f g h : ℝ → ℝ≥0∞} (mf : Measurable f)
    (mg : Measurable g) (mh : Measurable h) (sf : ⨆ x, f x = 1) (sg : ⨆ x, g x = 1)
    (H : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    ENNReal.ofReal (1 - t) * (∫⁻ x, f x) + ENNReal.ofReal t * (∫⁻ x, g x) ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := by linarith
  have lf : ∀ s : ℝ, MeasurableSet {x | ENNReal.ofReal s < f x} := fun s =>
    measurableSet_lt measurable_const mf
  have lg : ∀ s : ℝ, MeasurableSet {x | ENNReal.ofReal s < g x} := fun s =>
    measurableSet_lt measurable_const mg
  have anti : ∀ F : ℝ → ℝ≥0∞, Measurable fun s : ℝ => volume {x | ENNReal.ofReal s < F x} := by
    intro F
    refine Antitone.measurable fun s s' hs => measure_mono fun x hx => ?_
    exact (ENNReal.ofReal_le_ofReal hs).trans_lt hx
  have key : ∀ s ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal s < f x}
        + ENNReal.ofReal t * volume {x | ENNReal.ofReal s < g x}
        ≤ volume {x | ENNReal.ofReal s < min (h x) 1} := by
    intro s hs
    have hs1 : ENNReal.ofReal s < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hs.2
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 (hs1.trans_eq sf.symm)
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 (hs1.trans_eq sg.symm)
    have e1 : ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal s < f x} =
        volume ((1 - t) • {x | ENNReal.ofReal s < f x}) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos ht]
    have e2 : ENNReal.ofReal t * volume {x | ENNReal.ofReal s < g x} =
        volume (t • {x | ENNReal.ofReal s < g x}) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos h0]
    rw [e1, e2]
    refine step1 ((lf s).const_smul₀ _) ((lg s).const_smul₀ _) ⟨_, smul_mem_smul_set hx⟩
      ⟨_, smul_mem_smul_set hy⟩ ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact lt_min ((lt_mean h0 h1 hu hv).trans_le (H u v)) hs1
  calc _ = ∫⁻ s in Ioo (0 : ℝ) 1, (ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal s < f x}
        + ENNReal.ofReal t * volume {x | ENNReal.ofReal s < g x}) := by
        rw [layers mf fun x => sf ▸ le_iSup f x, layers mg fun x => sg ▸ le_iSup g x,
          lintegral_add_left ((anti f).const_mul _), lintegral_const_mul _ (anti f),
          lintegral_const_mul _ (anti g)]
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, volume {x | ENNReal.ofReal s < min (h x) 1} :=
        setLIntegral_mono (anti _) key
    _ = ∫⁻ x, min (h x) 1 := (layers (mh.min measurable_const) fun x => min_le_right _ _).symm
    _ ≤ _ := lintegral_mono fun x => min_le_left _ _

/-- Step 2 for bounded `f` and `g`: scale to supremum `1`, then use the inequality between the
weighted arithmetic and geometric mean. -/
lemma bounded {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {f g h : ℝ → ℝ≥0∞} (mf : Measurable f)
    (mg : Measurable g) (mh : Measurable h) (sf : ⨆ x, f x ≠ ⊤) (sg : ⨆ x, g x ≠ ⊤)
    (H : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := by linarith
  set a := ⨆ x, f x with ha
  set b := ⨆ x, g x with hb
  by_cases a0 : a = 0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (a0 ▸ le_iSup f x) bot_le
    simp [this, ht]
  by_cases b0 : b = 0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (b0 ▸ le_iSup g x) bot_le
    simp [this, h0]
  set c := a ^ (1 - t) * b ^ t with hc
  have c0 : c ≠ 0 := mul_ne_zero (by simp [a0, sf]) (by simp [b0, sg])
  have cT : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht.le sf)
    (ENNReal.rpow_ne_top_of_nonneg h0.le sg)
  have hci : c⁻¹ = a⁻¹ ^ (1 - t) * b⁻¹ ^ t := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, hc, ENNReal.mul_inv]
    · left; simp [a0, sf]
    · left; exact ENNReal.rpow_ne_top_of_nonneg ht.le sf
  have scale : ∀ u v : ℝ≥0∞, (a⁻¹ * u) ^ (1 - t) * (b⁻¹ * v) ^ t =
      c⁻¹ * (u ^ (1 - t) * v ^ t) := by
    intro u v
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le, hci]; ring
  have n := normalised h0 h1 (f := fun x => a⁻¹ * f x) (g := fun x => b⁻¹ * g x)
    (h := fun x => c⁻¹ * h x) (mf.const_mul _) (mg.const_mul _) (mh.const_mul _)
    (by rw [← ENNReal.mul_iSup]; exact ENNReal.inv_mul_cancel a0 sf)
    (by rw [← ENNReal.mul_iSup]; exact ENNReal.inv_mul_cancel b0 sg)
    (fun x y => by rw [scale]; gcongr; exact H x y)
  rw [lintegral_const_mul _ mf, lintegral_const_mul _ mg, lintegral_const_mul _ mh] at n
  have am := ENNReal.geom_mean_le_arith_mean2_weighted (1 - t).toNNReal t.toNNReal
    (a⁻¹ * ∫⁻ x, f x) (b⁻¹ * ∫⁻ x, g x) (by
      rw [← Real.toNNReal_add ht.le h0.le]; simp)
  rw [Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ h0.le, scale] at am
  have := mul_le_mul_right (am.trans n) c
  rwa [← mul_assoc, ENNReal.mul_inv_cancel c0 cT, one_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel c0 cT, one_mul] at this

/-- Cutting off large values: `∫ min(f, m) → ∫ f`. -/
lemma cut {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    Tendsto (fun m : ℕ => ∫⁻ x, min (f x) m) atTop (𝓝 (∫⁻ x, f x)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun m => (mf.min measurable_const).aemeasurable)
    (Eventually.of_forall fun x m m' h => min_le_min le_rfl (by exact_mod_cast h))
    (Eventually.of_forall fun x => ?_)
  have := (tendsto_const_nhds (x := f x)).min ENNReal.tendsto_nat_nhds_top
  simpa using this

/-- **Step 2.** The theorem for `n = 1`, for functions with values in `[0, ∞]`. -/
lemma step2 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {f g h : ℝ → ℝ≥0∞} (mf : Measurable f)
    (mg : Measurable g) (mh : Measurable h)
    (H : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := by linarith
  by_cases a0 : (∫⁻ x, f x) = 0
  · simp [a0, ht]
  by_cases b0 : (∫⁻ x, g x) = 0
  · simp [b0, h0]
  have l1 := (ENNReal.continuous_rpow_const (y := 1 - t)).continuousAt.tendsto.comp (cut mf)
  have l2 := (ENNReal.continuous_rpow_const (y := t)).continuousAt.tendsto.comp (cut mg)
  refine le_of_tendsto' (ENNReal.Tendsto.mul l1 (Or.inl ?_) l2 (Or.inl ?_)) fun m => ?_
  · simp [ENNReal.rpow_eq_zero_iff, a0, ht, ht.not_gt]
  · simp [ENNReal.rpow_eq_zero_iff, b0, h0, h0.not_gt]
  · have top : ∀ F : ℝ → ℝ≥0∞, ⨆ x, min (F x) m ≠ ⊤ := fun F =>
      ((iSup_le fun x => min_le_right _ _).trans_lt (ENNReal.natCast_lt_top m)).ne
    refine bounded h0 h1 (mf.min measurable_const) (mg.min measurable_const) mh (top f) (top g)
      fun x y => le_trans ?_ (H x y)
    gcongr <;> exact min_le_left _ _

/-! ### Step 3: all dimensions -/

/-- The point `(x', r)` of `ℝ ^ (n+1)`. -/
def join {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := (Fin.last n).insertNth r x

lemma join_mean {n : ℕ} (t r s : ℝ) (x y : Fin n → ℝ) :
    (1 - t) • join r x + t • join s y = join ((1 - t) * r + t * s) ((1 - t) • x + t • y) := by
  funext i
  refine (Fin.last n).succAboveCases ?_ (fun j => ?_) i <;> simp [join]

lemma measurable_join {n : ℕ} : Measurable fun q : ℝ × (Fin n → ℝ) => join q.1 q.2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable

/-- Fubini's theorem: integrate over `x'` first, then over `r`. -/
lemma fubini {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ r, ∫⁻ x, f (join r x) := by
  rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.lintegral_comp mf]
  exact lintegral_prod _ (mf.comp measurable_join).aemeasurable

/-- **Step 3.** The theorem for all `n`, by induction, for functions with values in `[0, ∞]`. -/
theorem step3 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (n : ℕ) : ∀ {f g h : (Fin n → ℝ) → ℝ≥0∞},
    Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) →
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  induction n with
  | zero =>
    intro f g h _ _ _ H
    have v : volume (univ : Set (Fin 0 → ℝ)) = 1 := by simp [volume_pi]
    simp only [lintegral_unique, v, mul_one]
    convert H default default
  | succ n ih =>
    intro f g h mf mg mh H
    have mm : ∀ {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable F →
        Measurable fun r => ∫⁻ x, F (join r x) := fun mF =>
      Measurable.lintegral_prod_right' (mF.comp measurable_join)
    rw [fubini mf, fubini mg, fubini mh]
    refine step2 h0 h1 (mm mf) (mm mg) (mm mh) fun r s => ?_
    -- for fixed `r`, `s` use the inequality in dimension `n`
    have sl : ∀ {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable F → ∀ r,
        Measurable fun x => F (join r x) := fun mF r =>
      mF.comp (measurable_join.comp measurable_prodMk_left)
    refine ih (sl mf r) (sl mg s) (sl mh _) fun x y => ?_
    rw [← join_mean]; exact H _ _

/-- `geo.discrete.prekopa.proof`, the inequality of Prékopa and Leindler: if `0 < t < 1` and
`f, g, h : ℝⁿ → [0, ∞)` are measurable with `h((1-t)x + ty) ≥ f(x)^(1-t) g(y)^t` for all `x, y`,
then `∫ h ≥ (∫ f)^(1-t) (∫ g)^t`. The integrals may be infinite. -/
theorem prekopa {n : ℕ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {f g h : (Fin n → ℝ) → ℝ≥0}
    (mf : Measurable f) (mg : Measurable g) (mh : Measurable h)
    (H : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, (f x : ℝ≥0∞)) ^ (1 - t) * (∫⁻ x, (g x : ℝ≥0∞)) ^ t ≤ ∫⁻ x, (h x : ℝ≥0∞) := by
  refine step3 h0 h1 n mf.coe_nnreal_ennreal mg.coe_nnreal_ennreal mh.coe_nnreal_ennreal
    fun x y => ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ (by linarith), ← ENNReal.coe_rpow_of_nonneg _ h0.le]
  exact_mod_cast H x y

end Arche.Lessons.DiscreteGeometry.Prekopa
