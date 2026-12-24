import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
The inequality of Loomis and Whitney for functions with values in `[0,∞]` and for compact sets.
The point `x` without its `i`-th coordinate is `i.removeNth x`. The dimension is `m + 1` with `m ≥ 1`.
-/

namespace Arche.Lessons.SobolevSpaces.LoomisWhitney
open MeasureTheory Set
open scoped ENNReal

/-- The point `(x', t)`. -/
abbrev snoc {d : ℕ} (x : Fin d → ℝ) (t : ℝ) : Fin (d + 1) → ℝ :=
  (Fin.last d).insertNth (α := fun _ => ℝ) t x

/-- Integrate first over all coordinates but the last, and then over the last one. -/
lemma slice {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ t : ℝ, ∫⁻ x : Fin d → ℝ, F (snoc x t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm e
  rw [← h.lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod (fun z => F (e.symm z)) (hF.comp e.symm.measurable).aemeasurable]
  rfl

lemma measurable_snoc {d : ℕ} :
    Measurable fun z : (Fin d → ℝ) × ℝ => snoc z.1 z.2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm.measurable.comp
    measurable_swap

lemma remove_last {d : ℕ} (x : Fin d → ℝ) (t : ℝ) :
    (Fin.last d).removeNth (snoc x t) = x := by
  ext j; simp [snoc, Fin.removeNth]

lemma remove_cast {d : ℕ} (i : Fin (d + 1)) (x : Fin (d + 1) → ℝ) (t : ℝ) :
    i.castSucc.removeNth (snoc x t) = snoc (i.removeNth x) t := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [snoc, Fin.removeNth]
  · simp only [snoc, Fin.removeNth, Fin.insertNth_last']
    rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

lemma measurable_remove {d : ℕ} (i : Fin (d + 1)) :
    Measurable fun x : Fin (d + 1) → ℝ => i.removeNth (α := fun _ => ℝ) x :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Step 1. In dimension two both sides are `∫ g₁ · ∫ g₂`. -/
lemma two (g : Fin 2 → (Fin 1 → ℝ) → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin 2 → ℝ, ∏ i, g i (i.removeNth x) = ∏ i, ∫⁻ y, g i y := by
  have m : Measurable fun x : Fin 2 → ℝ => ∏ i, g i (i.removeNth x) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_remove i)
  rw [slice m]
  have a (x : Fin 1 → ℝ) (t : ℝ) : ∏ i, g i (i.removeNth (snoc x t)) =
      g 0 (snoc (default : Fin 0 → ℝ) t) * g 1 x := by
    rw [Fin.prod_univ_two]
    congr 2
    · exact (remove_cast 0 x t).trans (congrArg (snoc · t) (Subsingleton.elim _ _))
    · exact remove_last x t
  have b : ∫⁻ y, g 0 y = ∫⁻ t : ℝ, g 0 (snoc (default : Fin 0 → ℝ) t) := by
    rw [slice (hg 0)]
    refine lintegral_congr fun t => ?_
    rw [volume_pi, Measure.pi_of_empty _ default, lintegral_dirac]
  have c : Measurable fun t : ℝ => g 0 (snoc (default : Fin 0 → ℝ) t) :=
    (hg 0).comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))
  simp only [a, lintegral_const_mul _ (hg 1)]
  rw [lintegral_mul_const _ c, Fin.prod_univ_two, b]

/-- ana.sobolev.loomis-whitney.proof, for functions with values in `[0,∞]`. By induction on the
dimension `k + 2`: fix the last coordinate, separate the factor that does not contain it by
Hölder's inequality, and integrate over it at the end. -/
theorem functions : ∀ (k : ℕ) (g : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞),
    (∀ i, Measurable (g i)) →
    ∫⁻ x : Fin (k + 2) → ℝ, ∏ i, g i (i.removeNth x) ^ (1 / ((k : ℝ) + 1)) ≤
      ∏ i, (∫⁻ y, g i y) ^ (1 / ((k : ℝ) + 1))
  | 0, g, hg => by simpa using (two g hg).le
  | k + 1, g, hg => by
    let r : ℝ := 1 / ((k : ℝ) + 1 + 1)
    have r0 : 0 < r := by positivity
    have meas (s : ℝ) : Measurable fun x : Fin (k + 3) → ℝ => ∏ i, g i (i.removeNth x) ^ s :=
      Finset.measurable_prod _ fun i _ => ((hg i).comp (measurable_remove i)).pow_const s
    let G (i : Fin (k + 2)) (t : ℝ) : ℝ≥0∞ := ∫⁻ y, g i.castSucc (snoc y t)
    have mG (i) : Measurable (G i) :=
      ((hg i.castSucc).comp measurable_snoc).lintegral_prod_left'
    -- the estimate for a fixed last coordinate
    have inner (t : ℝ) : ∫⁻ x : Fin (k + 2) → ℝ, ∏ i, g i (i.removeNth (snoc x t)) ^ r ≤
        (∫⁻ y, g (Fin.last _) y) ^ r * ∏ i, G i t ^ r := by
      have mt (i : Fin (k + 2)) : Measurable fun y => g i.castSucc (snoc y t) :=
        (hg _).comp (measurable_snoc.comp (measurable_id.prodMk measurable_const))
      let P : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin (k + 2), g i.castSucc (snoc (i.removeNth x) t) ^ r
      have mP : Measurable P :=
        Finset.measurable_prod _ fun i _ => ((mt i).comp (measurable_remove i)).pow_const r
      have conj : ((k : ℝ) + 1 + 1).HolderConjugate (((k : ℝ) + 1 + 1) / (k + 1)) := by
        rw [Real.holderConjugate_iff]
        exact ⟨by linarith [k.cast_nonneg (α := ℝ)], by field_simp; ring⟩
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume conj
        ((hg (Fin.last _)).pow_const r).aemeasurable mP.aemeasurable
      have s1 (y) : (g (Fin.last _) y ^ r) ^ ((k : ℝ) + 1 + 1) = g (Fin.last _) y := by
        rw [← ENNReal.rpow_mul, show r * ((k : ℝ) + 1 + 1) = 1 by unfold r; field_simp,
          ENNReal.rpow_one]
      have s2 (x) : P x ^ (((k : ℝ) + 1 + 1) / (k + 1)) =
          ∏ i : Fin (k + 2), g i.castSucc (snoc (i.removeNth x) t) ^ (1 / ((k : ℝ) + 1)) := by
        rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ENNReal.rpow_mul]
        congr 1; unfold r; field_simp
      simp only [Pi.mul_apply, s1, s2] at h
      calc _ = ∫⁻ x, g (Fin.last _) x ^ r * P x := by
            refine lintegral_congr fun x => ?_
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · rw [remove_last]
            · exact Finset.prod_congr rfl fun i _ => by rw [remove_cast]
        _ ≤ _ := h
        _ ≤ (∫⁻ y, g (Fin.last _) y) ^ r *
              (∏ i, G i t ^ (1 / ((k : ℝ) + 1))) ^ (1 / (((k : ℝ) + 1 + 1) / (k + 1))) := by
            gcongr
            exact functions k (fun i y => g i.castSucc (snoc y t)) mt
        _ = _ := by
            rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← ENNReal.rpow_mul]
            congr 1; unfold r; field_simp
    push_cast
    rw [slice (meas _)]
    calc _ ≤ ∫⁻ t, (∫⁻ y, g (Fin.last _) y) ^ r * ∏ i, G i t ^ r := lintegral_mono inner
      _ = (∫⁻ y, g (Fin.last _) y) ^ r * ∫⁻ t, ∏ i, G i t ^ r :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => (mG i).pow_const r)
      _ ≤ (∫⁻ y, g (Fin.last _) y) ^ r * ∏ i, (∫⁻ t, G i t) ^ r := by
          gcongr
          refine ENNReal.lintegral_prod_norm_pow_le _ (fun i _ => (mG i).aemeasurable) ?_
            (fun _ _ => r0.le)
          simp [r]; field_simp; ring
      _ = _ := by
          rw [mul_comm, Fin.prod_univ_castSucc (n := k + 2)]
          congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [slice (hg i.castSucc)]

/-- Step 3. The statement on compact sets. -/
theorem sets (k : ℕ) (A : Set (Fin (k + 2) → ℝ)) (hA : IsCompact A) :
    volume A ^ (k + 1) ≤ ∏ i, volume ((fun x => Fin.removeNth (α := fun _ => ℝ) i x) '' A) := by
  let B (i : Fin (k + 2)) : Set (Fin (k + 1) → ℝ) := (fun x => i.removeNth (α := fun _ => ℝ) x) '' A
  have mB (i) : MeasurableSet (B i) :=
    (hA.image (continuous_pi fun _ => continuous_apply _)).measurableSet
  have h := functions k (fun i => (B i).indicator 1) fun i => measurable_one.indicator (mB i)
  simp only [lintegral_indicator_one (mB _)] at h
  have l : volume A ≤ ∏ i, volume (B i) ^ (1 / ((k : ℝ) + 1)) := by
    refine le_trans ?_ h
    rw [← lintegral_indicator_one hA.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ A
    · have (i : Fin (k + 2)) : i.removeNth (α := fun _ => ℝ) x ∈ B i := ⟨x, hx, rfl⟩
      simp [hx, this]
    · simp [hx]
  calc _ ≤ (∏ i, volume (B i) ^ (1 / ((k : ℝ) + 1))) ^ (k + 1) := by gcongr
    _ = _ := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        push_cast
        rw [one_div_mul_cancel (by positivity), ENNReal.rpow_one]

/-- ana.sobolev.loomis-whitney.proof. Both statements, in the dimension `n = m + 1 ≥ 2`. -/
theorem loomisWhitney (m : ℕ) (hm : 1 ≤ m) :
    (∀ g : Fin (m + 1) → (Fin m → ℝ) → ℝ≥0∞, (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin (m + 1) → ℝ, ∏ i, g i (i.removeNth x) ^ (1 / (m : ℝ)) ≤
        ∏ i, (∫⁻ y, g i y) ^ (1 / (m : ℝ))) ∧
    (∀ A : Set (Fin (m + 1) → ℝ), IsCompact A →
      volume A ^ m ≤ ∏ i, volume ((fun x => Fin.removeNth (α := fun _ => ℝ) i x) '' A)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact ⟨fun g hg => by simpa using functions k g hg, sets k⟩

end Arche.Lessons.SobolevSpaces.LoomisWhitney
