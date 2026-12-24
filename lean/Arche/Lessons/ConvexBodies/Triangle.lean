import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

namespace Arche.Lessons.ConvexBodies.Triangle
open MeasureTheory Set Pointwise

/-- The triangle. -/
def K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The hexagon. -/
def H : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1 + p.2| ≤ 1}

/-- The unit square, the large square and its two corners. -/
def L : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
def Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
def upperCorner : Set (ℝ × ℝ) := {p ∈ Q | 1 < p.1 + p.2}
def lowerCorner : Set (ℝ × ℝ) := {p ∈ Q | p.1 + p.2 < -1}

/-- `K` is the triangle with the three corners. -/
lemma corners : convexHull ℝ {((0:ℝ), (0:ℝ)), (1, 0), (0, 1)} = K := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro p (rfl | rfl | rfl) <;> norm_num [K]
    · intro p hp q hq a b ha hb hab
      obtain ⟨p1, p2, p3⟩ := hp
      obtain ⟨q1, q2, q3⟩ := hq
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      · positivity
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left p3 ha, mul_le_mul_of_nonneg_left q3 hb]
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    have c := convex_convexHull ℝ {((0:ℝ), (0:ℝ)), (1, 0), (0, 1)}
    have m := c.sum_mem (t := Finset.univ) (w := ![1 - x - y, x, y])
      (z := ![((0:ℝ), (0:ℝ)), (1, 0), (0, 1)])
      (by intro i _; fin_cases i <;> simp at * <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simpa [Fin.sum_univ_three] using m

/-- The differences have the three properties, and the positive and negative parts of the
coordinates give the converse. -/
lemma differences : K - K = H := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨a, ⟨a1, a2, a3⟩, b, ⟨b1, b2, b3⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  · rintro ⟨h1, h2, h3⟩
    rw [abs_le] at h1 h2 h3
    dsimp only at h1 h2 h3
    refine ⟨(max x 0, max y 0), ⟨le_max_right _ _, le_max_right _ _, ?_⟩,
      (max (-x) 0, max (-y) 0), ⟨le_max_right _ _, le_max_right _ _, ?_⟩, ?_⟩
    · rcases max_cases x 0 with u | u <;> rcases max_cases y 0 with v | v <;>
        dsimp only <;> linarith
    · rcases max_cases (-x) 0 with u | u <;> rcases max_cases (-y) 0 with v | v <;>
        dsimp only <;> linarith
    · have p (t : ℝ) : max t 0 - max (-t) 0 = t := by
        rcases max_cases t 0 with u | u <;> rcases max_cases (-t) 0 with v | v <;> linarith
      exact Prod.ext (p x) (p y)

/-- The area from the lengths of the vertical sections over `[0, 1]`. -/
lemma area {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {f : ℝ → ℝ} (cf : Continuous f)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (f x))
    (h0 : ∀ x ∉ Icc (0:ℝ) 1, Prod.mk x ⁻¹' S = ∅) : volume.real S = ∫ x in (0:ℝ)..1, f x := by
  have e : ∀ x, volume (Prod.mk x ⁻¹' S) =
      (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) x := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx, h1 x hx]
    · rw [indicator_of_notMem hx, h0 x hx, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hS, lintegral_congr e,
    lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal cf.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hf), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg zero_le_one hf

lemma areaK : volume.real K = 1/2 := by
  have m : MeasurableSet K := by
    rw [show K = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ 1}) from rfl]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))
  rw [area m (f := fun x => 1 - x) (by fun_prop) (fun x hx => by linarith [hx.2])]
  · rw [intervalIntegral.integral_sub (by simp) (by simp)]; norm_num
  · intro x hx
    rw [show Prod.mk x ⁻¹' K = Icc 0 (1 - x) by
      ext y; exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩,
        fun h => ⟨hx.1, h.1, by dsimp only; linarith [h.2]⟩⟩, Real.volume_Icc, sub_zero]
  · intro x hx
    refine eq_empty_of_forall_notMem fun y h => hx ⟨h.1, ?_⟩
    have := h.2.1; have := h.2.2; dsimp only at *; linarith

lemma measurableQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc

lemma measurableUpper : MeasurableSet upperCorner := by
  rw [show upperCorner = Q ∩ {p | 1 < p.1 + p.2} from rfl]
  exact measurableQ.inter (measurableSet_lt (by fun_prop) (by fun_prop))

lemma measurableLower : MeasurableSet lowerCorner := by
  rw [show lowerCorner = Q ∩ {p | p.1 + p.2 < -1} from rfl]
  exact measurableQ.inter (measurableSet_lt (by fun_prop) (by fun_prop))

lemma areaUpper : volume.real upperCorner = 1/2 := by
  rw [area measurableUpper (f := fun x => x) (by fun_prop) (fun x hx => hx.1)]
  · norm_num
  · intro x hx
    rw [show Prod.mk x ⁻¹' upperCorner = Ioc (1 - x) 1 by
      ext y; exact ⟨fun h => ⟨by have := h.2; dsimp only at this; linarith, h.1.2.2⟩,
        fun h => ⟨⟨⟨by dsimp only; linarith [hx.1], hx.2⟩, by dsimp only; linarith [hx.2, h.1], h.2⟩,
          by dsimp only; linarith [h.1]⟩⟩, Real.volume_Ioc, sub_sub_cancel]
  · intro x hx
    refine eq_empty_of_forall_notMem fun y h => hx ⟨?_, h.1.1.2⟩
    have := h.2; have := h.1.2.2; dsimp only at *; linarith

/-- The lower corner is the reflection of the upper one. -/
lemma areaLower : volume.real lowerCorner = 1/2 := by
  have e : lowerCorner = -upperCorner := by
    ext ⟨x, y⟩
    simp only [lowerCorner, upperCorner, Q, mem_neg, mem_ofPred_eq, mem_prod, mem_Icc, Prod.neg_mk]
    constructor <;> rintro ⟨⟨⟨_, _⟩, _, _⟩, _⟩ <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> linarith
  rw [e, measureReal_def, Measure.measure_neg, ← measureReal_def, areaUpper]

lemma areaQ : volume.real Q = 4 := by
  rw [Q, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- The hexagon arises from the square by removing two corners. -/
lemma cut : H = (Q \ upperCorner) \ lowerCorner := by
  ext ⟨x, y⟩
  simp only [H, upperCorner, lowerCorner, Q, mem_sdiff, mem_ofPred_eq, mem_prod, mem_Icc, abs_le,
    not_and, not_lt]
  exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, fun _ => h.2.2.2⟩, fun _ => h.2.2.1⟩,
    fun h => ⟨h.1.1.1, h.1.1.2, h.2 h.1.1, h.1.2 h.1.1⟩⟩

lemma areaH : volume.real H = 3 := by
  have fin : volume Q ≠ ⊤ := by
    intro h
    have := areaQ
    rw [measureReal_def, h] at this
    norm_num at this
  have sub : lowerCorner ⊆ Q \ upperCorner := fun p h =>
    ⟨h.1, fun u => by linarith [h.2, u.2]⟩
  rw [cut, measureReal_sdiff sub measurableLower (measure_ne_top_of_subset sdiff_subset fin),
    measureReal_sdiff (show upperCorner ⊆ Q from sep_subset _ _) measurableUpper fin, areaQ, areaUpper, areaLower]
  norm_num

lemma square : L - L = Q := by
  have line : Icc (0:ℝ) 1 - Icc 0 1 = Icc (-1) 1 := by
    ext t
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      constructor <;> dsimp only <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · intro h
      rcases le_total 0 t with p | p
      · exact ⟨t, ⟨p, h.2⟩, 0, by simp, sub_zero t⟩
      · exact ⟨0, by simp, -t, ⟨by linarith, by linarith [h.1]⟩, by simp⟩
  rw [L, Q, prod_sub_prod_comm, line]

lemma areaL : volume.real L = 1 := by
  rw [L, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- geo.convex-bodies.eg-triangle. The triangle, its hexagon of differences, and the square. -/
theorem triangle :
    (convexHull ℝ {((0:ℝ), (0:ℝ)), (1, 0), (0, 1)} = K ∧ volume.real K = 1/2) ∧
    K - K = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1 + p.2| ≤ 1} ∧
    (K - K = (Q \ upperCorner) \ lowerCorner ∧ volume.real Q = 4 ∧
      volume.real upperCorner = 1/2 ∧ volume.real lowerCorner = 1/2) ∧
    (volume.real (K - K) = 3 ∧ volume.real (K - K) = Nat.choose 4 2 * volume.real K ∧
      Nat.choose 4 2 = 6) ∧
    (L - L = Q ∧ volume.real L = 1 ∧ volume.real (L - L) = 4 ∧
      volume.real (L - L) = 2 ^ 2 * volume.real L) := by
  refine ⟨⟨corners, areaK⟩, differences, ⟨differences.trans cut, areaQ, areaUpper, areaLower⟩,
    ⟨?_, ?_, rfl⟩, square, areaL, ?_, ?_⟩
  · rw [differences, areaH]
  · rw [differences, areaH, areaK, show Nat.choose 4 2 = 6 from rfl]; norm_num
  · rw [square, areaQ]
  · rw [square, areaQ, areaL]; norm_num

end Arche.Lessons.ConvexBodies.Triangle
