import Arche.Lessons.GeoPlane.Shared
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

/-! Areas and integrals of products over rectangles, and the number of pairs of positive integers
in a disc. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Box
open MeasureTheory Filter Set Shared
open scoped Topology ENNReal

/-- The coordinates as a map to `ℝ × ℝ`. -/
def co (x : E) : ℝ × ℝ := (x 0, x 1)

lemma co_pres : MeasurePreserving co volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

lemma co_emb : MeasurableEmbedding co :=
  (MeasurableEquiv.finTwoArrow.measurableEmbedding).comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding

/-- The rectangle `I × J`. -/
def box (I J : Set ℝ) : Set E := co ⁻¹' (I ×ˢ J)

lemma mem_box {I J : Set ℝ} {x : E} : x ∈ box I J ↔ x 0 ∈ I ∧ x 1 ∈ J := Iff.rfl

lemma box_measurable {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    MeasurableSet (box I J) := co_pres.measurable (hI.prod hJ)

lemma volume_box (I J : Set ℝ) : volume (box I J) = volume I * volume J := by
  rw [box, co_pres.measure_preimage_emb co_emb, Measure.volume_eq_prod, Measure.prod_prod]

lemma integral_box (I J : Set ℝ) (f g : ℝ → ℝ) :
    ∫ x in box I J, f (x 0) * g (x 1) = (∫ t in I, f t) * ∫ t in J, g t := by
  rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod]
  exact co_pres.setIntegral_preimage_emb co_emb (fun z => f z.1 * g z.2) (I ×ˢ J)

/-- The pairs of positive integers in the disc with the radius `r`. -/
def pairs (r : ℝ) : Set (ℕ × ℕ) := {m | 1 ≤ m.1 ∧ 1 ≤ m.2 ∧ (m.1:ℝ)^2 + (m.2:ℝ)^2 ≤ r^2}

lemma pairs_finite {r : ℝ} (hr : 0 ≤ r) : (pairs r).Finite := by
  refine ((finite_Iic ⌈r⌉₊).prod (finite_Iic ⌈r⌉₊)).subset ?_
  rintro ⟨a, b⟩ ⟨-, -, h⟩
  have := Nat.le_ceil r
  constructor
  · exact Nat.cast_le.mp ((abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (b:ℝ)]) hr).2.trans this)
  · exact Nat.cast_le.mp ((abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (a:ℝ)]) hr).2.trans this)

/-- The disc with the radius `r - 2` is covered by the unit squares that belong to these pairs and
to the four pairs of signs. So there are at least `π (r-2)² / 4` pairs. -/
lemma pairs_many {r : ℝ} (hr : 2 ≤ r) : Real.pi * (r-2)^2 / 4 ≤ (pairs r).ncard := by
  have fin := pairs_finite (by linarith : 0 ≤ r)
  let I : Bool → ℕ → Set ℝ := fun s m => if s then Icc ((m:ℝ)-1) m else Icc (-m) (1-m)
  have vI : ∀ s m, volume (I s m) = 1 := by
    intro s m; cases s <;> simp [I]
  have ex : ∀ t : ℝ, ∃ s, ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) ≤ |t| + 1 ∧ t ∈ I s m := by
    intro t
    have a := Nat.floor_le (abs_nonneg t)
    have b := Nat.lt_floor_add_one |t|
    refine ⟨decide (0 ≤ t), ⌊|t|⌋₊ + 1, by omega, by push_cast; linarith, ?_⟩
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at a b ⊢
      simp only [I, h, decide_true, ite_true]; push_cast; constructor <;> linarith
    · rw [abs_of_neg (not_le.mp h)] at a b ⊢
      simp only [I, h, decide_false, Bool.false_eq_true, ite_false]; push_cast; constructor <;> linarith
  have cover : Metric.ball (0:E) (r-2) ⊆
      ⋃ q ∈ (Finset.univ : Finset (Bool × Bool)) ×ˢ fin.toFinset,
        box (I q.1.1 q.2.1) (I q.1.2 q.2.2) := by
    intro x hx
    obtain ⟨s, m, m1, ms, hm⟩ := ex (x 0)
    obtain ⟨s', m', m1', ms', hm'⟩ := ex (x 1)
    rw [mem_iUnion₂]
    refine ⟨((s, s'), (m, m')), ?_, hm, hm'⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finite.mem_toFinset]
    refine ⟨m1, m1', ?_⟩
    have n : |x 0|^2 + |x 1|^2 < (r-2)^2 := by
      have h := mem_ball_zero_iff.mp hx
      have := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_two] at this
      simp only [Real.norm_eq_abs] at this
      rw [← this]
      exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    have a0 := abs_nonneg (x 0)
    have a1 := abs_nonneg (x 1)
    have b0 : |x 0| ≤ r-2 := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
    have b1 : |x 1| ≤ r-2 := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
    change (m:ℝ)^2 + (m':ℝ)^2 ≤ r^2
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) ms 2, pow_le_pow_left₀ (Nat.cast_nonneg m') ms' 2]
  have v := (measure_mono cover).trans (measure_biUnion_finset_le (μ := volume) _ _)
  simp only [volume_box, vI, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_product] at v
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ncard_eq_toFinset_card _ fin,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at v
  simp at v
  linarith

end Arche.Lessons.GeoPlane.Box
