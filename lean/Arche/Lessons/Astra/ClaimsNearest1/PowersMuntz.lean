import Arche.Lessons.Astra.ClaimsNearest1.Powers
import Arche.Lessons.Astra.ClaimsNearest1.Closure
import Arche.Lessons.Astra.ClaimsNearest1.Sum

namespace Arche.Lessons.Astra.ClaimsNearest1.PowersMuntz
open Set Filter Topology Powers
noncomputable section

def loss (m j : ℕ) : ℝ := 1 - |(m:ℝ)-j|/(m+j+1:ℝ)

lemma pos (m j : ℕ) : 0 < loss m j := by
  unfold loss
  rw [sub_pos, div_lt_one (by positivity), abs_lt]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) m), (Nat.cast_nonneg (α := ℝ) j)]

lemma small (m j : ℕ) (h : m ≠ j) : loss m j < 1 := by
  have he : (m:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exact sub_lt_self _ (div_pos (abs_pos.mpr he) (by positivity))

lemma formula (m j : ℕ) (h : m < j) : loss m j = (2*m+1:ℝ)/(m+j+1:ℝ) := by
  unfold loss
  rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h : (m:ℝ) < j))]
  field_simp
  ring

lemma compare (m : ℕ) (n : ℕ → ℕ) (h : StrictMono n) :
    Summable (fun i => loss m (n i)) ↔ Summable (fun i => 1/(n i : ℝ)) := by
  have ht : ∀ᶠ i in atTop, m < n i := h.tendsto_atTop.eventually (eventually_gt_atTop _)
  constructor
  · intro hs
    apply Summable.of_norm_bounded_eventually_nat (hs.mul_left 2)
    filter_upwards [ht] with i hi
    have hn : (m:ℝ)+1 ≤ n i := by exact_mod_cast hi
    have hp : (0:ℝ) < n i := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), formula _ _ hi]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · intro hs
    apply Summable.of_norm_bounded_eventually_nat (hs.mul_left (2*m+1:ℝ))
    filter_upwards [ht] with i hi
    have hp : (0:ℝ) < n i := by exact_mod_cast (Nat.zero_le _).trans_lt hi
    rw [Real.norm_eq_abs, abs_of_pos (pos _ _), formula _ _ hi]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma initialDist (m : ℕ) (n : ℕ → ℕ) (h : StrictMono n) (k : ℕ) :
    Metric.infDist (x m) (Submodule.span ℝ ((x ∘ n) '' (Finset.range k : Set ℕ)) : Set H) =
      (1 / Real.sqrt (2*m+1)) * ∏ i ∈ Finset.range k, (1 - loss m (n i)) := by
  have eq : space ((Finset.range k).image n) =
      Submodule.span ℝ ((x ∘ n) '' (Finset.range k : Set ℕ)) := by
    rw [space, Finset.coe_image, Set.image_image]
    rfl
  rw [← eq, Powers.certificate, Finset.prod_image (h.injective.injOn)]
  simp [loss]

/-- A zero exponent contributes zero to the reciprocal sum, since inversion
is totalized in Lean. It remains in the family of approximating powers. -/
theorem certificate (m : ℕ) (n : ℕ → ℕ) (h : StrictMono n) (hm : ∀ i, m ≠ n i) :
    x m ∈ closure (Submodule.span ℝ (Set.range (x ∘ n)) : Set H) ↔
    Tendsto (fun k => ∑ i ∈ Finset.range k, 1/(n i : ℝ)) atTop atTop := by
  rw [Closure.criterion, ← not_summable_iff_tendsto_nat_atTop_of_nonneg (by intro; positivity),
    ← compare m n h, ← Sum.certificate _ (fun i => pos m (n i)) (fun i => small m _ (hm i))]
  simp_rw [initialDist m n h]
  let c := 1 / Real.sqrt (2*m+1)
  have hc : c ≠ 0 := by unfold c; positivity
  constructor
  · intro ht
    have eq : c⁻¹ * (1 / Real.sqrt (2*m+1)) = 1 := inv_mul_cancel₀ hc
    simpa only [← mul_assoc, eq, one_mul, mul_zero] using ht.const_mul c⁻¹
  · intro ht
    simpa only [mul_zero] using ht.const_mul c

end
end Arche.Lessons.Astra.ClaimsNearest1.PowersMuntz
