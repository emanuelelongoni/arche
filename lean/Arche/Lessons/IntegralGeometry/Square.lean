import Arche.Lessons.IntegralGeometry.Perimeter

/-!
# A random line through a square (`x.geo.integral.square`)

The square has the corners `a`, `a + v`, `a + v + v'`, `a + v'`, where `v ≠ 0` and `v'` is `v`
turned by a right angle. A line that is chosen at random among the lines that meet the square
meets both diagonals with the probability `√2 - 1`.
-/

open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace ENNReal Pointwise

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Square

open Lines Body SharedA Perimeter

variable {a v x y : Plane} {θ p : ℝ}

/-- The vector `v` turned by a right angle. -/
def turn (v : Plane) : Plane := rot (π / 2) v

/-- The square with the corners `a`, `a + v`, `a + v + turn v`, `a + turn v`. -/
def Q (a v : Plane) : Set Plane := convexHull ℝ {a, a + v, a + v + turn v, a + turn v}

/-- The two diagonals. -/
def D₁ (a v : Plane) : Set Plane := segment ℝ a (a + v + turn v)
def D₂ (a v : Plane) : Set Plane := segment ℝ (a + v) (a + turn v)

@[simp] lemma turn_zero (v : Plane) : turn v 0 = -v 1 := by simp [turn]
@[simp] lemma turn_one (v : Plane) : turn v 1 = v 0 := by simp [turn]
lemma norm_turn (v : Plane) : ‖turn v‖ = ‖v‖ := (rot (π / 2)).norm_map v

lemma isBody_Q (a v : Plane) : IsBody (Q a v) := isBody_convexHull (by simp)
lemma Q_nonempty (a v : Plane) : (Q a v).Nonempty := ⟨a, subset_convexHull ℝ _ (by simp)⟩

/-- A line whose number `p` lies between the values at the ends of a segment meets it. -/
lemma meets_segment (h1 : ⟪x, u θ⟫ ≤ p) (h2 : p ≤ ⟪y, u θ⟫) : mk θ p ∈ meets (segment ℝ x y) := by
  have hb := isBody_segment x y
  rw [mk_mem_meets hb ⟨x, left_mem_segment ℝ x y⟩]
  exact ⟨by linarith [h_add_pi hb (left_mem_segment ℝ x y) θ],
    h2.trans (inner_le_h hb (right_mem_segment ℝ x y) θ)⟩

lemma meets_segment' (h1 : ⟪y, u θ⟫ ≤ p) (h2 : p ≤ ⟪x, u θ⟫) :
    mk θ p ∈ meets (segment ℝ x y) := by rw [segment_symm]; exact meets_segment h1 h2

/-- The end points of a segment that `ℓ_{θ,p}` does not meet lie strictly on the same side. -/
lemma same_side (h : mk θ p ∉ meets (segment ℝ x y)) :
    (⟪x, u θ⟫ < p ∧ ⟪y, u θ⟫ < p) ∨ (p < ⟪x, u θ⟫ ∧ p < ⟪y, u θ⟫) := by
  rcases lt_or_ge ⟪x, u θ⟫ p with h1 | h1 <;> rcases lt_or_ge ⟪y, u θ⟫ p with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd (meets_segment h1.le h2) h
  · exact absurd (meets_segment' h2.le h1) h
  · refine Or.inr ⟨lt_of_le_of_ne h1 fun he => h ?_, lt_of_le_of_ne h2 fun he => h ?_⟩
    · rcases le_total ⟪x, u θ⟫ ⟪y, u θ⟫ with h3 | h3
      · exact meets_segment he.ge h2
      · exact meets_segment' (by linarith) h1
    · rcases le_total ⟪x, u θ⟫ ⟪y, u θ⟫ with h3 | h3
      · exact meets_segment (by linarith) h2
      · exact meets_segment' he.ge h1

lemma isLinearMap_inner (θ : ℝ) : IsLinearMap ℝ fun x : Plane => ⟪x, u θ⟫ :=
  ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩

/-- Step 1: every line that meets the square meets a diagonal. -/
theorem meets_diagonal (a v : Plane) : meets (Q a v) = meets (D₁ a v) ∪ meets (D₂ a v) := by
  have hQ := isBody_Q a v
  have hm : ∀ c ∈ ({a, a + v, a + v + turn v, a + turn v} : Set Plane), c ∈ Q a v :=
    fun c hc => subset_convexHull ℝ _ hc
  apply Subset.antisymm
  · intro l hl
    obtain ⟨θ, p, rfl⟩ := exists_mk l
    by_contra hcon
    rw [mem_union, not_or] at hcon
    -- the values at the centre, computed on both diagonals
    have hc : ⟪a, u θ⟫ + ⟪a + v + turn v, u θ⟫ = ⟪a + v, u θ⟫ + ⟪a + turn v, u θ⟫ := by
      simp only [inner_add_left]; ring
    obtain ⟨z, hzl, hzQ⟩ := hl
    have hz : ⟪z, u θ⟫ = p := hzl
    rcases same_side hcon.1 with h1 | h1 <;> rcases same_side hcon.2 with h2 | h2
    · have : Q a v ⊆ {x | ⟪x, u θ⟫ < p} := by
        refine convexHull_min ?_ (convex_halfSpace_lt (isLinearMap_inner θ) p)
        rintro c (rfl | rfl | rfl | rfl)
        exacts [h1.1, h2.1, h1.2, h2.2]
      exact absurd hz (this hzQ).ne
    · linarith [h1.1, h1.2, h2.1, h2.2]
    · linarith [h1.1, h1.2, h2.1, h2.2]
    · have : Q a v ⊆ {x | p < ⟪x, u θ⟫} := by
        refine convexHull_min ?_ (convex_halfSpace_gt (isLinearMap_inner θ) p)
        rintro c (rfl | rfl | rfl | rfl)
        exacts [h1.1, h2.1, h1.2, h2.2]
      exact absurd hz (this hzQ).ne'
  · refine union_subset ?_ ?_ <;> intro l hl <;> refine hl.mono (inter_subset_inter_right _ ?_)
    · exact hQ.2.segment_subset (hm _ (by simp)) (hm _ (by simp))
    · exact hQ.2.segment_subset (hm _ (by simp)) (hm _ (by simp))

/-- The square is the sum of a point and two sides. -/
lemma Q_eq (a v : Plane) : Q a v = {a} + (segment ℝ 0 v + segment ℝ 0 (turn v)) := by
  rw [← convexHull_pair, ← convexHull_pair, ← convexHull_singleton (𝕜 := ℝ) a, ← convexHull_add,
    ← convexHull_add, Q]
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_add]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨x, rfl, 0, ⟨0, by simp, 0, by simp, by simp⟩, by simp⟩
    · exact ⟨a, rfl, v, ⟨v, by simp, 0, by simp, by simp⟩, rfl⟩
    · exact ⟨a, rfl, v + turn v, ⟨v, by simp, turn v, by simp, rfl⟩, by abel⟩
    · exact ⟨a, rfl, turn v, ⟨0, by simp, turn v, by simp, by simp⟩, rfl⟩
  · rintro ⟨_, rfl, _, ⟨y, rfl | rfl, z, rfl | rfl, rfl⟩, rfl⟩ <;> simp [add_assoc]

/-- The perimeter of the square is four times the length of a side. -/
lemma P_Q (a v : Plane) : P (Q a v) = 4 * ‖v‖ := by
  have h1 := isBody_segment 0 v
  have h2 := isBody_segment 0 (turn v)
  have n1 : (segment ℝ 0 v).Nonempty := ⟨0, left_mem_segment ℝ 0 v⟩
  have n2 : (segment ℝ 0 (turn v)).Nonempty := ⟨0, left_mem_segment ℝ 0 _⟩
  rw [Q_eq, P_add (isBody_singleton a) (h1.add h2) (singleton_nonempty a) (n1.add n2),
    P_add h1 h2 n1 n2, P_singleton, P_segment, P_segment, dist_zero_left, dist_zero_left, norm_turn]
  ring

lemma norm_diagonal (v : Plane) : ‖v + turn v‖ = √2 * ‖v‖ ∧ ‖turn v - v‖ = √2 * ‖v‖ := by
  have h2 : (√2 * ‖v‖) ^ 2 = 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num)]
  constructor <;> refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_ <;>
    rw [h2, norm_sq, norm_sq] <;> simp <;> ring

lemma P_D₁ (a v : Plane) : P (D₁ a v) = 2 * (√2 * ‖v‖) := by
  rw [D₁, P_segment, dist_eq_norm, norm_sub_rev, add_assoc, add_sub_cancel_left,
    (norm_diagonal v).1]

lemma P_D₂ (a v : Plane) : P (D₂ a v) = 2 * (√2 * ‖v‖) := by
  rw [D₂, P_segment, dist_eq_norm, norm_sub_rev, add_sub_add_left_eq_sub, (norm_diagonal v).2]

/-- Step 2: the measure of the lines that meet both diagonals. -/
theorem μ_both (a v : Plane) :
    μ (meets (D₁ a v) ∩ meets (D₂ a v)) = ENNReal.ofReal ((4 * √2 - 4) * ‖v‖) := by
  have b1 : IsBody (D₁ a v) := isBody_segment _ _
  have b2 : IsBody (D₂ a v) := isBody_segment _ _
  have h := measure_union_add_inter (μ := μ) (meets (D₁ a v)) (measurableSet_meets b2)
  rw [← meets_diagonal, μ_meets (isBody_Q a v) (Q_nonempty a v),
    μ_meets b1 ⟨_, left_mem_segment ℝ _ _⟩, μ_meets b2 ⟨_, left_mem_segment ℝ _ _⟩, P_Q, P_D₁,
    P_D₂, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have h1 : μ (meets (D₁ a v) ∩ meets (D₂ a v)) =
      ENNReal.ofReal (2 * (√2 * ‖v‖) + 2 * (√2 * ‖v‖)) - ENNReal.ofReal (4 * ‖v‖) := by
    rw [← h, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  rw [h1, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

/-- `x.geo.integral.square.solution`: a line chosen at random among those that meet the square
meets both diagonals with the probability `√2 - 1`. -/
theorem probability (a : Plane) {v : Plane} (hv : v ≠ 0) :
    ProbabilityTheory.cond μ (meets (Q a v)) (meets (D₁ a v) ∩ meets (D₂ a v)) =
      ENNReal.ofReal (√2 - 1) := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsub : meets (Q a v) ∩ (meets (D₁ a v) ∩ meets (D₂ a v)) =
      meets (D₁ a v) ∩ meets (D₂ a v) := by
    rw [meets_diagonal]
    exact inter_eq_right.2 fun l hl => Or.inl hl.1
  rw [ProbabilityTheory.cond_apply (measurableSet_meets (isBody_Q a v)), hsub, μ_both,
    μ_meets (isBody_Q a v) (Q_nonempty a v), P_Q, mul_comm, ← ENNReal.div_eq_inv_mul.trans
      (mul_comm _ _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

end Arche.Lessons.IntegralGeometry.Square
