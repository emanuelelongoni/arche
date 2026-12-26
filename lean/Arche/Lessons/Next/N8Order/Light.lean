import Arche.Lessons.Next.N8Order.Crossed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! `x.set.order.light.solution`: two directions of light, and points on a circle. -/

namespace Arche.Lessons.Next.N8Order.Light

open Rankings Scales Crossed

/-- The event `p` can act on the event `q`: the distance of the places is at most the time between
them. An event is a pair (time, place). -/
def CanAct {P : Type*} [MetricSpace P] (p q : ℝ × P) : Prop := dist p.2 q.2 ≤ q.1 - p.1

/-- By the triangle inequality this is a partial order. -/
lemma canAct_order (P : Type*) [MetricSpace P] : IsPartialOrder (ℝ × P) CanAct where
  refl p := by simp [CanAct]
  trans p q r h1 h2 := by
    unfold CanAct at *
    linarith [dist_triangle p.2 q.2 r.2]
  antisymm p q h1 h2 := by
    unfold CanAct at *
    rw [dist_comm] at h2
    have h0 := dist_nonneg (x := p.2) (y := q.2)
    exact Prod.ext (by linarith) (dist_le_zero.mp (by linarith))

/-! ### Step 1: the line -/

/-- The two scales `t + x` and `t - x`. -/
lemma line_scales (p q : ℝ × ℝ) : CanAct p q ↔ p.1 + p.2 ≤ q.1 + q.2 ∧ p.1 - p.2 ≤ q.1 - q.2 := by
  rw [CanAct, dist_comm, Real.dist_eq, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Step 1. The order of the events on a line has dimension `2`. -/
theorem line_dimension : HasDimension (CanAct (P := ℝ)) 2 := by
  refine ⟨⟨one_le_two, ?_⟩, ?_⟩
  · exact rankings_of_scales (canAct_order ℝ) (C := fun _ => ℝ)
      (f := ![fun p => p.1 + p.2, fun p => p.1 - p.2]) fun p q => by
        rw [line_scales, Fin.forall_fin_two]; rfl
  · -- one ranking is not enough: `(0, 0)` and `(0, 1)` are incomparable
    rintro k ⟨h1, R, hR⟩
    by_contra hk
    obtain rfl : k = 1 := by omega
    have := (hR.ranking 0).total
    have one : ∀ p q, R 0 p q → CanAct p q := fun p q h =>
      (hR.iff p q).mpr fun i => by rwa [Subsingleton.elim i 0]
    rcases total_of (R 0) ((0, 0) : ℝ × ℝ) (0, 1) with h | h
    · have := (line_scales _ _).mp (one _ _ h)
      norm_num at this
    · have := (line_scales _ _).mp (one _ _ h)
      norm_num at this

/-! ### Step 2: points on a circle -/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- There are infinitely many points on the circle with radius `1` and centre `0`. -/
lemma circle_points : ∃ c : ℕ → Plane, Function.Injective c ∧ ∀ i, ‖c i‖ = 1 := by
  refine ⟨fun i => !₂[Real.cos (1 / (i + 1)), Real.sin (1 / (i + 1))], fun i j h => ?_, fun i => ?_⟩
  · have hc : Real.cos (1 / (i + 1)) = Real.cos (1 / (j + 1)) := by
      simpa using congrArg (fun v : Plane => v 0) h
    have mem : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ∈ Set.Icc 0 Real.pi := fun k =>
      ⟨by positivity, by
        have : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [Real.two_le_pi]⟩
    have := Real.injOn_cos (mem i) (mem j) hc
    rw [one_div, one_div, inv_inj] at this
    exact_mod_cast add_right_cancel this
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The point `-c` of the circle has the distance `2` from `c`. -/
lemma dist_opposite {c : Plane} (hc : ‖c‖ = 1) : dist c (-c) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ c, norm_smul, hc]
  norm_num

/-- It has a smaller distance from each other point of the circle. -/
lemma dist_other {c d : Plane} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hne : d ≠ c) : dist d (-c) < 2 := by
  rw [dist_eq_norm, sub_neg_eq_add]
  have h := parallelogram_law_with_norm ℝ d c
  have pos : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [hc, hd] at h
  nlinarith [norm_nonneg (d + c)]

/-- Step 2. For every `n ≥ 2` there are `n` crossed pairs of events in the plane. -/
theorem crossed_events {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : Fin n → ℝ × Plane, ∀ i j, CanAct (a i) (b j) ↔ i ≠ j := by
  classical
  obtain ⟨c, inj, hc⟩ := circle_points
  -- `r i` is the largest distance of `-c i` from the other points
  have largest : ∀ i : Fin n, ∃ r < (2 : ℝ), ∀ j ≠ i, dist (c j) (-c i) ≤ r := by
    intro i
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i)
      (fun j : Fin n => dist (c j) (-c i)) ⟨j, by simp [hj]⟩
    refine ⟨_, dist_other (hc i) (hc m) fun e => ?_, fun j hj => hmax j (by simp [hj])⟩
    exact (Finset.ne_of_mem_erase hm) (Fin.ext (inj e))
  choose r hr2 hr using largest
  refine ⟨fun i => (0, c i), fun i => (r i, -c i), fun i j => ⟨?_, fun hij => ?_⟩⟩
  · rintro h rfl
    simp only [CanAct, dist_opposite (hc i), sub_zero] at h
    exact absurd h (not_le.mpr (hr2 i))
  · simpa [CanAct] using hr j i hij

/-! ### Step 3: no finite number is enough -/

/-- `x.set.order.light.solution`. (a) `CanAct` is the relation of the problem, a partial order; on the
line it is given by the scales `t + x` and `t - x` and has dimension `2`. (b) In the plane it is a partial
order; for every `n ≥ 2` there are events that need at least `n` rankings, and no finite number of
rankings determines the order. -/
theorem light :
    (IsPartialOrder (ℝ × ℝ) CanAct ∧
      (∀ t x t' x' : ℝ, CanAct (t, x) (t', x') ↔ |x' - x| ≤ t' - t) ∧
      (∀ t x t' x' : ℝ, CanAct (t, x) (t', x') ↔ t + x ≤ t' + x' ∧ t - x ≤ t' - x') ∧
      HasDimension (CanAct (P := ℝ)) 2) ∧
    (IsPartialOrder (ℝ × Plane) CanAct ∧
      (∀ n ≥ 2, ∃ a b : Fin n → ℝ × Plane, (∀ i j, CanAct (a i) (b j) ↔ i ≠ j) ∧
        ∀ (k : ℕ) (R : Fin k → ℝ × Plane → ℝ × Plane → Prop), Determine CanAct R → n ≤ k) ∧
      ¬ ∃ (k : ℕ) (R : Fin k → ℝ × Plane → ℝ × Plane → Prop), Determine CanAct R) := by
  have many : ∀ n ≥ 2, ∃ a b : Fin n → ℝ × Plane, (∀ i j, CanAct (a i) (b j) ↔ i ≠ j) ∧
      ∀ (k : ℕ) (R : Fin k → ℝ × Plane → ℝ × Plane → Prop), Determine CanAct R → n ≤ k := by
    intro n hn
    obtain ⟨a, b, hab⟩ := crossed_events hn
    exact ⟨a, b, hab, fun k R hR => by simpa using card_le hab hR⟩
  refine ⟨⟨canAct_order ℝ, fun t x t' x' => ?_, fun t x t' x' => line_scales _ _, line_dimension⟩,
    canAct_order Plane, many, ?_⟩
  · rw [CanAct, dist_comm, Real.dist_eq]
  · rintro ⟨k, R, hR⟩
    obtain ⟨-, -, -, h⟩ := many (k + 2) (by omega)
    have := h k R hR
    omega

end Arche.Lessons.Next.N8Order.Light
