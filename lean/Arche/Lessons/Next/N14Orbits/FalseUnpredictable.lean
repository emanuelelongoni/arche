import Arche.Lessons.Next.N14Orbits.Shared
import Arche.Lessons.Approximation.Kronecker

/-! An irrational rotation has a dense orbit and keeps every distance (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.FalseUnpredictable

open Shared

/-- The turn of the circle `ℝ/ℤ` by `α`. -/
def turn (α : ℝ) : UnitAddCircle → UnitAddCircle := fun x => x + (α : UnitAddCircle)

/-- `T^n(x) = x + nα`. -/
theorem turn_iterate (α : ℝ) (n : ℕ) (x : UnitAddCircle) :
    (turn α)^[n] x = x + ((n * α : ℝ) : UnitAddCircle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, turn, add_assoc, ← AddCircle.coe_add]
    congr 2
    push_cast
    ring

theorem turn_continuous (α : ℝ) : Continuous (turn α) := continuous_id.add continuous_const

/-- An integer is `0` on the circle. -/
theorem int_zero (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩

/-- The orbit of `0` is dense, by `nt.approx.kronecker`. -/
theorem dense_orbit {α : ℝ} (ia : Irrational α) :
    Dense (Set.range fun n : ℕ => (turn α)^[n] 0) := by
  rw [Metric.dense_iff]
  intro x ε ε0
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  obtain ⟨n, m, n1, l, r⟩ :=
    Arche.Lessons.Approximation.Kronecker.smallSteps ia (show x - ε < x + ε by linarith)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  push_cast at l r
  refine ⟨(turn α)^[n] 0, ?_, n, rfl⟩
  have e : (turn α)^[n] 0 = ((n * α - m : ℝ) : UnitAddCircle) := by
    rw [turn_iterate, zero_add, AddCircle.coe_sub, int_zero, sub_zero]
  change dist ((turn α)^[n] 0) (x : UnitAddCircle) < ε
  rw [e, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  calc _ ≤ |n * α - m - x - (0 : ℤ)| := round_le _ 0
    _ < ε := by rw [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith

/-- Every distance is kept. -/
theorem keeps (α : ℝ) (n : ℕ) (x y : UnitAddCircle) :
    dist ((turn α)^[n] x) ((turn α)^[n] y) = dist x y := by
  have : (turn α)^[n] x - (turn α)^[n] y = x - y := by
    rw [turn_iterate, turn_iterate, add_sub_add_right_eq_sub]
  rw [dist_eq_norm, this, dist_eq_norm]

/-- For `ε ≤ c` no point nearer to `x` than `ε` ever reaches the distance `c`. -/
theorem not_sensitive (α : ℝ) : ¬ Sensitive (turn α) := by
  rintro ⟨c, c0, h⟩
  obtain ⟨y, near, n, far⟩ := h 0 c c0
  rw [keeps] at far
  exact absurd near (not_lt.mpr far)

/-- There is no periodic point, because `nα` is not an integer for `n ≥ 1`. -/
theorem no_periodic {α : ℝ} (ia : Irrational α) (x : UnitAddCircle) (n : ℕ) (n1 : 1 ≤ n) :
    (turn α)^[n] x ≠ x := by
  intro h
  rw [turn_iterate, add_eq_left] at h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul, mul_one] at hm
  exact (ia.natCast_mul (by omega : n ≠ 0)).ne_int m hm.symm

theorem circle_infinite : Infinite UnitAddCircle := by
  -- the orbit of `0` under an irrational turn has no repetition
  have ia := irrational_sqrt_two
  refine Infinite.of_injective (fun n : ℕ => (turn (√2))^[n] 0) ?_
  have key : ∀ i j : ℕ, i < j → (turn (√2))^[i] 0 ≠ (turn (√2))^[j] 0 := by
    intro i j ij e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ij
    rw [show i + k + 1 = (k + 1) + i by ring, Function.iterate_add_apply] at e
    exact no_periodic ia _ (k + 1) (by omega) e.symm
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key i j h)
  · exact h
  · exact absurd e.symm (key j i h)

/-- `top.orbits.false-unpredictable.witness`: every irrational turn of the circle is a continuous
map of an infinite compact metric space with a dense orbit that keeps all distances, does not depend
sensitively on the start and has no periodic point; so the claim is false. -/
theorem witness :
    (∀ x y : ℝ, dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - round (x - y)|) ∧
    (∀ α : ℝ, Irrational α →
      CompactSpace UnitAddCircle ∧ Infinite UnitAddCircle ∧ Continuous (turn α) ∧
      Dense (Set.range fun n : ℕ => (turn α)^[n] 0) ∧
      (∀ (n : ℕ) (x y : UnitAddCircle),
        dist ((turn α)^[n] x) ((turn α)^[n] y) = dist x y) ∧
      ¬ Sensitive (turn α) ∧
      ∀ (x : UnitAddCircle) (n : ℕ), 1 ≤ n → (turn α)^[n] x ≠ x) ∧
    ¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Infinite X] (T : X → X), Continuous T →
      (∃ x, Dense (Set.range fun n : ℕ => T^[n] x)) → Sensitive T := by
  refine ⟨fun x y => ?_, fun α ia => ⟨inferInstance, circle_infinite, turn_continuous α,
    dense_orbit ia, keeps α, not_sensitive α, no_periodic ia⟩, fun claim => ?_⟩
  · rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  · have := circle_infinite
    exact not_sensitive (√2) (claim UnitAddCircle (turn (√2)) (turn_continuous _)
      ⟨0, dense_orbit irrational_sqrt_two⟩)

end Arche.Lessons.Next.N14Orbits.FalseUnpredictable
