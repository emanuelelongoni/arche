import Arche.Lessons.Next.N14Orbits.ThreeOrbits

/-! What the step `T = φ₁` owes to its flow: `top.orbits.step-of-a-flow`. -/

namespace Arche.Lessons.Next.N14Orbits.StepOfAFlow

open ThreeOrbits

variable {X : Type*} [TopologicalSpace X]

/-- `n` is the least period of the point `x` under the map `T`. -/
def LeastPeriod (T : X → X) (x : X) (n : ℕ) : Prop := IsLeast {k : ℕ | 1 ≤ k ∧ T^[k] x = x} n

/-- The `k`-th iterate of `φ_a` is `φ_{ka}`. -/
lemma iterate (φ : Flow ℝ X) (a : ℝ) (k : ℕ) (x : X) : (φ a)^[k] x = φ (k * a) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← φ.map_add]
    congr 1
    push_cast
    ring

/-- Step 1: `S = φ_{1/m}`, with the inverse `φ_{-1/m}`, is an `m`-th root of `T`. -/
lemma root (φ : Flow ℝ X) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : X ≃ₜ X, S^[m] = φ 1 ∧ S ∘ φ 1 = φ 1 ∘ S := by
  refine ⟨φ.toHomeomorph (1 / m), ?_, ?_⟩
  · funext x
    have h0 : (m : ℝ) ≠ 0 := by positivity
    have h := iterate φ (1 / m) m x
    rwa [mul_one_div_cancel h0] at h
  · funext x
    change φ (1 / m) (φ 1 x) = φ 1 (φ (1 / m) x)
    rw [← φ.map_add, ← φ.map_add, add_comm]

/-- A circle has infinitely many points. -/
lemma circle_infinite (p : ℝ) (hp : 0 < p) : Infinite (AddCircle p) := by
  have : Fact (0 < p) := ⟨hp⟩
  have h : (Set.Ico (0 : ℝ) (0 + p)).Infinite := Set.Ico_infinite (by linarith)
  exact Set.infinite_univ_iff.1
    ((h.image (AddCircle.injOn_coe_Ico p 0)).mono (Set.subset_univ _))

/-- `top.orbits.step-of-a-flow.proof`: the step `T = φ₁` of a flow on a Hausdorff space has roots of
every order that commute with it; and if `x` has the least period `n ≥ 2` under `T`, then so has
every point of its orbit under the flow, this orbit is homeomorphic to a circle, and `T` has
infinitely many points of the least period `n`. -/
theorem step_of_a_flow [T2Space X] (φ : Flow ℝ X) :
    (∀ m : ℕ, 1 ≤ m → ∃ S : X ≃ₜ X, S^[m] = φ 1 ∧ S ∘ φ 1 = φ 1 ∘ S) ∧
    ∀ (x : X) (n : ℕ), 2 ≤ n → LeastPeriod (φ 1) x n →
      (∀ y ∈ φ.orbit x, LeastPeriod (φ 1) y n) ∧
      (∃ p : ℝ, 0 < p ∧ Nonempty (AddCircle p ≃ₜ φ.orbit x)) ∧
      {y | LeastPeriod (φ 1) y n}.Infinite := by
  refine ⟨root φ, fun x n hn hx => ?_⟩
  obtain ⟨hcases, -, -, -, hcircle, -⟩ := three_orbits φ x
  -- `φ_n(x) = x` and `φ_1(x) ≠ x`
  have hback : φ n x = x := by simpa [iterate] using hx.1.2
  have hmove : φ 1 x ≠ x := fun h => by
    have : n ≤ 1 := hx.2 ⟨le_rfl, h⟩
    omega
  -- all points of the orbit have the least period `n`
  have hall : ∀ y ∈ φ.orbit x, LeastPeriod (φ 1) y n := by
    intro y hy
    have hk : ∀ k : ℕ, (φ 1)^[k] y = y ↔ (φ 1)^[k] x = x := fun k => by
      rw [iterate, iterate, same_times φ x y hy]
    simpa only [LeastPeriod, hk] using hx
  -- the cases (a) and (c) are excluded
  obtain ⟨p, hp⟩ : ∃ p, Circles φ x p := by
    rcases hcases with ha | hb | hc
    · exact absurd (ha 1) hmove
    · exact hb
    · have h0 : (n : ℝ) ≠ 0 := by positivity
      exact absurd (hback.trans (φ.map_zero_apply x).symm) (hc n 0 h0)
  obtain ⟨e⟩ := hcircle p hp
  refine ⟨hall, ⟨p, hp.1, ⟨e⟩⟩, ?_⟩
  have := circle_infinite p hp.1
  have : Infinite (φ.orbit x) := e.toEquiv.infinite_iff.1 this
  exact (Set.infinite_coe_iff.1 this).mono hall

end Arche.Lessons.Next.N14Orbits.StepOfAFlow
