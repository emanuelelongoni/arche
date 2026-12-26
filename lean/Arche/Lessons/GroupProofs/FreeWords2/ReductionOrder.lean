import Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation

/-! Reduction is a partial order on words: every removal step shortens a word by two letters. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder

open FreeGroup FreeWords1.JunctionCancellation

variable {X : Type*}

/-- A removal sequence followed by another one. -/
theorem steps_trans {m n : ℕ} {u v w : List (X × Bool)} (h : Steps m u v) (k : Steps n v w) :
    Steps (m + n) u w := by
  induction h with
  | zero => simpa using k
  | @succ m _ _ _ s _ ih =>
    rw [Nat.add_right_comm]
    exact .succ s (ih k)

/-- `v ≤ u` says that there is a removal sequence from `u` to `v`. -/
theorem red_iff_steps {u v : List (X × Bool)} : Red u v ↔ ∃ n, Steps n u v := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.red⟩
  induction h with
  | refl => exact ⟨0, .zero u⟩
  | tail _ s ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, steps_trans hn (.succ s (.zero _))⟩

/-- Along a removal sequence of length `n` the length drops by `2 n`. -/
theorem steps_length {n : ℕ} {u v : List (X × Bool)} (h : Steps n u v) :
    u.length = v.length + 2 * n := by
  induction h with
  | zero => simp
  | succ s _ ih =>
    have := s.length
    omega

/-- Words of equal length: the sequence has no steps. -/
theorem eq_of_length {n : ℕ} {u v : List (X × Bool)} (h : Steps n u v)
    (e : v.length = u.length) : v = u := by
  have := steps_length h
  obtain rfl : n = 0 := by omega
  cases h
  rfl

theorem antisymm {u v : List (X × Bool)} (h : Red u v) (k : Red v u) : u = v := by
  obtain ⟨m, hm⟩ := red_iff_steps.mp h
  obtain ⟨n, hn⟩ := red_iff_steps.mp k
  have h₁ := steps_length hm
  have h₂ := steps_length hn
  exact (eq_of_length hm (by omega)).symm

theorem exists_step {w : List (X × Bool)} (h : ¬ IsReduced w) : ∃ v, Red.Step w v := by
  simpa [isReduced_iff_not_step] using h

/-- Deleting inverse pairs as long as there are any leads to a reduced word. -/
theorem continue_to_reduced (v : List (X × Bool)) : ∃ m μ, Steps m v μ ∧ IsReduced μ := by
  by_cases h : IsReduced v
  · exact ⟨0, v, .zero v, h⟩
  · obtain ⟨v', s⟩ := exists_step h
    have := s.length
    obtain ⟨m, μ, hm, hμ⟩ := continue_to_reduced v'
    exact ⟨m + 1, μ, .succ s hm, hμ⟩
termination_by v.length

theorem exists_reduced (w : List (X × Bool)) : ∃ μ, Red w μ ∧ IsReduced μ := by
  obtain ⟨_, μ, h, r⟩ := continue_to_reduced w
  exact ⟨μ, h.red, r⟩

/-- `grp.free.reduction-order.proof-length-drops-by-two`. Here `Red u v` means `v ≤ u`, and
`Steps n u v` that there is a removal sequence of length `n` from `u` to `v`.

1. Reduction is a partial order.
2. A removal sequence from `u` to `v` has exactly `(ℓ(u) - ℓ(v)) / 2` steps, the difference being
even; and `v ≤ u` implies `ℓ(v) ≤ ℓ(u)`, with equality only if `v = u`.
3. A word is minimal iff it is reduced.
4. Every word has a reduced word below it. A removal sequence from `w` has at most `ℓ(w) / 2` steps;
if its end is not reduced, some further step is possible, and it can be continued to a reduced
word. -/
theorem reduction_order :
    IsPartialOrder (List (X × Bool)) (fun v u => Red u v) ∧
    (∀ u v : List (X × Bool), Red u v ↔ ∃ n, Steps n u v) ∧
    ((∀ (u v : List (X × Bool)) (n : ℕ), Steps n u v →
        u.length = v.length + 2 * n ∧ n = (u.length - v.length) / 2) ∧
      ∀ u v : List (X × Bool), Red u v →
        v.length ≤ u.length ∧ (v.length = u.length → v = u)) ∧
    (∀ w : List (X × Bool), (∀ v, Red w v → v = w) ↔ IsReduced w) ∧
    (∀ w : List (X × Bool), (∃ μ, Red w μ ∧ IsReduced μ) ∧
      ∀ (n : ℕ) (v : List (X × Bool)), Steps n w v → n ≤ w.length / 2 ∧
        (¬ IsReduced v → ∃ v', Red.Step v v') ∧
        ∃ m μ, Steps m v μ ∧ IsReduced μ ∧ Steps (n + m) w μ ∧ n + m ≤ w.length / 2) := by
  refine ⟨{ refl := fun _ => .refl, trans := fun _ _ _ h k => k.trans h,
            antisymm := fun _ _ h k => antisymm k h }, fun _ _ => red_iff_steps,
    ⟨fun u v n h => ?_, fun u v h => ?_⟩, fun w => ⟨fun h => ?_, fun h v hv => ?_⟩,
    fun w => ⟨exists_reduced w, fun n v h => ⟨?_, exists_step, ?_⟩⟩⟩
  · have := steps_length h
    omega
  · obtain ⟨n, hn⟩ := red_iff_steps.mp h
    have := steps_length hn
    exact ⟨by omega, eq_of_length hn⟩
  · by_contra hw
    obtain ⟨v, s⟩ := exists_step hw
    have := s.length
    rw [h v (Red.Step.to_red s)] at this
    omega
  · obtain ⟨n, hn⟩ := red_iff_steps.mp hv
    cases hn with
    | zero => rfl
    | succ s _ => exact absurd s (isReduced_iff_not_step.mp h _)
  · have := steps_length h
    omega
  · obtain ⟨m, μ, hm, hμ⟩ := continue_to_reduced v
    have k := steps_trans h hm
    have := steps_length k
    exact ⟨m, μ, hm, hμ, k, by omega⟩

end Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder
