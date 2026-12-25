import Arche.Lessons.Next.N1Cancel.Corner

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.corner.six-is-one`, stated in the section
"A one for each, and none for all".

The places of a sequence are counted from `0`, so the place `n` of the reading is `n - 1` here, and
the first `k` places are those with a number less than `k`. Products are taken place by place.
-/

open Filter Topology Arche.Lessons.Next.N1Cancel.Corner

/-- The sequence whose first `k` terms are `1` and whose other terms are `0`. -/
def stair (k : ℕ) : ℕ → ℝ := fun n => if n < k then 1 else 0

/-- The sequences that are `0` after the first `k` places. -/
def Short (k : ℕ) : Set (ℕ → ℝ) := {x | ∀ n, k ≤ n → x n = 0}

theorem stair_mul_iff (k : ℕ) (x : ℕ → ℝ) : stair k * x = x ↔ x ∈ Short k := by
  constructor
  · intro h n hn
    have h1 := congrFun h n
    rw [Pi.mul_apply, stair, ite_eq_right (not_lt.2 hn), zero_mul] at h1
    exact h1.symm
  · intro h
    funext n
    by_cases hn : n < k
    · simp [stair, hn]
    · simp [stair, hn, h n (not_lt.1 hn)]

/-- The claim `m6`. -/
theorem certificate :
    -- sums and products of sequences with limit `0` have limit `0`
    (∀ x y : ℕ → ℝ, Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 0) →
      Tendsto (x + y) atTop (𝓝 0) ∧ Tendsto (x * y) atTop (𝓝 0)) ∧
    -- whatever leaves all these sequences as they are is the sequence `1, 1, 1, …`
    (∀ e : ℕ → ℝ, (∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → e * x = x) → e = fun _ => 1) ∧
    -- there is no such sequence among them
    (¬ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → e * x = x) ∧
    -- the stairs: each is a one for a larger part than the one before, and none for all
    (∀ k, (stair k ∈ Short k ∧ ∀ x ∈ Short k, stair k * x = x ∧ x * stair k = x) ∧
      Short k ⊂ Short (k + 1) ∧ (∀ x ∈ Short k, Tendsto x atTop (𝓝 0)) ∧
      ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ stair k * x ≠ x) ∧
    -- the sequences `t1 + x` are the convergent ones
    {s : ℕ → ℝ | ∃ (t : ℝ) (x : ℕ → ℝ), Tendsto x atTop (𝓝 0) ∧ s = t • (1 : ℕ → ℝ) + x} =
      {s | ∃ t, Tendsto s atTop (𝓝 t)} := by
  have short : ∀ k, ∀ x ∈ Short k, Tendsto x atTop (𝓝 0) := fun k x hx =>
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => (hx n hn).symm⟩)
  have force : ∀ e : ℕ → ℝ, (∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → e * x = x) → e = fun _ => 1 := by
    intro e h
    funext n
    have h1 := congrFun (h (Pi.single n 1) (short (n + 1) _ fun m hm =>
      Pi.single_eq_of_ne (by omega) _)) n
    simpa using h1
  have own : ∀ k, stair k ∈ Short k := fun k n hn => ite_eq_right (not_lt.2 hn)
  have new : ∀ k, stair (k + 1) ∉ Short k := fun k h => by
    have := h k le_rfl
    simp [stair] at this
  refine ⟨fun x y hx hy => ⟨?_, ?_⟩, force, ?_, ?_,
    (Set.ext convergent_iff).symm⟩
  · have h := hx.add hy
    rw [add_zero] at h
    exact h
  · have h := hx.mul hy
    rw [mul_zero] at h
    exact h
  · rintro ⟨e, he, h⟩
    rw [force e h] at he
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)
  · intro k
    refine ⟨⟨own k, fun x hx => ⟨(stair_mul_iff k x).2 hx, ?_⟩⟩, ⟨?_, fun h => new k (h (own _))⟩,
      short k, stair (k + 1), short _ _ (own _), fun h => new k ((stair_mul_iff k _).1 h)⟩
    · rw [mul_comm]
      exact (stair_mul_iff k x).2 hx
    · exact fun x hx n hn => hx n (by omega)

end Arche.Developments.SixIsOne.Claim6
