import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.points.functions.a-space-from-its-ring`, stated in "Where there are more
ideals than points". `ℕ → K` is the ring of all sequences in `K`, and `C(Set.Ioc 0 1, ℝ)` is the ring of the continuous
real functions on `0 < t ≤ 1`.
-/

/-- The sequences that are `0` from some place on. -/
def eventuallyZero (K : Type*) [Field K] : Ideal (ℕ → K) where
  carrier := {f | ∃ m, ∀ n, m ≤ n → f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨k, hk⟩
    refine ⟨max m k, fun n hn => ?_⟩
    rw [Pi.add_apply, hm n (le_trans (le_max_left _ _) hn), hk n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c f ⟨m, hm⟩
    exact ⟨m, fun n hn => by rw [smul_eq_mul, Pi.mul_apply, hm n hn, mul_zero]⟩

/-- The continuous functions on `0 < t ≤ 1` that are `0` for all `t` below some positive number. -/
def zeroNearEnd : Ideal C(Set.Ioc (0 : ℝ) 1, ℝ) where
  carrier := {f | ∃ c : ℝ, 0 < c ∧ ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) < c → f t = 0}
  zero_mem' := ⟨1, one_pos, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨c, hc, h⟩ ⟨d, hd, k⟩
    refine ⟨min c d, lt_min hc hd, fun t ht => ?_⟩
    rw [add_apply, h t (ht.trans_le (min_le_left _ _)), k t (ht.trans_le (min_le_right _ _)), add_zero]
  smul_mem' := by
    rintro e f ⟨c, hc, h⟩
    exact ⟨c, hc, fun t ht => by rw [smul_eq_mul, mul_apply, h t ht, mul_zero]⟩

/-- The claim `m3`. -/
theorem certificate :
    (∀ (K : Type*) [Field K], ∃ J : Ideal (ℕ → K),
      (∀ f, f ∈ J ↔ ∃ m, ∀ n, m ≤ n → f n = 0) ∧ J ≠ ⊤ ∧ (¬ ∃ n, ∀ f ∈ J, f n = 0) ∧
      (∃ M : Ideal (ℕ → K), M.IsMaximal ∧ J ≤ M) ∧
      ∀ M : Ideal (ℕ → K), M.IsMaximal → J ≤ M → ∀ n, ¬ ∀ f, f ∈ M ↔ f n = 0) ∧
    ∃ J : Ideal C(Set.Ioc (0 : ℝ) 1, ℝ),
      (∀ f, f ∈ J ↔ ∃ c : ℝ, 0 < c ∧ ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) < c → f t = 0) ∧ J ≠ ⊤ ∧
      ¬ ∃ x, ∀ f ∈ J, f x = 0 := by
  refine ⟨fun K _ => ?_, zeroNearEnd, fun _ => Iff.rfl, ?_, ?_⟩
  · have single (n : ℕ) : (Pi.single n 1 : ℕ → K) ∈ eventuallyZero K :=
      ⟨n + 1, fun k hk => Pi.single_eq_of_ne (by omega) _⟩
    have proper : eventuallyZero K ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      rintro ⟨m, hm⟩
      exact one_ne_zero (hm m le_rfl)
    refine ⟨eventuallyZero K, fun _ => Iff.rfl, proper, ?_, Ideal.exists_le_maximal _ proper, ?_⟩
    · rintro ⟨n, h⟩
      simpa using h _ (single n)
    · intro M _ le n h
      simpa using (h _).1 (le (single n))
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨c, hc, h⟩
    have m : 0 < min (c / 2) 1 := lt_min (by linarith) one_pos
    exact one_ne_zero (h ⟨min (c / 2) 1, m, min_le_right _ _⟩ ((min_le_left _ _).trans_lt (by linarith)))
  · rintro ⟨x, h⟩
    have px : (0 : ℝ) < x := x.2.1
    have := h ⟨fun t => max ((t : ℝ) - x / 2) 0, by fun_prop⟩
      ⟨x / 2, by linarith, fun t ht => max_eq_right (sub_nonpos.2 ht.le)⟩
    have e : max ((x : ℝ) - x / 2) 0 = 0 := this
    linarith [le_max_left ((x : ℝ) - x / 2) 0]

end Arche.Developments.ASpaceFromItsRing.Claim3
