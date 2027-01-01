import Arche.Developments.ASpaceFromItsRing.Claim3
import Arche.Lessons.First.W6Points.Continuous

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim7

open Set
open Arche.Lessons.First.W6Points.Continuous (M mem_M step2)

/-!
Certificate for the note `primes` of `dev.ring.points.functions.a-space-from-its-ring`: in the ring `C(Icc 0 1, ℝ)` of
the continuous real functions on `0 ≤ t ≤ 1` not every prime ideal is maximal. `ℕ → ℝ` is the ring of all real
sequences, `N` is the ideal that the note calls `M`, and `M x` is the ideal of the functions that are `0` at `x`. The
sequences that are `0` from some place on are taken from `Claim3`, and that every maximal ideal is some `M x` from the
lesson `ring.points.continuous`.
-/

/-- The point `1/(n+1)` of the interval. For `n = 0, 1, 2, …` these are `1, 1/2, 1/3, …`. -/
noncomputable def place (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- The homomorphism that takes `f` to the sequence `f(1), f(1/2), f(1/3), …`. -/
noncomputable def restrict : C(Icc (0 : ℝ) 1, ℝ) →+* (ℕ → ℝ) where
  toFun f n := f (place n)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The note `primes`. -/
theorem certificate :
    (∃ N : Ideal (ℕ → ℝ), N.IsMaximal ∧ ∀ s : ℕ → ℝ, (∃ m, ∀ n, m ≤ n → s n = 0) → s ∈ N) ∧
    ∀ N : Ideal (ℕ → ℝ), N.IsMaximal → (∀ s : ℕ → ℝ, (∃ m, ∀ n, m ≤ n → s n = 0) → s ∈ N) →
      ∃ P : Ideal C(Icc (0 : ℝ) 1, ℝ), (∀ f, f ∈ P ↔ (fun n => f (place n)) ∈ N) ∧
        P.IsPrime ∧ (∀ x, P ≠ M x) ∧ ¬ P.IsMaximal := by
  constructor
  · have proper : Claim3.eventuallyZero ℝ ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      rintro ⟨m, hm⟩
      exact one_ne_zero (hm m le_rfl)
    obtain ⟨N, hN, le⟩ := Ideal.exists_le_maximal _ proper
    exact ⟨N, hN, fun _ hs => le hs⟩
  · intro N hN zero
    have prime : N.IsPrime := hN.isPrime
    have mem (f : C(Icc (0 : ℝ) 1, ℝ)) : f ∈ N.comap restrict ↔ (fun n => f (place n)) ∈ N := Iff.rfl
    have other (x : Icc (0 : ℝ) 1) : N.comap restrict ≠ M x := by
      intro eq
      rcases x.2.1.eq_or_lt with x0 | px
      · -- the function `t` is `0` at `0`, but its sequence has the inverse `n + 1`
        let t : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ), by fun_prop⟩
        have ht : t ∈ M x := x0.symm
        rw [← eq, mem] at ht
        refine hN.ne_top ((Ideal.eq_top_iff_one N).2 ?_)
        have one : (fun n : ℕ => (n : ℝ) + 1) * (fun n => t (place n)) = 1 := by
          funext n
          change ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1
          exact mul_one_div_cancel (by positivity)
        rw [← one]
        exact N.mul_mem_left _ ht
      · -- the larger of `0` and `t - x/2` is not `0` at `x`, but its sequence is `0` from some place on
        let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => max 0 ((t : ℝ) - x / 2), by fun_prop⟩
        have hg : g ∈ N.comap restrict := by
          rw [mem]
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos px)
          refine zero _ ⟨m, fun n hn => max_eq_left (sub_nonpos.2 ?_)⟩
          exact (Nat.one_div_le_one_div hn).trans hm.le
        rw [eq] at hg
        have gx : max 0 ((x : ℝ) - x / 2) = 0 := mem_M.1 hg
        linarith [le_max_right 0 ((x : ℝ) - x / 2)]
    refine ⟨N.comap restrict, mem, prime.comap restrict, other, fun hP => ?_⟩
    -- every maximal ideal is some `M x`
    obtain ⟨x, hx⟩ := step2 _ hP
    exact other x hx.symm

end Arche.Developments.ASpaceFromItsRing.Claim7
