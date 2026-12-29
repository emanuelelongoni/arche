import Arche.Lessons.First.W5Near.FiniteDimension
import Arche.Lessons.First.W5Near.UnitBall
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.near.unit-ball.no-dents`, stated in the section
"Can two lengths disagree about a limit?".

`ConvergesTo N x v` says that `N (x k - v)` tends to `0`. In the plane `sup`, `two` and `one` are
the larger of `|x|` and `|y|`, the root of the sum `x² + y²`, and `|x| + |y|`. The second half is the
argument of the text, by a subsequence along which all coordinates converge
(`FiniteDimension.lower`).
-/

open Arche.Lessons.First.W5Near
open NormMetric (IsNorm ConvergesTo coordSum)

/-- The claim `m7`. -/
theorem certificate :
    -- what converges for `b` converges for `a`, to the same limit
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (Na Nb : V → ℝ), IsNorm ℝ Na → IsNorm ℝ Nb →
      ∀ C : ℝ, (∀ v, Na v ≤ C * Nb v) →
        ∀ (x : ℕ → V) (v : V), ConvergesTo Nb x v → ConvergesTo Na x v) ∧
    -- three lengths in the plane
    (∀ x y : ℝ, max |x| |y| ≤ √(x ^ 2 + y ^ 2) ∧ √(x ^ 2 + y ^ 2) ≤ |x| + |y| ∧
      |x| + |y| ≤ 2 * max |x| |y|) ∧
    -- any length on `ℝⁿ` against the sum of the absolute values of the coordinates
    ∀ (n : ℕ), 1 ≤ n → ∀ N : (Fin n → ℝ) → ℝ, IsNorm ℝ N →
      -- `C` is the largest of the lengths of the usual basis vectors
      (∃ C : ℝ, IsGreatest (Set.range fun i : Fin n => N (Pi.single i 1)) C ∧ 0 < C ∧
        ∀ v, N v ≤ C * ∑ i, |v i|) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, c * ∑ i, |v i| ≤ N v := by
  refine ⟨fun V _ _ Na Nb ha _ C h x v hx => hx.of_le ha.nonneg h,
    fun x y => UnitBall.chain (x, y), fun n hn N hN => ⟨?_, ?_⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i : Fin n => N (Pi.single i 1)
    refine ⟨N (Pi.single j 1), ⟨⟨j, rfl⟩, ?_⟩, hN.pos (by simp), fun v => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hj i
    · have := NormMetric.norm_le_coords hN (Pi.basisFun ℝ (Fin n)) v
      simp only [Pi.basisFun_repr, Pi.basisFun_apply, Real.norm_eq_abs] at this
      refine this.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hj i) (abs_nonneg _)
  · obtain ⟨c, hc, h⟩ := FiniteDimension.lower hN (Pi.basisFun ℝ (Fin n))
    exact ⟨c, hc, fun v => by simpa [coordSum] using h v⟩

end Arche.Developments.NoDents.Claim7
