import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Accumulation
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def estimate (S : X →ₗ[ℝ] X) (n : ℕ) (ε B : ℝ) :=
  ∀ u : ℕ → X, (∀ i < n, ‖S (u i) - u (i+1)‖ ≤ ε) → ‖(S^n) (u 0) - u n‖ ≤ B

lemma accumulated (S : X →ₗ[ℝ] X) (hs : ∀ n : ℕ, ∀ v, ‖(S^n) v‖ ≤ 3 * ‖v‖)
    (n : ℕ) (ε : ℝ) : estimate S n ε (n*3*ε) := by
  intro u hu
  suffices h : ∀ m l : ℕ, m+l = n →
      ‖(S^n) (u 0) - (S^l) (u m)‖ ≤ m*3*ε by simpa using h n 0 rfl
  intro m
  induction m with
  | zero =>
    intro l hl
    simp [← hl]
  | succ m ih =>
    intro l hl
    have e : (S^(l+1)) (u m) = (S^l) (S (u m)) := by rw [pow_succ]; rfl
    have a := ih (l+1) (by omega)
    rw [e] at a
    have b := dist_triangle ((S^n) (u 0)) ((S^l) (S (u m))) ((S^l) (u (m+1)))
    simp only [dist_eq_norm] at b
    have c := hs l (S (u m) - u (m+1))
    rw [map_sub] at c
    push_cast
    linarith [hu m (by omega)]

theorem certificate (S : X →ₗ[ℝ] X) (hs : ∀ n : ℕ, ∀ v, ‖(S^n) v‖ ≤ 3 * ‖v‖) :
    (2:ℝ)/0.01 = 200 ∧ estimate S 200 0.00001 0.006 ∧
    (2:ℝ)/(0.01/2) = 400 ∧ estimate S 400 (0.00001/4) 0.003 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · convert accumulated S hs 200 0.00001 using 1; norm_num
  · convert accumulated S hs 400 (0.00001/4) using 1; norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Accumulation
