import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Bisect

open Real

def test (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, p, d => ok p d
  | n + 1, p, d => ok p d ||
      (test ok n (2*p) (2*d) && test ok n (2*p+1) (2*d))

theorem cover {ok : ℕ → ℕ → Bool} {P : ℝ → Prop} {depth : ℕ}
    (pass : ∀ p d : ℕ, 0 < d → p < d → ok p d = true → ∀ x : ℝ,
      |x - 2*π*(↑(2*p+1:ℕ):ℝ)/↑(4*d:ℕ)| ≤ π/↑(2*d:ℕ) → P x)
    (h : test ok depth 0 1 = true) : ∀ x ∈ Set.Icc (0:ℝ) π, P x := by
  intro x hx
  have inside (p d : ℕ) (hd : 0 < d)
      (lo : π * p ≤ x * d) (hi : x * d ≤ π * (p + 1)) :
      |x - 2*π*(↑(2*p+1:ℕ):ℝ)/↑(4*d:ℕ)| ≤ π/↑(2*d:ℕ) := by
    push_cast
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have step (n p d : ℕ) (hd : 0 < d) (hp : p < d)
      (ht : test ok n p d = true)
      (lo : π * p ≤ x * d) (hi : x * d ≤ π * (p + 1)) : P x := by
    induction n generalizing p d with
    | zero => exact pass p d hd hp ht x (inside p d hd lo hi)
    | succ n ih =>
      rw [test, Bool.or_eq_true, Bool.and_eq_true] at ht
      rcases ht with ht | ⟨hl,hr⟩
      · exact pass p d hd hp ht x (inside p d hd lo hi)
      rcases le_total (x * (2*d)) (π * (2*p+1)) with hleft | hright
      · apply ih (2*p) (2*d) (by omega) (by omega) hl <;> push_cast <;> linarith
      · apply ih (2*p+1) (2*d) (by omega) (by omega) hr <;> push_cast <;> linarith
  exact step depth 0 1 (by decide) (by decide) h (by simpa using hx.1) (by simpa using hx.2)

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Bisect
