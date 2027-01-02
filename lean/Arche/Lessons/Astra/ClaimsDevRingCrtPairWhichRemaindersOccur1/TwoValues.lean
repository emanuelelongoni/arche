import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsDevRingCrtPairWhichRemaindersOccur1.TwoValues

open Polynomial

theorem certificate (a b r s : ℤ) (_hab : a ≠ b) :
    ((∃ f : ℤ[X], f.eval a = r ∧ f.eval b = s) ↔ a - b ∣ r - s) ∧
    ∀ k : ℤ, r - s = k * (a - b) →
      let f : ℤ[X] := C r + C k * (X - C a)
      f.eval a = r ∧ f.eval b = s := by
  have line (k : ℤ) (hk : r - s = k * (a - b)) :
      let f : ℤ[X] := C r + C k * (X - C a)
      f.eval a = r ∧ f.eval b = s := by
    simp
    linarith
  refine ⟨⟨?_, ?_⟩, line⟩
  · rintro ⟨f, rfl, rfl⟩
    exact sub_dvd_eval_sub a b f
  · rintro ⟨k, hk⟩
    exact ⟨_, line k (hk.trans (mul_comm _ _))⟩

example : ∃ f : ℤ[X], f.eval 2 = 5 ∧ f.eval 5 = -1 :=
  (certificate 2 5 5 (-1) (by decide)).1.mpr ⟨-2, by decide⟩

end Arche.Lessons.Astra.ClaimsDevRingCrtPairWhichRemaindersOccur1.TwoValues
