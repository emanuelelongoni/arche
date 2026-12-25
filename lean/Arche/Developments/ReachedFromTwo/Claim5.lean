import Arche.Lessons.First.W8Division.Coins

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim5

open Arche.Lessons.First.W8Division.Coins

/-!
Certificate for the claim `m5` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
section "Without change".

`Payable a b n` says that `n = a x + b y` with integers `x, y ≥ 0`.
-/

theorem place {a b : ℤ} (hb : 1 ≤ b) (h : Int.gcd a b = 1) (n : ℤ) :
    ∃! p : ℤ × ℤ, (0 ≤ p.1 ∧ p.1 < b) ∧ n = a * p.1 + b * p.2 := by
  obtain ⟨x, y, hs⟩ := standard_exists hb h n
  refine ⟨(x, y), hs, ?_⟩
  rintro ⟨x', y'⟩ hs'
  obtain ⟨h1, h2⟩ := standard_unique hb h hs' hs
  exact Prod.ext h1 h2

/-- The claim `m5`. -/
theorem certificate :
    -- every integer is `3x + 5y` for exactly one pair of integers with `0 ≤ x ≤ 4`
    (∀ n : ℤ, ∃! p : ℤ × ℤ, (0 ≤ p.1 ∧ p.1 ≤ 4) ∧ n = 3 * p.1 + 5 * p.2) ∧
    -- and it can be paid with coins of 3 and 5 exactly if `y ≥ 0` in this pair
    (∀ n x y : ℤ, 0 ≤ x → x ≤ 4 → n = 3 * x + 5 * y → (Payable 3 5 n ↔ 0 ≤ y)) ∧
    -- the half turn
    (∀ x y : ℤ, 3 * (4 - x) + 5 * (-1 - y) = 7 - (3 * x + 5 * y)) ∧
    -- the same for coprime `a, b ≥ 1`
    (∀ a b : ℤ, 1 ≤ a → 1 ≤ b → Int.gcd a b = 1 →
      (∀ n : ℤ, ∃! p : ℤ × ℤ, (0 ≤ p.1 ∧ p.1 < b) ∧ n = a * p.1 + b * p.2) ∧
      (∀ n x y : ℤ, 0 ≤ x → x < b → n = a * x + b * y → (Payable a b n ↔ 0 ≤ y)) ∧
      ∀ x y : ℤ, a * (b - 1 - x) + b * (-1 - y) = a * b - a - b - (a * x + b * y)) := by
  have h35 : Int.gcd 3 5 = 1 := by decide
  refine ⟨fun n => ?_, fun n x y h0 h4 hn => ?_, fun x y => by ring, fun a b ha hb h =>
    ⟨place hb h, fun n x y h0 h1 hn => payable_iff ha hb h ⟨⟨h0, h1⟩, hn⟩, fun x y => by ring⟩⟩
  · have e : ∀ x : ℤ, x ≤ 4 ↔ x < 5 := fun x => by omega
    simp only [e]
    exact place (by norm_num) h35 n
  · exact payable_iff (by norm_num) (by norm_num) h35 ⟨⟨h0, by omega⟩, hn⟩

end Arche.Developments.ReachedFromTwo.Claim5
