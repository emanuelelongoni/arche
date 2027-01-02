import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Keys

theorem twelve_keys :
    7 ≡ -5 [ZMOD 12] ∧ 7 ≡ 19 [ZMOD 12] ∧ -17 ≡ 7 [ZMOD 12] ∧
    5*7 ≡ 11 [ZMOD 12] ∧ 5*(-5) ≡ 11 [ZMOD 12] ∧
    17*7 ≡ 11 [ZMOD 12] ∧ 2027*4 ≡ 8 [ZMOD 12] := by decide

theorem large_power :
    (7^100 : ℕ) % 1000 = 1 ∧ 7^20 ≡ 1 [ZMOD 1000] ∧
    10^84 ≤ (7^100 : ℕ) ∧ (7^100 : ℕ) < 10^85 := by
  have step : 7^20 ≡ 1 [ZMOD 1000] := by decide
  have last := step.pow 5
  rw [← pow_mul, one_pow] at last
  exact ⟨by exact_mod_cast (show (7^100 : ℤ) % 1000 = 1 from last), step, by decide⟩

theorem no_order (n : ℕ) (hn : 1 ≤ n) (r : ZMod n → ZMod n → Prop)
    (irr : ∀ x, ¬ r x x) (tr : ∀ x y z, r x y → r y z → r x z)
    (shift : ∀ x y z, r x y → r (x+z) (y+z)) : ∀ x y, ¬ r x y := by
  intro x y h
  let d := y - x
  have start : r x (x + d) := by simpa [d] using h
  have walk (k : ℕ) : r x (x + (k+1) • d) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact tr _ _ _ start (by simpa [add_assoc, add_comm d] using shift _ _ d ih)
  have stop := walk (n-1)
  rw [Nat.sub_add_cancel hn, nsmul_eq_mul, CharP.cast_eq_zero (ZMod n) n, zero_mul, add_zero] at stop
  exact irr x stop

theorem no_way_back (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : ZMod n → ℤ, (∀ x y, f (x+y) = f x + f y) → ∀ x, f x = 0) ∧
    (2 ≤ n → ¬ ∃ s : ZMod n → ℤ, (∀ x, (s x : ZMod n) = x) ∧
      ∀ x y, s (x+y) = s x + s y) := by
  have van (f : ZMod n → ℤ) (hf : ∀ x y, f (x+y) = f x + f y) (x : ZMod n) : f x = 0 := by
    have hz : f 0 = 0 := by
      have a := hf 0 0
      rw [zero_add] at a
      omega
    let F : ZMod n →+ ℤ := ⟨⟨f,hz⟩,hf⟩
    have e := map_nsmul F n x
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod n) n, zero_mul, map_zero, nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by omega)
  refine ⟨van, ?_⟩
  rintro h ⟨s, right, hs⟩
  have : Fact (1 < n) := ⟨h⟩
  have e := right 1
  rw [van s hs, Int.cast_zero] at e
  exact zero_ne_one e

def same (a b : ℤ) := a^2 ≡ b^2 [ZMOD 10]

theorem what_if :
    (∀ a b : ℤ, a ≡ b [ZMOD 1]) ∧ (∀ a b : ℤ, a ≡ b [ZMOD 0] ↔ a = b) ∧
    Equivalence same ∧ (∀ a b c d, same a b → same c d → same (a*c) (b*d)) ∧
    same 1 9 ∧ ¬ same (1+1) (1+9) ∧
    0 ≡ 10 [ZMOD 10] ∧ ¬ 2^0 ≡ 2^10 [ZMOD 10] ∧
    (∀ a b : ℤ, Even a → Even b → a ≡ b [ZMOD 10] → a/2 ≡ b/2 [ZMOD 5]) ∧
    2 ≡ 12 [ZMOD 10] ∧ ¬ (2:ℤ)/2 ≡ 12/2 [ZMOD 10] := by
  unfold same
  refine ⟨fun _ _ => Int.modEq_one, fun _ _ => Int.modEq_zero_iff,
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, ?_, by decide, by decide,
    by decide, by decide, ?_, by decide⟩
  · intro a b c d h k
    rw [mul_pow, mul_pow]
    exact h.mul k
  · intro a b _ _ h
    unfold Int.ModEq at *
    omega

end Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Keys
