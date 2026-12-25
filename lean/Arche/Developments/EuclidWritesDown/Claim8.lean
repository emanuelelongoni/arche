import Arche.Developments.EuclidWritesDown.Common
import Mathlib.Data.Nat.Fib.Basic

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.digits.euclid.what-euclid-writes-down`.

`Nat.fib` has `fib 1 = fib 2 = 1`. The number of divisions is the number of quotients.
-/

/-- The lower bounds, by induction on the smaller number. -/
theorem bounds (b : ℕ) : ∀ a : ℕ, 1 ≤ b → b < a →
    Nat.fib ((quotients a b).length + 1) ≤ b ∧ Nat.fib ((quotients a b).length + 2) ≤ a := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hab
    rw [quotients_pos a hb, List.length_cons]
    rcases Nat.eq_zero_or_pos (a % b) with h | h
    · rw [h, quotients_zero, List.length_nil]
      have h2 : Nat.fib 2 = 1 := rfl
      have h3 : Nat.fib 3 = 2 := rfl
      change Nat.fib 2 ≤ b ∧ Nat.fib 3 ≤ a
      omega
    · obtain ⟨h1, h2⟩ := ih _ (Nat.mod_lt a hb) b h (Nat.mod_lt a hb)
      refine ⟨h2, ?_⟩
      have e := Nat.div_add_mod a b
      have q : 1 ≤ a / b := Nat.div_pos hab.le hb
      have : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b q
      have f : Nat.fib ((quotients b (a % b)).length + 1 + 2) =
        Nat.fib ((quotients b (a % b)).length + 1) + Nat.fib ((quotients b (a % b)).length + 2) :=
          Nat.fib_add_two
      omega

/-- Two consecutive Fibonacci numbers need as many divisions as claimed. -/
theorem fibonacci (n : ℕ) : (quotients (Nat.fib (n + 3)) (Nat.fib (n + 2))).length = n + 1 := by
  induction n with
  | zero =>
    change (quotients 2 1).length = 1
    simp [quotients_pos, quotients_zero]
  | succ n ih =>
    have lt : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
    have e : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    rw [quotients_pos _ (by change 0 < Nat.fib (n + 3); omega), List.length_cons, e]
    change (quotients (Nat.fib (n + 3))
      ((Nat.fib (n + 2) + Nat.fib (n + 3)) % Nat.fib (n + 3))).length + 1 = _
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt lt, ih]

/-- The claim `m8`. -/
theorem certificate :
    -- the Fibonacci numbers begin with 1, 1
    (Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ ∀ k, Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k) ∧
    -- if a > b ≥ 1 need N divisions, then b ≥ F_{N+1} and a ≥ F_{N+2}
    (∀ a b N : ℕ, 1 ≤ b → b < a → (quotients a b).length = N →
      Nat.fib (N + 1) ≤ b ∧ Nat.fib (N + 2) ≤ a) ∧
    -- and for N ≥ 1 the pair F_{N+2}, F_{N+1} needs exactly N divisions
    (∀ N : ℕ, 1 ≤ N → Nat.fib (N + 1) < Nat.fib (N + 2) ∧ 1 ≤ Nat.fib (N + 1) ∧
      (quotients (Nat.fib (N + 2)) (Nat.fib (N + 1))).length = N) := by
  refine ⟨⟨rfl, rfl, fun k => ?_⟩, ?_, fun N hN => ?_⟩
  · rw [Nat.fib_add_two, Nat.add_comm]
  · rintro a b N hb hab rfl
    exact bounds b a hb hab
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact ⟨Nat.fib_lt_fib_succ (by omega), Nat.fib_pos.mpr (by omega), fibonacci n⟩

end Arche.Developments.EuclidWritesDown.Claim8
