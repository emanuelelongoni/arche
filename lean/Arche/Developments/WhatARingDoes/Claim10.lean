import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim10

/-!
Certificate for the claim `m10` of `dev.mod.first.action.what-a-ring-does`, stated in the problem
"A map that knows the Fibonacci numbers".

The integers `f 0, f 1, …` are any sequence with `f 0 = 0`, `f 1 = 1` and
`f (n + 1) = f n + f (n - 1)` for `n ≥ 1`. In `End(ℤ²)` the integer `a` is the map `v ↦ av`.
-/

/-- `F(x, y) = (x + y, x)`. -/
def F : AddMonoid.End (ℤ × ℤ) where
  toFun v := (v.1 + v.2, v.1)
  map_zero' := rfl
  map_add' v w := by ext <;> simp [add_add_add_comm]

theorem F_sq : F ^ 2 = F + 1 := by
  rw [pow_two]
  exact DFunLike.ext _ _ fun v => rfl

/-- The map `aF + b` takes `(x, y)` to `(a(x + y) + bx, ax + by)`. -/
theorem comb_apply (a b x y : ℤ) :
    ((a : AddMonoid.End (ℤ × ℤ)) * F + (b : AddMonoid.End (ℤ × ℤ))) (x, y) =
      (a * (x + y) + b * x, a * x + b * y) := by
  change a • (x + y, x) + b • (x, y) = _
  ext <;> simp

/-- The map `aF + b` takes `(0, 1)` to `(a, b)`. -/
theorem comb_at (a b : ℤ) :
    ((a : AddMonoid.End (ℤ × ℤ)) * F + (b : AddMonoid.End (ℤ × ℤ))) (0, 1) = (a, b) := by
  rw [comb_apply]; simp

/-- `F^(n+1) = f_(n+1) F + f_n`. -/
theorem F_pow (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ n, 1 ≤ n → f (n + 1) = f n + f (n - 1)) (n : ℕ) :
    F ^ (n + 1) = (f (n + 1) : AddMonoid.End (ℤ × ℤ)) * F + (f n : AddMonoid.End (ℤ × ℤ)) := by
  induction n with
  | zero => rw [zero_add, pow_one, h1, h0, Int.cast_one, Int.cast_zero, one_mul, add_zero]
  | succ n ih =>
    have h2 : f (n + 1 + 1) = f (n + 1) + f n := hf (n + 1) (by omega)
    rw [pow_succ, ih, add_mul, mul_assoc, ← pow_two, F_sq, h2, Int.cast_add]
    noncomm_ring

/-- The claim `m10`. -/
theorem certificate :
    (∀ x y : ℤ, F (x, y) = (x + y, x)) ∧
    F ^ 2 = F + 1 ∧
    (∀ a b : ℤ,
      ((a : AddMonoid.End (ℤ × ℤ)) * F + (b : AddMonoid.End (ℤ × ℤ))) (0, 1) = (a, b)) ∧
    (∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 1 → (∀ n, 1 ≤ n → f (n + 1) = f n + f (n - 1)) →
      (∀ n, 1 ≤ n →
        F ^ n = (f n : AddMonoid.End (ℤ × ℤ)) * F + (f (n - 1) : AddMonoid.End (ℤ × ℤ))) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n →
        f (m + n) = f m * f n + f m * f (n - 1) + f (m - 1) * f n)) ∧
    -- there is such a sequence: the Fibonacci numbers
    ((Nat.fib 0 : ℤ) = 0 ∧ (Nat.fib 1 : ℤ) = 1 ∧
      ∀ n, 1 ≤ n → (Nat.fib (n + 1) : ℤ) = Nat.fib n + Nat.fib (n - 1)) := by
  refine ⟨fun _ _ => rfl, F_sq, comb_at, fun f h0 h1 hf => ⟨?_, ?_⟩, rfl, rfl, ?_⟩
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact F_pow f h0 h1 hf n
  · intro m n hm hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    -- compare `F^(m+n)` and `F^m F^n` at the point `(0, 1)`
    have e : (F ^ (m + 1 + n + 1)) (0, 1) = (F ^ (m + 1)) ((F ^ (n + 1)) (0, 1)) := by
      rw [add_assoc, pow_add]; rfl
    rw [F_pow f h0 h1 hf, F_pow f h0 h1 hf, F_pow f h0 h1 hf, comb_at, comb_at, comb_apply] at e
    have e1 : f (m + 1 + n + 1) = f (m + 1) * (f (n + 1) + f n) + f m * f (n + 1) :=
      congrArg Prod.fst e
    simp only [Nat.add_sub_cancel]
    rw [← add_assoc, e1]
    ring
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.fib_add_two, Nat.add_sub_cancel]
    push_cast; ring

end Arche.Developments.WhatARingDoes.Claim10
