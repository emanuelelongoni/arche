import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim9

/-!
Certificate for the claim `m9` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the note
"Square again and again".
-/

/-- `Calculation a n l`: starting from `a` alone, `n` multiplications were made, each of two numbers
already reached (`a` itself or earlier products, the same number twice being allowed), and `l` lists
the numbers reached. -/
inductive Calculation {M : Type*} [Mul M] (a : M) : ℕ → List M → Prop
  | start : Calculation a 0 [a]
  | mul {n : ℕ} {l : List M} {x y : M} (h : Calculation a n l) (hx : x ∈ l) (hy : y ∈ l) :
      Calculation a (n + 1) (x * y :: l)

theorem Calculation.base_mem {M : Type*} [Mul M] {a : M} {n : ℕ} {l : List M}
    (h : Calculation a n l) : a ∈ l := by
  induction h with
  | start => simp
  | mul _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Halve the exponent: `a ^ e` comes from `a ^ (e / 2)` by a square and at most one product
with `a`. -/
theorem reach {M : Type*} [Monoid M] (a : M) (e : ℕ) (he : 1 ≤ e) :
    ∃ n l, Calculation a n l ∧ a ^ e ∈ l ∧ n + 2 ≤ 2 * (Nat.digits 2 e).length := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases Nat.eq_or_lt_of_le he with rfl | h2
    · exact ⟨0, [a], .start, by simp, by simp⟩
    · obtain ⟨n, l, hc, hm, hn⟩ := ih (e / 2) (by omega) (by omega)
      have hd : (Nat.digits 2 e).length = (Nat.digits 2 (e / 2)).length + 1 := by
        rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons]
      have hs := hc.mul hm hm
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · refine ⟨n + 1, _, hs, ?_, by omega⟩
        rw [← pow_add, show e / 2 + e / 2 = e by omega]
        exact List.mem_cons_self
      · refine ⟨n + 2, _, hs.mul List.mem_cons_self hs.base_mem, ?_, by omega⟩
        rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
        exact List.mem_cons_self

/-- The claim `m9`, for the integers and also modulo every `m`, as the numbers `a` may be taken from
any set with an associative multiplication and a 1: if `e` has exactly `k ≥ 1` binary digits, then
`a ^ e` is reached from `a` by fewer than `2 k` multiplications. -/
theorem certificate {M : Type*} [Monoid M] (a : M) (k : ℕ) (hk : 1 ≤ k) (e : ℕ)
    (he : (Nat.digits 2 e).length = k) :
    ∃ n l, Calculation a n l ∧ a ^ e ∈ l ∧ n < 2 * k := by
  have h1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at he
      omega
    · exact h
  obtain ⟨n, l, hc, hm, hn⟩ := reach a e h1
  exact ⟨n, l, hc, hm, by omega⟩

end Arche.Developments.PowersReturn.Claim9
