import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Near can mean something else".
-/

/-- The step `x - (x² - 2)` on the whole numbers. -/
def T (x : ℤ) : ℤ := x - (x ^ 2 - 2)

/-- The step keeps the remainder 4 modulo 7. -/
theorem stays {x : ℤ} (hx : x ≡ 4 [ZMOD 7]) : T x ≡ 4 [ZMOD 7] := by
  have : T x ≡ 4 - (4 ^ 2 - 2) [ZMOD 7] := hx.sub ((hx.pow 2).sub_right 2)
  exact this.trans (by decide)

/-- The step has the factor `1/7`: one more power of 7. -/
theorem closer {x x' : ℤ} (hx : x ≡ 4 [ZMOD 7]) (hx' : x' ≡ 4 [ZMOD 7]) {k : ℕ}
    (h : (7 : ℤ) ^ k ∣ x - x') : (7 : ℤ) ^ (k + 1) ∣ T x - T x' := by
  have e : T x - T x' = (x - x') * (1 - (x + x')) := by unfold T; ring
  have d : (7 : ℤ) ∣ 1 - (x + x') := by
    have : x + x' ≡ 1 [ZMOD 7] := (hx.add hx').trans (by decide)
    exact this.dvd
  rw [e, pow_succ]
  exact mul_dvd_mul h d

/-- The claim `m10`. -/
theorem certificate :
    -- the walk from 4
    (T 4 = -10 ∧ T (-10) = -108) ∧
    -- the errors
    ((4 : ℤ) ^ 2 - 2 = 2 * 7 ∧ (-10 : ℤ) ^ 2 - 2 = 2 * 7 ^ 2 ∧
      (-108 : ℤ) ^ 2 - 2 = 34 * 7 ^ 3) ∧
    -- two walkers come closer, and stay among the numbers with the remainder 4
    (∀ x x' : ℤ, x ≡ 4 [ZMOD 7] → x' ≡ 4 [ZMOD 7] → ∀ k : ℕ, (7 : ℤ) ^ k ∣ x - x' →
      (7 : ℤ) ^ (k + 1) ∣ T x - T x') ∧
    (∀ x : ℤ, x ≡ 4 [ZMOD 7] → T x ≡ 4 [ZMOD 7]) ∧
    -- after `n - 1` steps two walkers have the same remainder modulo `7ⁿ`
    (∀ x x' : ℤ, x ≡ 4 [ZMOD 7] → x' ≡ 4 [ZMOD 7] → ∀ n : ℕ, 1 ≤ n →
      T^[n - 1] x ≡ T^[n - 1] x' [ZMOD 7 ^ n]) ∧
    -- a walk is never farther from any of its places than its longest step
    ∀ (w : ℕ → ℤ) (k : ℕ), (∀ i, (7 : ℤ) ^ k ∣ w (i + 1) - w i) →
      ∀ i j, (7 : ℤ) ^ k ∣ w i - w j := by
  refine ⟨by decide, by norm_num, fun x x' hx hx' k => closer hx hx', fun x => stays,
    fun x x' hx hx' n hn => ?_, fun w k h i j => ?_⟩
  · have all (m : ℕ) : T^[m] x ≡ 4 [ZMOD 7] ∧ T^[m] x' ≡ 4 [ZMOD 7] ∧
        (7 : ℤ) ^ (m + 1) ∣ T^[m] x - T^[m] x' := by
      induction m with
      | zero => exact ⟨hx, hx', by simpa using (hx.trans hx'.symm).symm.dvd⟩
      | succ m ih =>
        simp only [Function.iterate_succ_apply']
        exact ⟨stays ih.1, stays ih.2.1, closer ih.1 ih.2.1 ih.2.2⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (Int.modEq_iff_dvd.2 (all m).2.2).symm
  · have start (i : ℕ) : (7 : ℤ) ^ k ∣ w i - w 0 := by
      induction i with
      | zero => simp
      | succ i ih => simpa using dvd_add (h i) ih
    simpa using dvd_sub (start i) (start j)

end Arche.Developments.OneProof.Claim10
