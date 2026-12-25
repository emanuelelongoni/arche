import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim5

/-!
Certificate for the claim `m5` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"One for all".
-/

universe u v

/-- If `n` serves for `x`, every larger number serves too: the powers go down. -/
theorem serves_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K}
    (h0 : 0 ≤ x) (h1 : x < 1) {n m : ℕ} (hnm : n ≤ m) (h : x ^ n < 1 / 2) : x ^ m < 1 / 2 :=
  (pow_le_pow_of_le_one h0 h1.le hnm).trans_lt h

/-- To find the first `n` it is enough to look at two neighbouring powers. -/
theorem first {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) (hn : x ^ (n + 1) < 1 / 2)
    (hn' : 1 / 2 ≤ x ^ n) : IsLeast {n : ℕ | x ^ n < 1 / 2} (n + 1) := by
  refine ⟨hn, fun m hm => ?_⟩
  by_contra hlt
  exact absurd (serves_mono h0 h1 (Nat.lt_succ_iff.1 (not_le.1 hlt)) hm) (not_lt.2 hn')

/-- Whatever `n` is, there are `x` so near to 1 that `x ^ n ≥ 1/2`. -/
theorem no_wait (n : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ x ^ n ≥ 1 / 2 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd : (0 : ℝ) < 2 * (n + 1) := by positivity
  have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by rw [div_le_one hd]; linarith
  have h2 : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  refine ⟨1 + -(1 / (2 * (n + 1))), by linarith, by linarith, ?_⟩
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) n)
  have h3 : (n : ℝ) * (1 / (2 * (n + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hd two_pos]; linarith
  linarith

/-- Finitely many cases, and for any two `x` a third that serves wherever one of them does. -/
theorem exchange {X : Type u} {Y : Type v} [Finite Y] [Nonempty Y] (W : X → Y → Prop)
    (h2 : ∀ x x', ∃ z, ∀ y, W x y ∨ W x' y → W z y) (h : ∀ y, ∃ x, W x y) : ∃ x, ∀ y, W x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Y
  have key : ∀ s : Finset Y, ∃ x, ∀ y ∈ s, W x y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x, -⟩ := h (Classical.arbitrary Y)
      exact ⟨x, fun y hy => absurd hy (Finset.notMem_empty y)⟩
    | insert y₀ s _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨x', hx'⟩ := h y₀
      obtain ⟨z, hz⟩ := h2 x x'
      refine ⟨z, fun y hy => hz y ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Or.inr hx'
      · exact Or.inl (hx y hy)
  obtain ⟨x, hx⟩ := key Finset.univ
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

/-- The claim `m5`. -/
theorem certificate :
    -- the table: the first `n` with `x ^ n < 1/2`
    (IsLeast {n : ℕ | (0.5 : ℚ) ^ n < 1 / 2} 2 ∧ IsLeast {n : ℕ | (0.9 : ℚ) ^ n < 1 / 2} 7 ∧
      IsLeast {n : ℕ | (0.99 : ℚ) ^ n < 1 / 2} 69 ∧
      IsLeast {n : ℕ | (0.999 : ℚ) ^ n < 1 / 2} 693) ∧
    -- for every `x` there is an `n`, and every larger number serves too
    (∀ x : ℝ, 0 ≤ x → x < 1 → ∃ n : ℕ, x ^ n < 1 / 2) ∧
    (∀ x : ℝ, 0 ≤ x → x < 1 → ∀ n m : ℕ, n ≤ m → x ^ n < 1 / 2 → x ^ m < 1 / 2) ∧
    -- for every `n` there is an `x` for which it does not serve; so none serves for all
    (∀ n : ℕ, ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ x ^ n ≥ 1 / 2) ∧
    (¬ ∃ n : ℕ, ∀ x : ℝ, 0 ≤ x → x < 1 → x ^ n < 1 / 2) ∧
    -- 693 serves for the four values
    (∀ x ∈ ({0.5, 0.9, 0.99, 0.999} : Set ℚ), x ^ 693 < 1 / 2) ∧
    -- the finite exchange
    ∀ (X : Type u) (Y : Type v) (W : X → Y → Prop), Finite Y → Nonempty Y →
      (∀ x x', ∃ z, ∀ y, W x y ∨ W x' y → W z y) → (∀ y, ∃ x, W x y) → ∃ x, ∀ y, W x y := by
  have a1 : IsLeast {n : ℕ | (0.5 : ℚ) ^ n < 1 / 2} 2 :=
    first (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
  have a2 : IsLeast {n : ℕ | (0.9 : ℚ) ^ n < 1 / 2} 7 :=
    first (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
  have a3 : IsLeast {n : ℕ | (0.99 : ℚ) ^ n < 1 / 2} 69 :=
    first (by norm_num) (by norm_num) 68 (by norm_num) (by norm_num)
  have a4 : IsLeast {n : ℕ | (0.999 : ℚ) ^ n < 1 / 2} 693 :=
    first (by norm_num) (by norm_num) 692
      (by rw [show 692 + 1 = 231 * 3 from rfl, pow_mul]; norm_num)
      (by rw [show 692 = 173 * 4 from rfl, pow_mul]; norm_num)
  refine ⟨⟨a1, a2, a3, a4⟩, fun x h0 h1 => exists_pow_lt_of_lt_one (by norm_num) h1,
    fun x h0 h1 n m => serves_mono h0 h1, no_wait, ?_, ?_, fun X Y W _ _ => exchange W⟩
  · rintro ⟨n, hn⟩
    obtain ⟨x, h0, h1, hx⟩ := no_wait n
    exact absurd (hn x h0 h1) (not_lt.2 hx)
  · rintro x (rfl | rfl | rfl | rfl)
    · exact serves_mono (by norm_num) (by norm_num) (by norm_num) a1.1
    · exact serves_mono (by norm_num) (by norm_num) (by norm_num) a2.1
    · exact serves_mono (by norm_num) (by norm_num) (by norm_num) a3.1
    · exact a4.1

end Arche.Developments.AlwaysAwake.Claim5
