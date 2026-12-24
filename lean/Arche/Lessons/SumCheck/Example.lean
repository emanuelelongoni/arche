import Arche.Lessons.SumCheck.Protocol
import Mathlib.FieldTheory.Finite.Basic

/-!
# Three rounds with numbers, and random numbers that are announced too early

The protocol of `Protocol` for `X₁X₂ + X₂X₃ + 1` over the field with 13 elements, and the prover who
knows the random value before he sends his polynomial.
-/

namespace Arche.Lessons.SumCheck.Example

open Polynomial Finset
open Arche.Lessons.RandomBits.Shared (chance chance_mono chance_not chance_eq)
open Protocol

/-! ### Three rounds -/

section
variable (F : Type) [Field F]

/-- The polynomial `X₁X₂ + X₂X₃ + 1`. -/
noncomputable def g : MvPolynomial (Fin 3) F := .X 0 * .X 1 + .X 1 * .X 2 + 1

lemma g_degree (i : Fin 3) : (g F).degreeOf i ≤ 1 := by
  have one (a b : Fin 3) (h : a ≠ b) : (MvPolynomial.X a * .X b : MvPolynomial (Fin 3) F).degreeOf i ≤ 1 := by
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X]
    split_ifs with h₁ h₂ <;> simp
    exact h (h₁.symm.trans h₂)
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ((MvPolynomial.degreeOf_add_le _ _ _).trans
    (max_le (one 0 1 (by decide)) (one 1 2 (by decide)))) ?_)
  rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; omega

/-- The value of `g` at a point. -/
lemma g_eval (x : Fin 3 → F) : MvPolynomial.eval x (g F) = x 0 * x 1 + x 1 * x 2 + 1 := by simp [g]
end

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

lemma cube_three : (cube 3 0 : Finset (Fin 3 → ZMod 13)) = {![0, 0, 0], ![0, 0, 1], ![0, 1, 0],
    ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by decide
lemma cube_two : (cube 3 1 : Finset (Fin 3 → ZMod 13)) = {![0, 0, 0], ![0, 0, 1], ![0, 1, 0],
    ![0, 1, 1]} := by decide
lemma cube_one : (cube 3 2 : Finset (Fin 3 → ZMod 13)) = {![0, 0, 0], ![0, 0, 1]} := by decide
lemma cube_none : (cube 3 3 : Finset (Fin 3 → ZMod 13)) = {![0, 0, 0]} := by decide

/-- The random values of the example. -/
def r : Fin 3 → ZMod 13 := ![4, 3, 10]

lemma numbers : (13 : (ZMod 13)[X]) = 0 := by
  have : ((13 : ℕ) : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  exact_mod_cast this

/-- The first polynomial of the honest prover does not depend on the random values. -/
lemma first (q : Fin (0 : Fin 3) → ZMod 13) : honestPoly (g (ZMod 13)) 0 q = 2 * X + 5 := by
  rw [honestPoly, show ((0 : Fin 3) : ℕ) + 1 = 1 from rfl, cube_two]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [g, point, Function.update]
  ring

lemma C_four : (C 4 : (ZMod 13)[X]) = 4 := rfl
lemma C_three : (C 3 : (ZMod 13)[X]) = 3 := rfl

lemma second : honestPoly (g (ZMod 13)) 1 (before r 1) = 9 * X + 2 := by
  rw [honestPoly, show ((1 : Fin 3) : ℕ) + 1 = 2 from rfl, cube_one]
  rw [sum_insert (by decide), sum_singleton]
  simp [g, point, Function.update, before, r, C_four]
  ring

lemma third : honestPoly (g (ZMod 13)) 2 (before r 2) = 3 * X := by
  rw [honestPoly, show ((2 : Fin 3) : ℕ) + 1 = 3 from rfl, cube_none, sum_singleton]
  simp [g, point, Function.update, before, r, C_four, C_three]
  linear_combination numbers

/-- logic.interactive.eg-sum-check. The sum is 12, and with the random
values 4, 3, 10 the honest prover sends `2X+5`, `9X+2`, `3X`; the tests, the claims 0, 3, 4 and the
last value are as stated, and the verifier accepts. For the claim 11 the honest first polynomial
fails, `X+5` passes the first test and agrees with the honest one only at 0, so for `r₁ ≠ 0` the next
claim `r₁ + 5` differs from the true sum `2r₁ + 5` over the other variables. Every prover defends the
claim 11 with probability at most `3/13`, and over large fields the bound is as small as one likes. -/
theorem three_rounds :
    (∀ i, (g (ZMod 13)).degreeOf i ≤ 1) ∧ total (g (ZMod 13)) = 12 ∧
    (let P := honest 1 (g (ZMod 13));
      sent P r 0 = 2 * X + 5 ∧ sent P r 1 = 9 * X + 2 ∧ sent P r 2 = 3 * X ∧
      (sent P r 0).eval 0 = 5 ∧ (sent P r 0).eval 1 = 7 ∧ claim 12 P r 1 = 0 ∧
      (sent P r 1).eval 0 = 2 ∧ (sent P r 1).eval 1 = 11 ∧ claim 12 P r 2 = 3 ∧
      (sent P r 2).eval 0 = 0 ∧ (sent P r 2).eval 1 = 3 ∧ claim 12 P r 3 = 4 ∧
      MvPolynomial.eval r (g (ZMod 13)) = 4 ∧ Accepts (g (ZMod 13)) 12 P r) ∧
    (∀ r : Fin 3 → ZMod 13, let s := honestPoly (g (ZMod 13)) 0 (before r 0);
      s.eval 0 + s.eval 1 ≠ 11 ∧ (X + 5 : (ZMod 13)[X]).eval 0 + (X + 5 : (ZMod 13)[X]).eval 1 = 11 ∧
      (∀ t : ZMod 13, ((X + 5 : (ZMod 13)[X]).eval t = s.eval t) ↔ t = 0) ∧
      rest (g (ZMod 13)) r 1 = 2 * r 0 + 5 ∧
      (r 0 ≠ 0 → (X + 5 : (ZMod 13)[X]).eval (r 0) ≠ rest (g (ZMod 13)) r 1)) ∧
    (∀ P : Prover (ZMod 13) 3 1, chance (Accepts (g (ZMod 13)) 11 P) ≤ 3 / 13) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime] (c : ZMod p),
      c ≠ total (g (ZMod p)) → ∀ P : Prover (ZMod p) 3 1,
        chance (Accepts (g (ZMod p)) c P) ≤ ε := by
  have sum : total (g (ZMod 13)) = 12 := by
    have h := rest_zero (g (ZMod 13)) r
    rw [← h, rest, cube_three]
    simp only [g_eval]
    decide
  have s₀ : sent (honest 1 (g (ZMod 13))) r 0 = 2 * X + 5 := by
    rw [sent_honest _ (g_degree _), first]
  have s₁ : sent (honest 1 (g (ZMod 13))) r 1 = 9 * X + 2 := by
    rw [sent_honest _ (g_degree _), second]
  have s₂ : sent (honest 1 (g (ZMod 13))) r 2 = 3 * X := by
    rw [sent_honest _ (g_degree _), third]
  have c₁ : claim 12 (honest 1 (g (ZMod 13))) r 1 = (sent (honest 1 (g (ZMod 13))) r 0).eval 4 := rfl
  have c₂ : claim 12 (honest 1 (g (ZMod 13))) r 2 = (sent (honest 1 (g (ZMod 13))) r 1).eval 3 := rfl
  have c₃ : claim 12 (honest 1 (g (ZMod 13))) r 3 = (sent (honest 1 (g (ZMod 13))) r 2).eval 10 := rfl
  refine ⟨g_degree _, sum, ⟨s₀, s₁, s₂, ?_⟩, fun r => ?_, fun P => ?_, fun ε hε => ?_⟩
  · rw [c₁, c₂, c₃, s₀, s₁, s₂]
    have := complete (g (ZMod 13)) (g_degree _) r
    rw [sum] at this
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, g_eval]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, this⟩
  · have h := honest_eval (g (ZMod 13)) r 0
    rw [first] at h
    have h : rest (g (ZMod 13)) r 1 = 2 * r 0 + 5 := by simpa using h.symm
    rw [first, h]
    simp only [eval_add, eval_mul, eval_ofNat, eval_X]
    refine ⟨by decide, by decide, by decide, trivial, ?_⟩
    generalize r 0 = t
    revert t; decide
  · have h := sound (g (ZMod 13)) (by norm_num) (g_degree _) (c := 11) (by rw [sum]; decide) P
    simpa [ZMod.card] using h
  · obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
    refine ⟨N, fun p hp _ c hc P => (sound _ (by norm_num) (g_degree _) hc P).trans ?_⟩
    have h : 3 / ε < p := hN.trans_le (by exact_mod_cast hp)
    have h₀ : (0 : ℝ) < p := lt_trans (by positivity) h
    rw [ZMod.card, div_le_iff₀ h₀]
    rw [div_lt_iff₀ hε] at h
    push_cast
    linarith

/-! ### Random numbers that are known too early -/

/-- A prover who hears all random values before the first round. -/
abbrev EarlyProver (F : Type) (n d : ℕ) := (Fin n → F) → Fin n → Fin (d + 1) → F

/-- The verifier accepts if all random values are `r` and the prover has known them. -/
def AcceptsEarly {F : Type} [Field F] {n d : ℕ} (g : MvPolynomial (Fin n) F) (c : F)
    (P : EarlyProver F n d) (r : Fin n → F) : Prop := Accepts g c (fun i _ => P r i) r

/-- The refuted claim `logic.interactive.false-early-coins`. -/
def EarlyClaim : Prop := ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ), 1 ≤ n → 1 ≤ d →
  ∀ g : MvPolynomial (Fin n) F, (∀ i, g.degreeOf i ≤ d) → ∀ c : F, c ≠ total g →
    ∀ P : EarlyProver F n d, chance (AcceptsEarly g c P) ≤ n * d / Fintype.card F

/-- The coefficients of `(X - r) / (1 - 2r)`. -/
def line (F : Type) [Field F] : EarlyProver F 1 1 :=
  fun r _ => ![-r 0 / (1 - 2 * r 0), 1 / (1 - 2 * r 0)]

/-- The line passes both tests unless `2r = 1`. -/
theorem line_accepted {F : Type} [Field F] (r : Fin 1 → F) (h : 2 * r 0 ≠ 1) :
    AcceptsEarly 0 1 (line F) r := by
  have h' : 1 - 2 * r 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have e (t : F) : (sent (fun i _ => line F r i) r 0).eval t = (t - r 0) / (1 - 2 * r 0) := by
    rw [sent, eval_toPoly, Fin.sum_univ_two]
    simp [line]; ring
  refine ⟨fun i => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [e, e]
    change _ = (1 : F)
    rw [← add_div, div_eq_one_iff_eq h']; ring
  · change _ = (sent (fun i _ => line F r i) r 0).eval (r 0)
    rw [e]; simp

/-- logic.interactive.false-early-coins.witness. Over every field with an odd number `q` of elements,
for `n = d = 1` and `g = 0`, the false claim `1` is accepted with probability at least `(q-1)/q` by a
prover who knows the random value; this is more than `nd/q = 1/q`. So the claim is false. -/
theorem early_coins : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Odd (Fintype.card F) →
      (1 : F) ≠ total (0 : MvPolynomial (Fin 1) F) ∧
      ((Fintype.card F : ℝ) - 1) / Fintype.card F ≤ chance (AcceptsEarly 0 1 (line F)) ∧
      (1 : ℝ) * 1 / Fintype.card F < ((Fintype.card F : ℝ) - 1) / Fintype.card F) ∧
    ¬ EarlyClaim := by
  have main (F : Type) [Field F] [Fintype F] [DecidableEq F] (odd : Odd (Fintype.card F)) :
      (1 : F) ≠ total (0 : MvPolynomial (Fin 1) F) ∧
      ((Fintype.card F : ℝ) - 1) / Fintype.card F ≤ chance (AcceptsEarly 0 1 (line F)) ∧
      (1 : ℝ) * 1 / Fintype.card F < ((Fintype.card F : ℝ) - 1) / Fintype.card F := by
    have three : 3 ≤ Fintype.card F := by
      have := Fintype.one_lt_card (α := F)
      obtain ⟨k, hk⟩ := odd
      omega
    have three' : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast three
    refine ⟨by simp [total], ?_, by gcongr; linarith⟩
    -- the only bad value is `1/2`
    have two : (2 : F) ≠ 0 := by
      have : ringChar F ≠ 2 := fun h => by
        have := FiniteField.even_card_of_char_two h
        rw [Nat.odd_iff] at odd; omega
      exact Ring.two_ne_zero this
    have bad : (chance fun r : Fin 1 → F => 2 * r 0 = 1) ≤ 1 / Fintype.card F := by
      rw [chance_eq]
      have h : #{r : Fin 1 → F | 2 * r 0 = 1} ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at ha hb
        funext i
        obtain rfl := Subsingleton.elim i 0
        exact mul_left_cancel₀ two (ha.trans hb.symm)
      have : Fintype.card (Fin 1 → F) = Fintype.card F := by simp
      rw [this]
      gcongr
      exact_mod_cast h
    have good := chance_not fun r : Fin 1 → F => 2 * r 0 = 1
    refine le_trans ?_ (chance_mono fun r h => line_accepted r h)
    rw [good, sub_div, div_self (by linarith)]
    linarith
  refine ⟨main, fun h => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := main (ZMod 3) (by rw [ZMod.card]; decide)
  have h₄ := h (ZMod 3) 1 1 le_rfl le_rfl 0 (by simp) 1 h₁ (line (ZMod 3))
  push_cast at h₄
  linarith

end Arche.Lessons.SumCheck.Example
