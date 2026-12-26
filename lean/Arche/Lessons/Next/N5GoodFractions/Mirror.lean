import Arche.Lessons.NumberFieldUnits.PellFraction
import Arche.Lessons.First.W8Digits.Matrix

/-!
Reading a period backwards (`nt.good-fractions.mirror`). `t x k` is the complete quotient `α_k` and
`a x k` the partial quotient. `OtherRoot x z` says that `x` and `z` are the two roots of a quadratic
polynomial with integer coefficients.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Mirror

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits.Periodic
open Arche.Lessons.NumberFieldUnits.PellFraction (Period irrRoot sqRoot oneLtRoot rootOther
  firstReduced allReduced shape compare)
open Arche.Lessons.ContinuedFractions.EverySequence (everySequence p_eq q_eq)
open Arche.Lessons.First.W8Digits.Matrix (prod product transpose_prod)

/-! ### Step 1: the transposed matrix -/

/-- The product of the matrices of the first `m + 1` partial quotients. -/
lemma digitProduct (x : ℝ) (m : ℕ) :
    prod (a x) 0 (m+1) = !![p x (m+1), p x m; q x (m+1), q x m] := by
  rw [product, ← p_eq, ← p_eq, ← q_eq, ← q_eq]

lemma digitPos {x : ℝ} (h : Irrational x) (k : ℕ) : 1 ≤ a x (k+1) :=
  Int.le_floor.mpr (by push_cast; exact (large h k).le)

/-- With a period from the beginning all digits are positive. -/
lemma allPos {x : ℝ} (h : Irrational x) {l : ℕ} (hl : 1 ≤ l) (per : ∀ k, a x (k+l) = a x k)
    (k : ℕ) : 1 ≤ a x k := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
  rw [← per k, ← add_assoc]
  exact digitPos h _

lemma perMod {s : ℕ → ℤ} {l : ℕ} (per : ∀ k, s (k+l) = s k) (k : ℕ) : s k = s (k % l) := by
  have H (m i : ℕ) : s (i + l*m) = s i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [show i + l*(m+1) = i + l*m + l by ring, per, ih]
  conv_lhs => rw [← Nat.mod_add_div k l]
  exact H _ _

/-- Part (a). -/
theorem galois {x z : ℝ} (h : Irrational x) (H : OtherRoot x z) {l : ℕ} (hl : 1 ≤ l)
    (per : ∀ k, a x (k+l) = a x k) :
    Irrational (-1/z) ∧ (∀ k, a (-1/z) (k+l) = a (-1/z) k) ∧
      ∀ j < l, a (-1/z) j = a x (l-1-j) := by
  have pos0 := allPos h hl per
  -- the number `γ` with the reversed period
  let s : ℕ → ℤ := fun j => a x (l-1-j % l)
  obtain ⟨γ, ⟨-, hγ⟩, D, -⟩ := everySequence (s := s) fun k => pos0 _
  have perγ (k : ℕ) : a γ (k+l) = a γ k := by simp only [D, s, Nat.add_mod_right]
  have Dl (j : ℕ) (hj : j < l) : a γ j = a x (l-1-j) := by simp only [D, s, Nat.mod_eq_of_lt hj]
  obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
  have ex : t x (m+1) = x := by
    simpa [t] using equalTails h (k₀ := 0) fun k _ => per k
  have eγ : t γ (m+1) = γ := by
    simpa [t] using equalTails hγ (k₀ := 0) fun k _ => perγ k
  -- its matrix is the transposed matrix
  have T := transpose_prod (a x) (a γ) (m+1) 0 fun j hj => by
    rw [Dl j hj, zero_add]
  rw [digitProduct, digitProduct] at T
  have T00 := congrFun (congrFun T 0) 0
  have T01 := congrFun (congrFun T 0) 1
  have T10 := congrFun (congrFun T 1) 0
  have T11 := congrFun (congrFun T 1) 1
  simp at T00 T01 T10 T11
  -- the two quadratic equations
  have E := pureEquation h m ex
  have G := pureEquation hγ m eγ
  rw [← T00, ← T01, ← T10, ← T11] at G
  have F := otherOf (pos h m).2.ne' E
  rw [← otherUnique h H ⟨_, _, _, (pos h m).2.ne', F⟩] at F
  -- insert `X = -1/γ`
  have γ1 : (1:ℝ) < γ := lt_of_le_of_lt (by exact_mod_cast allPos hγ hl perγ 0) (gap hγ 0)
  have x1 : (1:ℝ) < x := lt_of_le_of_lt (by exact_mod_cast pos0 0) (gap h 0)
  have γ0 : γ ≠ 0 := by linarith
  have K : (q x (m+1) : ℝ) * (-1/γ - x) * (-1/γ - z) = 0 := by
    rw [← F (-1/γ)]
    push_cast at G ⊢
    field_simp
    linear_combination -G
  have q0 : (q x (m+1) : ℝ) ≠ 0 := by exact_mod_cast (pos h m).2.ne'
  have neg : -1/γ < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have zγ : -1/γ = z := by
    rcases mul_eq_zero.mp K with K | K
    · have := (mul_eq_zero.mp K).resolve_left q0
      linarith
    · linarith
  have γz : -1/z = γ := by rw [← zγ]; field_simp
  rw [γz]
  exact ⟨hγ, perγ, Dl⟩

/-! ### Step 2: the digits of the square root -/

variable {d : ℕ}
local notation "R" => Real.sqrt (d:ℝ)

variable (d) in
/-- The number `β = a₀ + √d` has the digits `2a₀, a₁, a₂, …` -/
lemma betaDigits : a (a R 0 + R) 0 = 2 * a R 0 ∧ t (a R 0 + R) 1 = t R 1 ∧
    ∀ k, a (a R 0 + R) (k+1) = a R (k+1) := by
  have F : a (a R 0 + R) 0 = 2 * a R 0 := by
    change ⌊(a R 0 : ℝ) + R⌋ = _
    rw [Int.floor_intCast_add]
    change a R 0 + a R 0 = _
    ring
  have T : t (a R 0 + R) 1 = t R 1 := by
    change 1 / ((a R 0 : ℝ) + R - a (a R 0 + R) 0) = 1 / (R - a R 0)
    rw [F]; push_cast; congr 1; ring
  refine ⟨F, T, fun k => ?_⟩
  rw [add_comm k 1, ← tailDigit, T, tailDigit]

/-- `β` is irrational, its other root is `a₀ - √d`, and it is reduced. -/
lemma betaReduced (h2 : 2 ≤ d) (hd : ¬IsSquare d) : Irrational (a R 0 + R) ∧
    OtherRoot (a R 0 + R) (a R 0 - R) ∧ Reduced (a R 0 + R) (a R 0 - R) := by
  have g : (a R 0 : ℝ) < R := gap (irrRoot hd) 0
  have g' : R < a R 0 + 1 := Int.lt_floor_add_one R
  have a1 : (1:ℝ) ≤ a R 0 := by
    exact_mod_cast Int.le_floor.mpr (by simpa [t] using (oneLtRoot h2).le)
  refine ⟨(irrRoot hd).intCast_add _, ⟨1, -(2 * a R 0), a R 0^2 - d, one_ne_zero, fun X => ?_⟩,
    by linarith, by linarith, by linarith⟩
  push_cast
  linear_combination sqRoot (d := d)

/-- The least period `l` of `a₁, a₂, …` is a period of `β` from the beginning. -/
lemma betaPeriod (h2 : 2 ≤ d) (hd : ¬IsSquare d) {l : ℕ} (hl : Period d l) (k : ℕ) :
    a (a R 0 + R) (k+l) = a (a R 0 + R) k := by
  obtain ⟨l1, H⟩ := hl
  obtain ⟨-, -, D⟩ := betaDigits d
  obtain ⟨I, ⟨A, B, C, hA, h⟩, red⟩ := betaReduced h2 hd
  have big (i : ℕ) (hi : 1 ≤ i) : a (a R 0 + R) (i+l) = a (a R 0 + R) i := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rw [show i+1+l = i+l+1 by omega, D, D, ← H (i+1) hi, show i+1+l = i+l+1 by omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨m, hm, per⟩ := ((certificate I).2 A B C _ hA h).mpr red
    have := big m hm
    rw [add_comm m l, per l] at this
    rw [zero_add, this]
    simpa using per 0
  · exact big k hk

/-- Part (b), for every period `l` of `a₁, a₂, …` -/
theorem symmetric (h2 : 2 ≤ d) (hd : ¬IsSquare d) {l : ℕ} (hl : Period d l) :
    a R l = 2 * a R 0 ∧ ∀ j, 0 < j → j < l → a R j = a R (l-j) := by
  obtain ⟨F, T, D⟩ := betaDigits d
  obtain ⟨I, O, -⟩ := betaReduced h2 hd
  have per := betaPeriod h2 hd hl
  have l1 := hl.1
  constructor
  · have := per 0
    rw [zero_add, F] at this
    obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
    rw [← D, this]
  · intro j j0 jl
    obtain ⟨-, -, rev⟩ := galois I O l1 per
    -- `-1/β̄` is the number `[a₁; a₂, …]`
    have e : -1/(a R 0 - R) = t R 1 := by
      change _ = 1/(R - a R 0)
      rw [← neg_sub R, neg_div_neg_eq]
    rw [e] at rev
    have := rev (j-1) (by omega)
    rw [tailDigit, show 1+(j-1) = j by omega, show l-1-(j-1) = (l-j-1)+1 by omega, D,
      show l-j-1+1 = l-j by omega] at this
    exact this

/-! ### Step 3: integers in the complete quotients -/

/-- `α_k = (P + √d)/Q` with integers, and `Q` divides `d - P²`. -/
theorem integers (hd : ¬IsSquare d) (k : ℕ) : ∃ P Q : ℤ, Q ≠ 0 ∧ Q ∣ d - P^2 ∧
    t R k * Q = P + R ∧ conj R (-R) k * Q = P - R := by
  suffices ∃ P Q : ℤ, Q ∣ d - P^2 ∧ Arche.Lessons.NumberFieldUnits.PellFraction.P d k = P ∧
      Arche.Lessons.NumberFieldUnits.PellFraction.Q d k = Q by
    obtain ⟨P, Q, dv, eP, eQ⟩ := this
    obtain ⟨n, e, e'⟩ := shape hd k
    rw [eP, eQ] at e e'
    rw [eQ] at n
    exact ⟨P, Q, by exact_mod_cast n, dv, by exact_mod_cast e, by exact_mod_cast e'⟩
  induction k with
  | zero => exact ⟨0, 1, one_dvd _, by simp [NumberFieldUnits.PellFraction.P,
      NumberFieldUnits.PellFraction.PQ], by simp [NumberFieldUnits.PellFraction.Q,
      NumberFieldUnits.PellFraction.PQ]⟩
  | succ k ih =>
    obtain ⟨P, Q, ⟨c, hc⟩, eP, eQ⟩ := ih
    have n := (shape hd k).1
    rw [eQ] at n
    -- `P_{k+1} = a_k Q_k - P_k`, and `d - P_{k+1}²` is divisible by `Q_k`
    have dv : (d:ℤ) - (a R k * Q - P)^2 = Q * (c - a R k^2 * Q + 2 * a R k * P) := by
      linear_combination hc
    have hP : NumberFieldUnits.PellFraction.P d (k+1) = (a R k * Q - P : ℤ) := by
      push_cast; rw [← eP, ← eQ]; rfl
    refine ⟨a R k * Q - P, c - a R k^2 * Q + 2 * a R k * P, ⟨Q, by rw [dv]; ring⟩, hP, ?_⟩
    change ((d:ℚ) - NumberFieldUnits.PellFraction.P d (k+1)^2) /
      NumberFieldUnits.PellFraction.Q d k = _
    rw [hP, eQ, div_eq_iff n]
    have := congrArg (Int.cast : ℤ → ℚ) dv
    push_cast at this ⊢
    linarith

/-! ### Step 4: the middle of an odd period -/

/-- Part (c), for every odd period `2m - 1` of `a₁, a₂, …` -/
theorem middle (h2 : 2 ≤ d) (hd : ¬IsSquare d) {m : ℕ} (hl : Period d (2*m-1)) :
    ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧ t R m = (P + R)/Q ∧ (d:ℤ) = P^2 + Q^2 := by
  have I := irrRoot hd
  have m1 : 1 ≤ m := by have := hl.1; omega
  obtain ⟨-, sym⟩ := symmetric h2 hd hl
  obtain ⟨l1, H⟩ := hl
  -- two places with the sum `2l` have the same digit
  have refl (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (e : i + j = 2*(2*m-1)) : a R i = a R j := by
    wlog L : i ≤ j generalizing i j
    · exact (this j i hj hi (by omega) (by omega)).symm
    rcases eq_or_lt_of_le L with rfl | L
    · rfl
    · rw [sym i (by omega) (by omega), ← H (2*m-1-i) (by omega)]
      congr 1; omega
  have O := conjOther I rootOther m
  have per (k : ℕ) : a (t R m) (k+(2*m-1)) = a (t R m) k := by
    rw [tailDigit, tailDigit, ← add_assoc]; exact H _ (by omega)
  obtain ⟨J, perJ, rev⟩ := galois (irr I m) O l1 per
  -- so the number is the one with the reversed period
  have same : t R m = -1/conj R (-R) m := by
    refine determined (irr I m) J fun k => ?_
    rw [perMod per k, perMod perJ k]
    have kl := Nat.mod_lt k l1
    rw [rev _ kl, tailDigit, tailDigit]
    exact refl _ _ (by omega) (by omega) (by omega)
  obtain ⟨P, Q, Q0, -, e, e'⟩ := integers hd m
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  obtain ⟨r1, r2, r3⟩ := allReduced h2 hd k
  have R1 := oneLtRoot h2
  have Qpos : (0:ℝ) < Q := by
    refine (mul_pos_iff_of_pos_left (sub_pos.mpr (r3.trans (one_pos.trans r1)))).mp ?_
    rw [sub_mul, e, e']; linarith
  have Ppos : (0:ℝ) < P := by nlinarith
  refine ⟨P, Q, by exact_mod_cast Ppos, by exact_mod_cast Qpos,
    (eq_div_iff Qpos.ne').mpr e, ?_⟩
  have pr : t R (k+1) * conj R (-R) (k+1) = -1 := by
    rw [same]; exact div_mul_cancel₀ _ r3.ne
  have : (d:ℝ) = P^2 + Q^2 := by
    linear_combination (-(Q:ℝ)^2) * pr + (conj R (-R) (k+1) * Q) * e + (P + R) * e' -
      sqRoot (d := d)
  exact_mod_cast this

/-- nt.good-fractions.mirror.proof. (a) If the digits of `x` are periodic from the beginning with
the period `a₀, …, a_{l-1}` and `z` is the other root, then `-1/z` is irrational and has the period
`a_{l-1}, …, a₀` from the beginning. For `√d`, with the least period `l` of `a₁, a₂, …`:
(b) `a_l = 2a₀` and `a_j = a_{l-j}` for `0 < j < l`; (c) if `l = 2m-1`, then `α_m = (P + √d)/Q` with
positive integers `P`, `Q` and `d = P² + Q²`. -/
theorem mirror :
    (∀ x z : ℝ, Irrational x → OtherRoot x z → ∀ l ≥ 1, (∀ k, a x (k+l) = a x k) →
      Irrational (-1/z) ∧ (∀ k, a (-1/z) (k+l) = a (-1/z) k) ∧
        ∀ j < l, a (-1/z) j = a x (l-1-j)) ∧
    ∀ d : ℕ, 2 ≤ d → ¬IsSquare d →
      ∀ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √d (k+l) = a √d k} l →
        (a √d l = 2 * a √d 0 ∧ ∀ j, 0 < j → j < l → a √d j = a √d (l-j)) ∧
        ∀ m, l = 2*m-1 → ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧ t √d m = (P + √d)/Q ∧ (d:ℤ) = P^2 + Q^2 :=
  ⟨fun _ _ h H _ hl per => galois h H hl per, fun _ h2 hd _ hl =>
    ⟨symmetric h2 hd hl.1, fun _ e => middle h2 hd (e ▸ hl.1)⟩⟩

end Arche.Lessons.Next.N5GoodFractions.Mirror
