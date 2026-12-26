import Arche.Lessons.Next.N5GoodFractions.Recognise
import Arche.Lessons.NumberFieldUnits.Periodic

/-!
Numbers with the same end, Serret's theorem (`nt.good-fractions.same-end`). `t x k` is the complete
quotient `α_k`, `a x k` the partial quotient, and `p x (k+1)`, `q x (k+1)` are `p_k`, `q_k`.

For use in other files: `Unit2` (the determinant is `1` or `-1`), `denominator`, `composed`,
`inverted` and `fromTail` for the maps `x ↦ (a x + b)/(c x + d)`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.SameEnd

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits

/-- The matrix with the rows `a, b` and `c, d` has the determinant `1` or `-1`. -/
def Unit2 (a b c d : ℤ) : Prop := a*d - b*c = 1 ∨ a*d - b*c = -1

/-- `y` comes from `x` by an integer matrix with the determinant `±1`. -/
def Moved (x y : ℝ) : Prop :=
  ∃ a b c d : ℤ, Unit2 a b c d ∧ y = (a*x + b)/(c*x + d)

/-! ### Products and inverses of the matrices -/

lemma denominator {x : ℝ} (h : Irrational x) {a b c d : ℤ} (u : Unit2 a b c d) :
    (c:ℝ)*x + d ≠ 0 := by
  intro e
  have c0 : c = 0 := by
    by_contra ne
    have ne' : (c:ℝ) ≠ 0 := by exact_mod_cast ne
    exact h.ne_rational (-d) c ((eq_div_iff ne').mpr (by push_cast; linarith))
  subst c0
  have d0 : d = 0 := by
    have : (d:ℝ) = 0 := by simpa using e
    exact_mod_cast this
  subst d0
  rcases u with u | u <;> simp at u

lemma unit_mul {a b c d a' b' c' d' : ℤ} (u : Unit2 a b c d) (v : Unit2 a' b' c' d') :
    Unit2 (a'*a + b'*c) (a'*b + b'*d) (c'*a + d'*c) (c'*b + d'*d) := by
  have e : (a'*a + b'*c)*(c'*b + d'*d) - (a'*b + b'*d)*(c'*a + d'*c) =
      (a'*d' - b'*c')*(a*d - b*c) := by ring
  unfold Unit2
  rw [e]
  rcases u with u | u <;> rcases v with v | v <;> rw [u, v] <;> norm_num

/-- Two maps one after the other belong to the product of the matrices. -/
lemma composed {x : ℝ} {a b c d a' b' c' d' : ℤ} (n : (c:ℝ)*x + d ≠ 0) :
    (a'*((a*x + b)/(c*x + d)) + b')/(c'*((a*x + b)/(c*x + d)) + d') =
      (((a'*a + b'*c : ℤ):ℝ)*x + (a'*b + b'*d : ℤ))/((c'*a + d'*c : ℤ)*x + (c'*b + d'*d : ℤ)) := by
  have k := div_mul_cancel₀ ((a:ℝ)*x + b) n
  rw [← mul_div_mul_right _ _ n]
  congr 1
  · push_cast; linear_combination (a':ℝ)*k
  · push_cast; linear_combination (c':ℝ)*k

/-- The inverse matrix gives the inverse map. -/
lemma inverted {x : ℝ} (h : Irrational x) {a b c d : ℤ} (u : Unit2 a b c d) :
    x = (d*((a*x + b)/(c*x + d)) + (-b:ℤ))/((-c:ℤ)*((a*x + b)/(c*x + d)) + a) := by
  rw [composed (denominator h u)]
  have D : (a:ℝ)*d - b*c ≠ 0 := by
    have : a*d - b*c ≠ 0 := by rcases u with u | u <;> rw [u] <;> norm_num
    exact_mod_cast this
  push_cast
  rw [show ((d:ℝ)*a + -b*c)*x + (d*b + -b*d) = x*(a*d - b*c) by ring,
    show (-(c:ℝ)*a + a*c)*x + (-c*b + a*d) = a*d - b*c by ring, mul_div_cancel_right₀ _ D]

lemma unit_inv {a b c d : ℤ} (u : Unit2 a b c d) : Unit2 d (-b) (-c) a := by
  unfold Unit2 at *
  rcases u with u | u
  · left; linarith
  · right; linarith

lemma Moved.trans {x y z : ℝ} (h : Irrational x) : Moved x y → Moved y z → Moved x z := by
  rintro ⟨a, b, c, d, u, rfl⟩ ⟨a', b', c', d', v, rfl⟩
  exact ⟨_, _, _, _, unit_mul u v, composed (denominator h u)⟩

lemma Moved.symm {x y : ℝ} (h : Irrational x) : Moved x y → Moved y x := by
  rintro ⟨a, b, c, d, u, rfl⟩
  exact ⟨_, _, _, _, unit_inv u, inverted h u⟩

/-! ### Step 1: digits are matrices -/

/-- The number `x` comes from `α_r` by an integer matrix with the determinant `±1`. -/
lemma fromTail {x : ℝ} (h : Irrational x) (r : ℕ) : Moved (t x r) x := by
  rcases r with _ | k
  · exact ⟨1, 0, 0, 1, Or.inl (by norm_num), by simp [t]⟩
  · refine ⟨p x (k+1), p x k, q x (k+1), q x k, ?_, ?_⟩
    · unfold Unit2
      rw [det x k]
      rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] <;> norm_num
    · conv_lhs => rw [value h k]
      rw [mul_comm (t x (k+1)), mul_comm (t x (k+1))]

/-- Statement (i) implies (ii). -/
theorem moved_of_tail {x y : ℝ} (hx : Irrational x) (hy : Irrational y) {r s : ℕ}
    (e : t x r = t y s) : Moved x y :=
  ((fromTail hx r).symm (irr hx r)).trans hx (e ▸ fromTail hy s)

/-! ### Step 2: the new denominators -/

/-- `p_k = q_k α + ε_k` with `|ε_k| < 1`. -/
lemma near {x : ℝ} (h : Irrational x) (k : ℕ) : |(p x (k+1):ℝ) - q x (k+1)*x| < 1 := by
  have Q : (1:ℝ) ≤ q x (k+1) := by exact_mod_cast (pos h k).2
  have Q' : (1:ℝ) ≤ q x (k+2) := by exact_mod_cast (pos h (k+1)).2
  have E := (convergents h k).2.2.2.1
  have e : (p x (k+1):ℝ) - q x (k+1)*x = -(q x (k+1)*(x - p x (k+1)/(q x (k+1):ℝ))) := by
    field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by linarith)]
  calc _ < (q x (k+1):ℝ)*(1/(q x (k+1)*q x (k+2))) := mul_lt_mul_of_pos_left E (by linarith)
    _ = 1/(q x (k+2):ℝ) := by field_simp
    _ ≤ 1 := (div_le_one (by linarith)).mpr Q'

/-- For large `k` the new denominators are positive and in the right order. -/
lemma order {x : ℝ} (h : Irrational x) {c d : ℤ} (L : (0:ℝ) < c*x + d) :
    ∃ N, ∀ k ≥ N, 0 < c*p x k + d*q x k ∧ c*p x k + d*q x k < c*p x (k+1) + d*q x (k+1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2*|(c:ℝ)|/(c*x + d))
  rw [div_lt_iff₀ L] at hM
  refine ⟨M+2, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  have form (j : ℕ) : ((c*p x j + d*q x j : ℤ):ℝ) = (c*x + d)*q x j + c*(p x j - q x j*x) := by
    push_cast; ring
  have small (j : ℕ) : |(c:ℝ)*(p x (j+1) - q x (j+1)*x)| ≤ |(c:ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (near h j).le
  have g1 : (M:ℝ) ≤ q x (n+1) := by
    have := SharedA.growth h n
    exact_mod_cast (show (M:ℤ) ≤ q x (n+1) by omega)
  have g2 : (q x (n+1):ℝ) + q x (n+2) ≤ q x (n+3) := by
    have ha : 1 ≤ a x (n+2) := Int.le_floor.mpr (by push_cast; exact (large h (n+1)).le)
    have E : q x (n+3) = a x (n+2)*q x (n+2) + q x (n+1) := rfl
    have := (pos h (n+1)).2
    exact_mod_cast (show q x (n+1) + q x (n+2) ≤ q x (n+3) by rw [E]; nlinarith)
  have g3 : (q x (n+1):ℝ) ≤ q x (n+2) := by
    have ha : 1 ≤ a x (n+1) := Int.le_floor.mpr (by push_cast; exact (large h n).le)
    have E : q x (n+2) = a x (n+1)*q x (n+1) + q x n := rfl
    have := pos h n
    exact_mod_cast (show q x (n+1) ≤ q x (n+2) by rw [E]; nlinarith)
  have s2 := abs_le.mp (small (n+1))
  have s3 := abs_le.mp (small (n+2))
  have m1 := mul_le_mul_of_nonneg_left g1 L.le
  have m2 := mul_le_mul_of_nonneg_left g2 L.le
  have m3 := mul_le_mul_of_nonneg_left g3 L.le
  have c0 := abs_nonneg (c:ℝ)
  constructor
  · have : (0:ℝ) < (c*p x (n+2) + d*q x (n+2) : ℤ) := by rw [form]; linarith [s2.1]
    exact_mod_cast this
  · have : ((c*p x (n+2) + d*q x (n+2) : ℤ):ℝ) < (c*p x (n+2+1) + d*q x (n+2+1) : ℤ) := by
      rw [form, form]
      change _ < (c*x + d)*(q x (n+3):ℝ) + c*(p x (n+3) - q x (n+3)*x)
      linarith [s2.2, s3.1]
    exact_mod_cast this

/-! ### Step 3: the digits come back -/

/-- Statement (ii) implies (i). -/
theorem tail_of_moved {x y : ℝ} (h : Irrational x) (hy : Irrational y) (H : Moved x y) :
    ∃ r s, t x r = t y s := by
  -- after changing all signs `c α + d > 0`
  obtain ⟨a, b, c, d, u, L, e⟩ : ∃ a b c d : ℤ, Unit2 a b c d ∧ (0:ℝ) < c*x + d ∧
      y = (a*x + b)/(c*x + d) := by
    obtain ⟨a, b, c, d, u, e⟩ := H
    rcases lt_or_gt_of_ne (denominator h u) with L | L
    · refine ⟨-a, -b, -c, -d, ?_, by push_cast; linarith, ?_⟩
      · unfold Unit2 at *; rwa [neg_mul_neg, neg_mul_neg]
      · rw [e, ← neg_div_neg_eq]; push_cast; congr 1 <;> ring
    · exact ⟨a, b, c, d, u, L, e⟩
  obtain ⟨k, hk⟩ := order h L
  obtain ⟨k0, k1⟩ := hk k le_rfl
  have w : Unit2 (p x (k+1)) (p x k) (q x (k+1)) (q x k) := by
    unfold Unit2
    rw [det x k]
    rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] <;> norm_num
  have v := unit_mul w u
  have E : y = (((a*p x (k+1) + b*q x (k+1) : ℤ):ℝ)*t x (k+1) + (a*p x k + b*q x k : ℤ))/
      ((c*p x (k+1) + d*q x (k+1) : ℤ)*t x (k+1) + (c*p x k + d*q x k : ℤ)) := by
    rw [← composed (denominator (irr h (k+1)) w), e]
    have V := value h k
    rw [mul_comm (t x (k+1)), mul_comm (t x (k+1))] at V
    rw [← V]
  obtain ⟨n, _, -, -, -, D⟩ := Recognise.recognise (by omega) k0.le k1.le v
    (fun one => by omega) (large h k) E
  exact ⟨k+1, n+1, (D hy).2.2.symm⟩

/-- nt.good-fractions.same-end.proof (Serret). For irrational `x` and `y` the following are
equivalent: (i) `α_r = β_s` for some `r`, `s`, in other words, from these places on the partial
quotients are the same; (ii) `y = (a x + b)/(c x + d)` with integers and `ad - bc = ±1`. -/
theorem same_end {x y : ℝ} (hx : Irrational x) (hy : Irrational y) :
    ((∃ r s, t x r = t y s) ↔
      ∃ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧ y = (a*x + b)/(c*x + d)) ∧
    ∀ r s, t x r = t y s ↔ ∀ n, a x (r+n) = a y (s+n) := by
  refine ⟨⟨fun ⟨r, s, e⟩ => moved_of_tail hx hy e, tail_of_moved hx hy⟩, fun r s =>
    ⟨fun e n => ?_, fun e => Periodic.determined (irr hx r) (irr hy s) fun n => ?_⟩⟩
  · rw [← Periodic.tailDigit, ← Periodic.tailDigit, e]
  · rw [Periodic.tailDigit, Periodic.tailDigit, e]

end Arche.Lessons.Next.N5GoodFractions.SameEnd
