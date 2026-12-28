import Arche.Lessons.Next.N5GoodFractions.Mirror
import Arche.Lessons.Next.N5GoodFractions.Backwards

/-!
The first solution of Pell's equation is the product of the complete quotients in one period
(`nt.good-fractions.product-of-rests`). `t x k` is the complete quotient `α_k`; with the index
shift of `Approximation.ContinuedFraction` the pair `(p_{k-1}, q_{k-1})` of the prose is
`(p x k, q x k)`.

For use in other files: `signOf` gives the sign of a power, `next` computes a convergent.
-/

namespace Arche.Lessons.Next.N5GoodFractions.ProductOfRests

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits.Periodic
open Arche.Lessons.NumberFieldUnits.PellFraction (Period irrRoot sqRoot oneLtRoot allReduced shape
  compare oneIff integralP periodOf)
open Arche.Lessons.Next.N5GoodFractions.Backwards (step least start notSquare)
open Finset (prod_range_succ range)

/-- Step 1. `q_k α_{k+1} + q_{k-1} = α₁ α₂ ⋯ α_{k+1}`. -/
lemma telescope {x : ℝ} (h : Irrational x) (k : ℕ) :
    q x (k+1) * t x (k+1) + q x k = ∏ i ∈ range (k+1), t x (i+1) := by
  induction k with
  | zero => simp [q]
  | succ k ih =>
    rw [prod_range_succ, ← ih]
    have T : t x (k+1+1) ≠ 0 := by linarith [large h (k+1)]
    have S := stepBack h (k+1)
    have E : t x (k+1) * t x (k+1+1) = a x (k+1) * t x (k+1+1) + 1 := by
      conv_lhs => rw [S]
      field_simp
    have Q : (q x (k+1+1) : ℝ) = a x (k+1) * q x (k+1) + q x k := by exact_mod_cast rfl
    rw [Q]
    linear_combination -(q x (k+1) : ℝ) * E

variable {d : ℕ}
local notation "R" => Real.sqrt (d:ℝ)

/-- Two integers are determined by `x + y√d`. -/
lemma sameParts (hd : ¬IsSquare d) {x y u v : ℤ} (e : (x:ℝ) + y*R = u + v*R) : x = u ∧ y = v := by
  obtain ⟨A, B⟩ := compare hd (u := x - u) (v := y - v) (by push_cast; linear_combination e)
  exact ⟨by exact_mod_cast sub_eq_zero.mp A, by exact_mod_cast sub_eq_zero.mp B⟩

/-- Step 2 for one end `k` of a period. -/
lemma atEnd (h2 : 2 ≤ d) (hd : ¬IsSquare d) {l : ℕ} (hl : IsLeast {l | Period d l} l) (k : ℕ)
    (dv : l ∣ k+1) : p R (k+1) + q R (k+1) * R = ∏ i ∈ range (k+1), t R (i+1) := by
  have I := irrRoot hd
  -- `α_{k+1} = √d + a`
  have one := (oneIff h2 hd hl k).mpr dv
  obtain ⟨m, hm⟩ := integralP hd k one
  obtain ⟨-, e, -⟩ := shape hd (k+1)
  rw [one, hm, Rat.cast_one, mul_one, Rat.cast_intCast] at e
  have T := telescope I k
  -- compare the multiples of `√d`
  have D : (0:ℝ) < t R (k+1)*q R (k+1)+q R k :=
    (by exact_mod_cast (pos I (k+1)).2 : (0:ℝ) < q R (k+2)).trans (den I k)
  have V := (eq_div_iff D.ne').mp (value I k)
  rw [e] at V T
  obtain ⟨-, B⟩ := compare hd (u := d*q R (k+1) - p R (k+1)*m - p R k)
    (v := q R (k+1)*m + q R k - p R (k+1)) (by
      push_cast
      linear_combination V - (q R (k+1):ℝ)*sqRoot (d := d))
  have B' : (q R (k+1):ℝ)*m + q R k - p R (k+1) = 0 := by exact_mod_cast B
  linear_combination T - B'

/-- The product over `j` periods is the `j`-th power. -/
lemma periods (hd : ¬IsSquare d) {l : ℕ} (hl : Period d l) (j : ℕ) :
    ∏ i ∈ range (j*l), t R (i+1) = (∏ i ∈ range l, t R (i+1))^j := by
  have same (i : ℕ) : t R (i+l+1) = t R (i+1) := by
    have e := (periodOf hd hl.1).mp hl
    have := congrArg (fun y => t y i) e
    simp only [tail] at this
    rwa [show l+1+i = i+l+1 by omega, add_comm 1 i] at this
  have H (m i : ℕ) : t R (m*l+i+1) = t R (i+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [show (m+1)*l+i+1 = (m*l+i)+l+1 by ring, same, ih]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    simp only [H]

/-- Step 3. `α_i < 2√d` for `i ≥ 1`. -/
lemma small (h2 : 2 ≤ d) (hd : ¬IsSquare d) (i : ℕ) : t R (i+1) < 2*R := by
  obtain ⟨P, Q, -, -, e, e'⟩ := Mirror.integers hd (i+1)
  obtain ⟨r1, -, r3⟩ := allReduced h2 hd i
  have R1 := oneLtRoot h2
  have E : (t R (i+1) - conj R (-R) (i+1)) * Q = 2*R := by linear_combination e - e'
  have Q0 : (0:ℝ) < Q := by
    refine (mul_pos_iff_of_pos_left (sub_pos.mpr (r3.trans (one_pos.trans r1)))).mp ?_
    rw [E]; linarith
  have Q1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 0 < Q by exact_mod_cast Q0)
  nlinarith

/-- nt.good-fractions.product-of-rests.proof. Let `l` be the least period of the digits
`a₁, a₂, …` of `√d` (it exists) and `η = α₁ α₂ ⋯ α_l`. (a) `p_{jl-1} + q_{jl-1}√d = η^j` for
`j ≥ 1`, and integers `x`, `y` satisfy `x, y ≥ 1` and `x² - dy² = ±1` exactly if `x + y√d = η^j`
for some `j ≥ 1`. (b) `η < (2√d)^l`. -/
theorem product_of_rests (h2 : 2 ≤ d) (hd : ¬IsSquare d) :
    (∃ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √d (k+l) = a √d k} l) ∧
    ∀ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √d (k+l) = a √d k} l →
      ∀ η : ℝ, η = ∏ i ∈ Finset.Icc 1 l, t √d i →
        ((∀ j ≥ 1, p √d (j*l) + q √d (j*l) * √d = η^j) ∧
          ∀ x y : ℤ, (1 ≤ x ∧ 1 ≤ y ∧ (x^2 - d*y^2 = 1 ∨ x^2 - d*y^2 = -1)) ↔
            ∃ j ≥ 1, x + y*√d = η^j) ∧
        η < (2*√d)^l := by
  obtain ⟨ex, C⟩ := NumberFieldUnits.PellFraction.certificate h2 hd
  refine ⟨?_, fun l hl η hη => ?_⟩
  · classical
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  have l1 : 1 ≤ l := hl.1.1
  have hη' : η = ∏ i ∈ range l, t R (i+1) := by
    rw [hη, Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => t R i) 0 l 1]
    rfl
  have A (j : ℕ) (hj : 1 ≤ j) : p R (j*l) + q R (j*l) * R = η^j := by
    obtain ⟨k, hk⟩ : ∃ k, j*l = k+1 := ⟨j*l-1, by have := Nat.mul_pos hj l1; omega⟩
    rw [hη', ← periods hd hl.1, hk]
    exact atEnd h2 hd hl k ⟨j, by rw [← hk, mul_comm]⟩
  refine ⟨⟨A, fun x y => ((C l hl).1 x y).trans ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨j, hj, A j hj⟩
  · rintro ⟨j, hj, e⟩
    exact ⟨j, hj, sameParts hd (e.trans (A j hj).symm)⟩
  · calc η = ∏ i ∈ range l, t R (i+1) := hη'
      _ < ∏ _i ∈ range l, 2*R := Finset.prod_lt_prod_of_nonempty₀
          (fun i _ => one_pos.trans (large (irrRoot hd) i)) (fun i _ => small h2 hd i)
          ⟨0, Finset.mem_range.mpr l1⟩
      _ = (2*R)^l := by simp

/-! ### The sign of a power, and the examples of the remark -/

/-- `x² - dy²` is the product of `x + y√d` and `x - y√d`, so it is multiplicative. -/
lemma signOf (hd : ¬IsSquare d) {u v x y : ℤ} {j : ℕ} (e : (x:ℝ) + y*R = (u + v*R)^j) :
    x^2 - d*y^2 = (u^2 - d*v^2)^j := by
  have H : ∃ x' y' : ℤ, (x':ℝ) + y'*R = (u + v*R)^j ∧ (x':ℝ) - y'*R = (u - v*R)^j := by
    clear e
    induction j with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨x', y', h, h'⟩ := ih
      refine ⟨x'*u + d*y'*v, x'*v + y'*u, ?_, ?_⟩
      · rw [pow_succ, ← h]; push_cast
        linear_combination -(y':ℝ)*v*sqRoot (d := d)
      · rw [pow_succ, ← h']; push_cast
        linear_combination -(y':ℝ)*v*sqRoot (d := d)
  obtain ⟨x', y', h, h'⟩ := H
  obtain ⟨rfl, rfl⟩ := sameParts hd (e.trans h.symm)
  have : ((x:ℝ)^2 - d*y^2) = (u^2 - d*v^2)^j := by
    rw [show (u:ℝ)^2 - d*v^2 = (u + v*R)*(u - v*R) by
      linear_combination (v:ℝ)^2*sqRoot (d := d), mul_pow, ← h, ← h']
    linear_combination (y:ℝ)^2*sqRoot (d := d)
  exact_mod_cast this

/-- Two neighbouring convergents. -/
def Pair (x : ℝ) (k : ℕ) (u v u' v' : ℤ) : Prop :=
  p x k = u' ∧ q x k = v' ∧ p x (k+1) = u ∧ q x (k+1) = v

lemma start' {x : ℝ} {c : ℤ} (h : a x 0 = c) : Pair x 0 c 1 1 0 := ⟨rfl, rfl, h, rfl⟩

lemma next {x : ℝ} {k : ℕ} {u v u₁ v₁ u₂ v₂ c : ℤ} (h : Pair x k u₁ v₁ u₂ v₂)
    (hc : a x (k+1) = c) (e : u = c*u₁ + u₂ ∧ v = c*v₁ + v₂) : Pair x (k+1) u v u₁ v₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h3, h4, ?_, ?_⟩
  · change a x (k+1) * p x (k+1) + p x k = u
    rw [hc, h3, h1, e.1]
  · change a x (k+1) * q x (k+1) + q x k = v
    rw [hc, h4, h2, e.2]

lemma root60 : IsLeast {l | Period 60 l} 4 ∧
    ∏ i ∈ Finset.Icc 1 4, t √(60:ℕ) i = (31:ℤ) + (4:ℤ) * √(60:ℕ) := by
  obtain ⟨a0, t1⟩ := step 7 1 7 7 11 (start 60) (by norm_num)
  obtain ⟨a1, t2⟩ := step 7 2 1 4 4 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 7 3 2 4 11 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 7 4 1 7 1 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 7 5 14 7 11 t4 (by norm_num)
  have L := least ((periodOf (notSquare 7 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t5.trans t1.symm)) fun j j0 j5 => by interval_cases j <;> omega
  have c0 := start' a0
  have c1 := next (u := 8) (v := 1) c0 a1 (by norm_num)
  have c2 := next (u := 23) (v := 3) c1 a2 (by norm_num)
  have c3 := next (u := 31) (v := 4) c2 a3 (by norm_num)
  have E := (((product_of_rests (by norm_num) (notSquare 7 (by norm_num) (by norm_num))).2 4 L
    _ rfl).1.1 1 le_rfl)
  rw [pow_one, one_mul, c3.2.2.1, c3.2.2.2] at E
  exact ⟨L, E.symm⟩

lemma root62 : IsLeast {l | Period 62 l} 4 ∧
    ∏ i ∈ Finset.Icc 1 4, t √(62:ℕ) i = (63:ℤ) + (8:ℤ) * √(62:ℕ) := by
  obtain ⟨a0, t1⟩ := step 7 1 7 7 13 (start 62) (by norm_num)
  obtain ⟨a1, t2⟩ := step 7 2 1 6 2 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 7 3 6 6 13 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 7 4 1 7 1 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 7 5 14 7 13 t4 (by norm_num)
  have L := least ((periodOf (notSquare 7 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t5.trans t1.symm)) fun j j0 j5 => by interval_cases j <;> omega
  have c0 := start' a0
  have c1 := next (u := 8) (v := 1) c0 a1 (by norm_num)
  have c2 := next (u := 55) (v := 7) c1 a2 (by norm_num)
  have c3 := next (u := 63) (v := 8) c2 a3 (by norm_num)
  have E := (((product_of_rests (by norm_num) (notSquare 7 (by norm_num) (by norm_num))).2 4 L
    _ rfl).1.1 1 le_rfl)
  rw [pow_one, one_mul, c3.2.2.1, c3.2.2.2] at E
  exact ⟨L, E.symm⟩

lemma root61 : IsLeast {l | Period 61 l} 11 ∧
    ∏ i ∈ Finset.Icc 1 11, t √(61:ℕ) i = (29718:ℤ) + (3805:ℤ) * √(61:ℕ) := by
  obtain ⟨a0, t1⟩ := step 7 1 7 7 12 (start 61) (by norm_num)
  obtain ⟨a1, t2⟩ := step 7 2 1 5 3 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 7 3 4 7 4 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 7 4 3 5 9 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 7 5 1 4 5 t4 (by norm_num)
  obtain ⟨a5, t6⟩ := step 7 6 2 6 5 t5 (by norm_num)
  obtain ⟨a6, t7⟩ := step 7 7 2 4 9 t6 (by norm_num)
  obtain ⟨a7, t8⟩ := step 7 8 1 5 4 t7 (by norm_num)
  obtain ⟨a8, t9⟩ := step 7 9 3 7 3 t8 (by norm_num)
  obtain ⟨a9, t10⟩ := step 7 10 4 5 12 t9 (by norm_num)
  obtain ⟨a10, t11⟩ := step 7 11 1 7 1 t10 (by norm_num)
  obtain ⟨a11, t12⟩ := step 7 12 14 7 12 t11 (by norm_num)
  have L := least ((periodOf (notSquare 7 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t12.trans t1.symm)) fun j j0 j5 => by interval_cases j <;> omega
  have c0 := start' a0
  have c1 := next (u := 8) (v := 1) c0 a1 (by norm_num)
  have c2 := next (u := 39) (v := 5) c1 a2 (by norm_num)
  have c3 := next (u := 125) (v := 16) c2 a3 (by norm_num)
  have c4 := next (u := 164) (v := 21) c3 a4 (by norm_num)
  have c5 := next (u := 453) (v := 58) c4 a5 (by norm_num)
  have c6 := next (u := 1070) (v := 137) c5 a6 (by norm_num)
  have c7 := next (u := 1523) (v := 195) c6 a7 (by norm_num)
  have c8 := next (u := 5639) (v := 722) c7 a8 (by norm_num)
  have c9 := next (u := 24079) (v := 3083) c8 a9 (by norm_num)
  have c10 := next (u := 29718) (v := 3805) c9 a10 (by norm_num)
  have E := (((product_of_rests (by norm_num) (notSquare 7 (by norm_num) (by norm_num))).2 11 L
    _ rfl).1.1 1 le_rfl)
  rw [pow_one, one_mul, c10.2.2.1, c10.2.2.2] at E
  exact ⟨L, E.symm⟩

/-- Bounds for a square root. -/
lemma between {n lo hi : ℝ} (h0 : 0 < lo) (h1 : 0 < hi) (h2 : lo^2 ≤ n) (h3 : n < hi^2) :
    lo ≤ √n ∧ √n < hi :=
  ⟨(Real.le_sqrt' h0).mpr h2, (Real.sqrt_lt' h1).mpr h3⟩

/-- The remark of nt.good-fractions.product-of-rests.proof: the least periods and the products `η`
for 60, 62 and 61 with their first decimals. For 61 the number `η` belongs to `-1`, and the
solutions with `+1` are the powers of `η²`; so the least one belongs to `η²`. -/
theorem remark :
    (IsLeast {l | Period 60 l} 4 ∧ ∏ i ∈ Finset.Icc 1 4, t √60 i = 31 + 4*√60 ∧
      61.98 ≤ 31 + 4*√60 ∧ 31 + 4*√60 < 61.99) ∧
    (IsLeast {l | Period 62 l} 4 ∧ ∏ i ∈ Finset.Icc 1 4, t √62 i = 63 + 8*√62 ∧
      125.99 ≤ 63 + 8*√62 ∧ 63 + 8*√62 < 126) ∧
    (IsLeast {l | Period 61 l} 11 ∧ ∏ i ∈ Finset.Icc 1 11, t √61 i = 29718 + 3805*√61 ∧
      59436 ≤ 29718 + 3805*√61 ∧ 29718 + 3805*√61 < 59436.01 ∧
      (29718:ℤ)^2 - 61*3805^2 = -1 ∧
      ∀ x y : ℤ, (1 ≤ x ∧ 1 ≤ y ∧ x^2 - 61*y^2 = 1) ↔
        ∃ i ≥ 1, x + y*√61 = ((29718 + 3805*√61)^2)^i) := by
  have A := root60
  have B := root62
  have C := root61
  have N : ¬IsSquare 61 := notSquare 7 (by norm_num) (by norm_num)
  have S := ((product_of_rests (d := 61) (by norm_num) N).2 11 C.1 _ rfl).1.2
  rw [C.2] at S
  have G := @signOf 61 N 29718 3805
  push_cast at A B C S G
  obtain ⟨a1, a2⟩ := between (n := 60) (lo := 7.7459) (hi := 7.746) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := between (n := 62) (lo := 7.874) (hi := 7.8741) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨c1, c2⟩ := between (n := 61) (lo := 29718/3805) (hi := 7.81025) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨A.1, A.2, by linarith, by linarith⟩, ⟨B.1, B.2, by linarith, by linarith⟩,
    C.1, C.2, by linarith, by linarith, by norm_num, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, hy, e⟩
    obtain ⟨j, hj, E⟩ := (S x y).mp ⟨hx, hy, Or.inl e⟩
    have s := G E
    rw [e] at s
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | o
    · exact ⟨i, by omega, by rw [E, ← pow_mul, two_mul]⟩
    · rw [o.neg_one_pow] at s; norm_num at s
  · rintro ⟨i, hi, E⟩
    rw [← pow_mul] at E
    obtain ⟨hx, hy, -⟩ := (S x y).mpr ⟨2*i, by omega, E⟩
    have s := G E
    rw [(even_two_mul i).neg_one_pow] at s
    exact ⟨hx, hy, s⟩

end Arche.Lessons.Next.N5GoodFractions.ProductOfRests
