import Arche.Lessons.NumberFieldUnits.HalfSquare
import Arche.Lessons.NumberFieldUnits.Periodic

/-!
The solutions of `X² - dY² = ±1` are the convergents of `√d` at the ends of the periods.
With the index shift of `Approximation.ContinuedFraction` the pair `(p_{jl-1}, q_{jl-1})` of the
prose is `(p √d (j*l), q √d (j*l))`.
-/

namespace Arche.Lessons.NumberFieldUnits.PellFraction

open Arche.Lessons.Approximation.ContinuedFraction Periodic

variable {d : ℕ}
local notation "R" => Real.sqrt (d:ℝ)

lemma irrRoot (hd : ¬IsSquare d) : Irrational R := irrational_sqrt_natCast_iff.mpr hd

lemma sqRoot : R^2 = d := Real.sq_sqrt (Nat.cast_nonneg d)

lemma oneLtRoot (h2 : 2 ≤ d) : 1 < R := by
  have : (2:ℝ) ≤ d := by exact_mod_cast h2
  nlinarith [sqRoot (d := d), Real.sqrt_nonneg (d:ℝ)]

lemma rootOther : OtherRoot R (-R) :=
  ⟨1, 0, -d, one_ne_zero, fun X => by push_cast; linear_combination sqRoot (d := d)⟩

/-! ### Step 1 -/

/-- `α₁` is reduced. -/
lemma firstReduced (h2 : 2 ≤ d) (hd : ¬IsSquare d) : Reduced (t R 1) (conj R (-R) 1) := by
  have a1 : (1:ℝ) ≤ a R 0 := by
    exact_mod_cast Int.le_floor.mpr (by simpa [t] using (oneLtRoot h2).le)
  have g := gap (irrRoot hd) 0
  refine ⟨large (irrRoot hd) 0, ?_, ?_⟩
  · change -1 < 1/(-R - a R 0)
    rw [lt_div_iff_of_neg (by change (a R 0:ℝ) < R at g; linarith)]
    change (a R 0:ℝ) < R at g
    linarith
  · change 1/(-R - a R 0) < 0
    change (a R 0:ℝ) < R at g
    exact one_div_neg.mpr (by linarith)

variable (d) in
/-- `l` is a period of `a₁, a₂, …`. -/
def Period (l : ℕ) : Prop := 1 ≤ l ∧ ∀ k ≥ 1, a R (k+l) = a R k

/-- Step 1. The sequence `a₁, a₂, …` is periodic from the beginning. -/
theorem periodExists (h2 : 2 ≤ d) (hd : ¬IsSquare d) : ∃ l, Period d l := by
  have H := conjOther (irrRoot hd) rootOther 1
  obtain ⟨A, B, C, hA, h⟩ := H
  obtain ⟨l, hl, per⟩ :=
    (((Periodic.certificate (irr (irrRoot hd) 1)).2 A B C _ hA h).mpr (firstReduced h2 hd))
  refine ⟨l, hl, fun k hk => ?_⟩
  have := per (k-1)
  rwa [tailDigit, tailDigit, show 1+(k-1+l) = k+l by omega, show 1+(k-1) = k by omega] at this

lemma allReduced (h2 : 2 ≤ d) (hd : ¬IsSquare d) (k : ℕ) :
    Reduced (t R (k+1)) (conj R (-R) (k+1)) := by
  induction k with
  | zero => exact firstReduced h2 hd
  | succ k ih => exact (reducedNext (irr (irrRoot hd) _) ih).1

/-! ### The numbers `P_k` and `Q_k` -/

variable (d) in
/-- `α_k = (P_k + √d)/Q_k` with rational `P_k`, `Q_k`. -/
noncomputable def PQ : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k+1 => (a R k*(PQ k).2 - (PQ k).1,
      (d - (a R k*(PQ k).2 - (PQ k).1)^2)/(PQ k).2)

noncomputable def P (d k : ℕ) : ℚ := (PQ d k).1
noncomputable def Q (d k : ℕ) : ℚ := (PQ d k).2

/-- The representation of `α_k` and of its conjugate. -/
lemma shape (hd : ¬IsSquare d) (k : ℕ) :
    Q d k ≠ 0 ∧ t R k*Q d k = P d k + R ∧ conj R (-R) k*Q d k = P d k - R := by
  have I := irrRoot hd
  induction k with
  | zero => simp [P, Q, PQ, t, conj]
  | succ k ih =>
    obtain ⟨q0, e, e'⟩ := ih
    have hP : P d (k+1) = a R k*Q d k - P d k := rfl
    have hQ : Q d (k+1) = (d - P d (k+1)^2)/Q d k := rfl
    have q0' : (Q d k : ℝ) ≠ 0 := by exact_mod_cast q0
    have n1 : (P d (k+1) : ℝ) - R ≠ 0 := (I.ratCast_sub _).ne_zero
    have n2 : (P d (k+1) : ℝ) + R ≠ 0 := (I.ratCast_add _).ne_zero
    have F : ((Q d (k+1) : ℚ) : ℝ)*Q d k = (R - P d (k+1))*(R + P d (k+1)) := by
      rw [hQ]; push_cast
      rw [div_mul_cancel₀ _ q0']
      linear_combination -sqRoot (d := d)
    have hP' : ((P d (k+1) : ℚ) : ℝ) = a R k*Q d k - P d k := by rw [hP]; push_cast; ring
    have T : (t R k - a R k)*Q d k = R - P d (k+1) := by rw [hP']; linear_combination e
    have T' : (conj R (-R) k - a R k)*Q d k = -(R + P d (k+1)) := by
      rw [hP']; linear_combination e'
    have m1 : t R k - a R k ≠ 0 := by
      intro H; rw [H, zero_mul] at T; exact n1 (by linarith)
    have m2 : conj R (-R) k - a R k ≠ 0 := by
      intro H; rw [H, zero_mul] at T'; exact n2 (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · intro H
      rw [H, Rat.cast_zero, zero_mul] at F
      rcases mul_eq_zero.mp F.symm with K | K
      · exact n1 (by linarith)
      · exact n2 (by linarith)
    · change 1/(t R k - a R k)*_ = _
      rw [one_div_mul_eq_div, div_eq_iff m1]
      apply mul_right_cancel₀ q0'
      linear_combination F - (P d (k+1) + R)*T
    · change 1/(conj R (-R) k - a R k)*_ = _
      rw [one_div_mul_eq_div, div_eq_iff m2]
      apply mul_right_cancel₀ q0'
      linear_combination F - (P d (k+1) - R)*T'

/-- Rational and irrational parts can be compared. -/
lemma compare (hd : ¬IsSquare d) {u v : ℚ} (e : (u:ℝ) + v*R = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra ne
    have ne' : (v:ℝ) ≠ 0 := by exact_mod_cast ne
    apply (irrRoot hd).ne_rat (-u/v)
    push_cast
    rw [eq_div_iff ne']; linarith
  subst hv
  exact ⟨by simpa using e, rfl⟩

/-! ### Step 2 -/

lemma parts (hd : ¬IsSquare d) (k : ℕ) :
    (d:ℚ)*q R (k+1) = P d (k+1)*p R (k+1) + Q d (k+1)*p R k ∧
    P d (k+1)*q R (k+1) + Q d (k+1)*q R k = p R (k+1) := by
  have h := irrRoot hd
  have D : (0:ℝ) < t R (k+1)*q R (k+1)+q R k :=
    (by exact_mod_cast (pos h (k+1)).2 : (0:ℝ) < q R (k+2)).trans (den h k)
  have V := (eq_div_iff D.ne').mp (value h k)
  obtain ⟨-, e, -⟩ := shape hd (k+1)
  have H : (((d:ℚ)*q R (k+1) - (P d (k+1)*p R (k+1) + Q d (k+1)*p R k) : ℚ) : ℝ)
      + ((P d (k+1)*q R (k+1) + Q d (k+1)*q R k - p R (k+1) : ℚ) : ℝ)*R = 0 := by
    push_cast
    linear_combination (Q d (k+1):ℝ)*V - (R*q R (k+1) - p R (k+1))*e
      - (q R (k+1):ℝ)*sqRoot (d := d)
  obtain ⟨A, B⟩ := compare hd H
  exact ⟨by linarith, by linarith⟩

/-- Step 2. `p_k² - d q_k² = (-1)^{k+1} Q_{k+1}`. -/
theorem valueAt (hd : ¬IsSquare d) (k : ℕ) :
    ((p R (k+1):ℚ))^2 - d*(q R (k+1):ℚ)^2 = (-1)^(k+1)*Q d (k+1) := by
  obtain ⟨A, B⟩ := parts hd k
  have D : ((p R (k+1)*q R k - p R k*q R (k+1) : ℤ) : ℚ) = ((-(-1)^k : ℤ) : ℚ) := by
    rw [det R k]
  push_cast at D
  rw [pow_succ]
  linear_combination -(q R (k+1):ℚ)*A - (p R (k+1):ℚ)*B + Q d (k+1)*D

/-- The number `P_{k+1}` is an integer, since `p_k` and `q_k` have no common divisor. -/
lemma integralP (hd : ¬IsSquare d) (k : ℕ) (one : Q d (k+1) = 1) :
    ∃ m : ℤ, P d (k+1) = m := by
  obtain ⟨A, B⟩ := parts hd k
  obtain ⟨u, v, E⟩ := (convergents (irrRoot hd) k).2.1
  have E' : (u:ℚ)*p R (k+1) + v*q R (k+1) = 1 := by exact_mod_cast E
  rw [one] at A B
  refine ⟨u*(d*q R (k+1) - p R k) + v*(p R (k+1) - q R k), ?_⟩
  push_cast
  linear_combination -(P d (k+1))*E' - u*A + v*B

/-! ### Step 3 -/

/-- `Q_k > 0` for `k ≥ 1`; in particular `Q_k ≠ -1`. -/
lemma positiveQ (h2 : 2 ≤ d) (hd : ¬IsSquare d) (k : ℕ) : 0 < Q d (k+1) := by
  obtain ⟨-, e, e'⟩ := shape hd (k+1)
  obtain ⟨r1, -, r3⟩ := allReduced h2 hd k
  have H : (t R (k+1) - conj R (-R) (k+1))*Q d (k+1) = 2*R := by linear_combination e - e'
  have : (0:ℝ) < Q d (k+1) := by
    refine (mul_pos_iff_of_pos_left (sub_pos.mpr (r3.trans (zero_lt_one.trans r1)))).mp ?_
    rw [H]; linarith [oneLtRoot h2]
  exact_mod_cast this

/-- `α_{k+1} = α₁` exactly if `k` is `0` or a period. -/
lemma periodOf (hd : ¬IsSquare d) {k : ℕ} (hk : 1 ≤ k) : Period d k ↔ t R (k+1) = t R 1 := by
  constructor
  · rintro ⟨-, H⟩
    have := equalTails (irrRoot hd) (k₀ := 1) (l := k) fun i hi => H i hi
    rwa [add_comm 1 k] at this
  · intro e
    refine ⟨hk, fun i hi => ?_⟩
    have := repeats e (i-1)
    rwa [show k+1+(i-1) = i+k by omega, show 1+(i-1) = i by omega] at this

/-- The least period divides `k` exactly if `α_{k+1} = α₁`. -/
lemma leastDivides (hd : ¬IsSquare d) {l : ℕ} (hl : IsLeast {l | Period d l} l) (k : ℕ) :
    l ∣ k ↔ t R (k+1) = t R 1 := by
  obtain ⟨⟨l1, H⟩, least⟩ := hl
  have shift (m i : ℕ) (hi : 1 ≤ i) : a R (i+l*m) = a R i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [show i+l*(m+1) = i+l*m+l by ring, H _ (by omega), ih]
  constructor
  · rintro ⟨m, rfl⟩
    rcases Nat.eq_zero_or_pos (l*m) with h0 | h0
    · rw [h0]
    · exact (periodOf hd h0).mp ⟨h0, shift m⟩
  · intro e
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · exact dvd_zero l
    obtain ⟨-, K⟩ := (periodOf hd k1).mpr e
    by_contra nd
    have r1 : 1 ≤ k % l := Nat.pos_of_ne_zero fun h => nd (Nat.dvd_of_mod_eq_zero h)
    refine absurd (least ⟨r1, fun i hi => ?_⟩) (not_le.mpr (Nat.mod_lt k l1))
    have := shift (k/l) (i + k % l) (by omega)
    rw [add_assoc, Nat.mod_add_div, K i hi] at this
    exact this.symm

/-- Step 3. For `k ≥ 1` we have `Q_k = 1` if and only if `l` divides `k`. -/
theorem oneIff (h2 : 2 ≤ d) (hd : ¬IsSquare d) {l : ℕ} (hl : IsLeast {l | Period d l} l)
    (k : ℕ) : Q d (k+1) = 1 ↔ l ∣ k+1 := by
  have I := irrRoot hd
  rw [leastDivides hd hl]
  obtain ⟨-, e, e'⟩ := shape hd (k+1)
  constructor
  · intro one
    obtain ⟨-, r2, r3⟩ := allReduced h2 hd k
    rw [one, Rat.cast_one, mul_one] at e e'
    obtain ⟨m, hm⟩ := integralP hd k one
    rw [hm, Rat.cast_intCast] at e e'
    have fl : ⌊R⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have fl' : a R (k+1) = m + m := by
      unfold a; rw [e, Int.floor_intCast_add, fl]
    change 1/(t R (k+1) - a R (k+1)) = 1/(R - ⌊R⌋)
    rw [fl', e, fl]
    push_cast
    congr 1; ring
  · intro H
    have s := stepBack I (k+1)
    have s0 := stepBack I 0
    rw [H] at s
    change R = a R 0 + 1/t R 1 at s0
    have T : t R (k+1) = (a R (k+1) - a R 0) + R := by linarith
    rw [T] at e
    have := compare hd (u := (a R (k+1) - a R 0)*Q d (k+1) - P d (k+1)) (v := Q d (k+1) - 1) (by
      push_cast; linear_combination e)
    linarith [this.2]

/-! ### Step 4 -/

/-- A solution is a good approximation of `√d`. -/
lemma nearRoot (h2 : 2 ≤ d) {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (e : x^2 - d*y^2 = 1 ∨ x^2 - d*y^2 = -1) : |R - x/y| < 1/(2*(y:ℝ)^2) := by
  have y1 : (1:ℝ) ≤ y := by exact_mod_cast hy
  have d2 : (2:ℤ) ≤ d := by exact_mod_cast h2
  have xy : y ≤ x := by
    have : y^2 ≤ x^2 := by rcases e with e | e <;> nlinarith
    exact (sq_le_sq₀ (by omega) (by omega)).mp this
  have xy' : (y:ℝ) ≤ x := by exact_mod_cast xy
  have R1 := oneLtRoot h2
  have S : 0 < (y:ℝ)*(x + y*R) := by positivity
  have F : |R - x/y| = 1/(y*(x + y*R)) := by
    have : R - x/y = -((x^2 - d*y^2 : ℤ) : ℝ)/(y*(x + y*R)) := by
      have : (x:ℝ) + y*R ≠ 0 := by positivity
      push_cast
      field_simp
      linear_combination (y:ℝ)^2*sqRoot (d := d)
    rw [this, abs_div, abs_of_pos S]
    rcases e with e | e <;> rw [e] <;> simp
  rw [F]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_pos (by linarith : (0:ℝ) < y) (by linarith : (0:ℝ) < y)]

/-- nt.units.pell-fraction.proof. The sequence `a₁, a₂, …` of `√d` is periodic from the beginning.
If `l` is its least period, the solutions of `x² - dy² = ±1` with `x, y ≥ 1` are the pairs
`(p_{jl-1}, q_{jl-1})`, `j ≥ 1`, with the sign `(-1)^{jl}`, and the sign `-1` occurs exactly if
`l` is odd. -/
theorem certificate (h2 : 2 ≤ d) (hd : ¬IsSquare d) :
    (∃ l ≥ 1, ∀ k ≥ 1, a R (k+l) = a R k) ∧
    ∀ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a R (k+l) = a R k} l →
      (∀ x y : ℤ, (1 ≤ x ∧ 1 ≤ y ∧ (x^2 - d*y^2 = 1 ∨ x^2 - d*y^2 = -1)) ↔
        ∃ j ≥ 1, x = p R (j*l) ∧ y = q R (j*l)) ∧
      (∀ j ≥ 1, p R (j*l)^2 - d*q R (j*l)^2 = (-1)^(j*l)) ∧
      ((∃ x y : ℤ, x^2 - d*y^2 = -1) ↔ Odd l) := by
  have I := irrRoot hd
  refine ⟨periodExists h2 hd, fun l hl => ?_⟩
  have l1 : 1 ≤ l := hl.1.1
  have ends (j : ℕ) (hj : 1 ≤ j) : p R (j*l)^2 - d*q R (j*l)^2 = (-1)^(j*l) := by
    obtain ⟨k, hk⟩ : ∃ k, j*l = k+1 := ⟨j*l-1, by have := Nat.mul_pos hj l1; omega⟩
    have V := valueAt hd k
    rw [(oneIff h2 hd hl k).mpr ⟨j, by rw [← hk, mul_comm]⟩, mul_one, ← hk] at V
    exact_mod_cast V
  have a0 : 1 ≤ a R 0 := Int.le_floor.mpr (by simpa [t] using (oneLtRoot h2).le)
  have sols (x y : ℤ) : (1 ≤ x ∧ 1 ≤ y ∧ (x^2 - d*y^2 = 1 ∨ x^2 - d*y^2 = -1)) ↔
      ∃ j ≥ 1, x = p R (j*l) ∧ y = q R (j*l) := by
    constructor
    · rintro ⟨hx, hy, e⟩
      have co : IsCoprime x y := by
        rcases e with e | e
        · exact ⟨x, -d*y, by linear_combination e⟩
        · exact ⟨-x, d*y, by linear_combination -e⟩
      obtain ⟨k, -, ex, ey⟩ := HalfSquare.certificate I x y hy co (nearRoot h2 hx hy e)
      have V := valueAt hd k
      rw [← ex, ← ey] at V
      have one : Q d (k+1) = 1 := by
        have Qp := positiveQ h2 hd k
        have A : |(-1:ℚ)^(k+1)*Q d (k+1)| = 1 := by
          rw [← V]
          rcases e with e | e
          · have : (x:ℚ)^2 - d*y^2 = 1 := by exact_mod_cast e
            rw [this, abs_one]
          · have : (x:ℚ)^2 - d*y^2 = -1 := by exact_mod_cast e
            rw [this, abs_neg, abs_one]
        rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos Qp] at A
      obtain ⟨j, hj⟩ := (oneIff h2 hd hl k).mp one
      refine ⟨j, Nat.pos_of_ne_zero (by rintro rfl; omega), ?_, ?_⟩
      · rw [mul_comm, ← hj, ex]
      · rw [mul_comm, ← hj, ey]
    · rintro ⟨j, hj, rfl, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, j*l = k+1 := ⟨j*l-1, by have := Nat.mul_pos hj l1; omega⟩
      refine ⟨(numerators I a0 _).1, by rw [hk]; exact (pos I k).2, ?_⟩
      rw [ends j hj]
      exact neg_one_pow_eq_or ℤ _
  refine ⟨sols, ends, ?_, fun o => ⟨p R (1*l), q R (1*l), ?_⟩⟩
  · rintro ⟨x, y, e⟩
    have d2 : (2:ℤ) ≤ d := by exact_mod_cast h2
    have y0 : y ≠ 0 := by rintro rfl; nlinarith [sq_nonneg x]
    have x0 : x ≠ 0 := by
      rintro rfl
      have : 0 < y^2 := by positivity
      nlinarith
    obtain ⟨j, hj, ex, ey⟩ := (sols |x| |y|).mp
      ⟨Int.one_le_abs x0, Int.one_le_abs y0, Or.inr (by rwa [sq_abs, sq_abs])⟩
    have E := ends j hj
    rw [← ex, ← ey, sq_abs, sq_abs, e] at E
    have : Odd (j*l) := by
      by_contra ne
      rw [(Nat.not_odd_iff_even.mp ne).neg_one_pow] at E
      omega
    exact (Nat.odd_mul.mp this).2
  · rw [ends 1 le_rfl, one_mul, o.neg_one_pow]

end Arche.Lessons.NumberFieldUnits.PellFraction
