import Arche.Lessons.ContinuedFractions.Error

namespace Arche.Lessons.ContinuedFractions.EverySequence

open Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction

noncomputable section

/-- Numerators from given digits; index zero stores the term at -1. -/
def P (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => s 0
  | n+2 => s (n+1) * P s (n+1) + P s n

/-- Denominators from given digits; index zero stores the term at -1. -/
def Q (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => s (n+1) * Q s (n+1) + Q s n

/-- The fraction `p_k/q_k` of the given digits. -/
def r (s : ℕ → ℤ) (k : ℕ) : ℝ := P s (k+1) / Q s (k+1)

lemma p_eq (x : ℝ) : ∀ k, p x k = P (a x) k
  | 0 => rfl
  | 1 => rfl
  | k+2 => by rw [p, P, p_eq x (k+1), p_eq x k]

lemma q_eq (x : ℝ) : ∀ k, q x k = Q (a x) k
  | 0 => rfl
  | 1 => rfl
  | k+2 => by rw [q, Q, q_eq x (k+1), q_eq x k]

/-! Step 1: the fractions converge. -/

lemma det (s : ℕ → ℤ) (k : ℕ) :
    P s (k+1) * Q s k - P s k * Q s (k+1) = -(-1)^k := by
  induction k with
  | zero => simp [P, Q]
  | succ k ih => rw [P, Q, pow_succ]; linear_combination -ih

variable {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1))
include hs

lemma Q_pos (k : ℕ) : 0 ≤ Q s k ∧ 1 ≤ Q s (k+1) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    have E : Q s (k+1+1) = s (k+1) * Q s (k+1) + Q s k := rfl
    have A : Q s (k+1) ≤ s (k+1) * Q s (k+1) := le_mul_of_one_le_left (by omega) (hs k)
    exact ⟨by omega, by omega⟩

lemma Q_rec (k : ℕ) : Q s (k+1) + Q s k ≤ Q s (k+2) := by
  have E : Q s (k+1+1) = s (k+1) * Q s (k+1) + Q s k := rfl
  have A : Q s (k+1) ≤ s (k+1) * Q s (k+1) :=
    le_mul_of_one_le_left (by linarith [(Q_pos hs k).2]) (hs k)
  linarith

lemma Q_grow (k : ℕ) : (k:ℤ) ≤ Q s (k+1) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rcases k with _|k
    · simpa using (Q_pos hs 1).2
    · have := Q_rec hs (k+1)
      have := (Q_pos hs k).2
      push_cast at *
      linarith

lemma Qr (k : ℕ) : (0:ℝ) < Q s (k+1) := by
  exact_mod_cast (show 0 < Q s (k+1) by linarith [(Q_pos hs k).2])

/-- The distance of two consecutive fractions. -/
def gapSize (s : ℕ → ℤ) (k : ℕ) : ℝ := 1 / ((Q s (k+2):ℝ) * Q s (k+1))

lemma difference (k : ℕ) : r s (k+1) - r s k = (-1)^k * gapSize s k := by
  have d := congrArg (Int.cast : ℤ → ℝ) (det s (k+1))
  push_cast at d
  unfold r gapSize
  rw [div_sub_div _ _ (Qr hs (k+1)).ne' (Qr hs k).ne', mul_one_div]
  congr 1
  rw [pow_succ] at d
  linarith

lemma gap_pos (k : ℕ) : 0 < gapSize s k :=
  one_div_pos.mpr (mul_pos (Qr hs (k+1)) (Qr hs k))

/-- The absolute values of the differences decrease strictly. -/
lemma gap_anti (k : ℕ) : gapSize s (k+1) < gapSize s k := by
  apply one_div_lt_one_div_of_lt (mul_pos (Qr hs (k+1)) (Qr hs k))
  have A : (Q s (k+1):ℝ) < Q s (k+3) := by
    have := Q_rec hs (k+1)
    have := (Q_pos hs (k+1)).2
    have := (Q_pos hs k).2
    exact_mod_cast (show Q s (k+1) < Q s (k+3) by
      change Q s (k+1+2) ≥ _ at *; linarith)
  change (Q s (k+2):ℝ) * Q s (k+1) < Q s (k+3) * Q s (k+2)
  nlinarith [Qr hs (k+1)]

lemma gap_zero : Tendsto (gapSize s) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k => (gap_pos hs k).le) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with k hk
  have K : (0:ℝ) < k := by exact_mod_cast hk
  apply one_div_le_one_div_of_le K
  have A : (k:ℝ) ≤ Q s (k+1) := by exact_mod_cast Q_grow hs k
  have B : (1:ℝ) ≤ Q s (k+2) := by exact_mod_cast (Q_pos hs (k+1)).2
  nlinarith

/-- Fractions with even index increase and those with odd index decrease. -/
lemma two_steps (k : ℕ) : 0 < (-1)^k * (r s (k+2) - r s k) := by
  have E : (-1:ℝ)^k * (r s (k+2) - r s k) = gapSize s k - gapSize s (k+1) := by
    have S : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have A := difference hs k
    have B := difference hs (k+1)
    rw [pow_succ] at B
    change r s (k+2) - r s (k+1) = _ at B
    linear_combination (-1:ℝ)^k * A + (-1:ℝ)^k * B + (gapSize s k - gapSize s (k+1)) * S
  rw [E]
  exact sub_pos.mpr (gap_anti hs k)

/-- Step 1. The fractions converge to a number strictly between any two consecutive ones. -/
theorem converge : ∃ α : ℝ, Tendsto (r s) atTop (𝓝 α) ∧
    ∀ k, 0 < (-1)^k * (α - r s k) ∧ (-1)^k * (α - r s k) < gapSize s k := by
  have up : StrictMono fun n => r s (2*n) := strictMono_nat_of_lt_succ fun n => by
    have := two_steps hs (2*n)
    rw [(even_two_mul n).neg_one_pow, one_mul] at this
    exact sub_pos.mp this
  have down : StrictAnti fun n => r s (2*n+1) := strictAnti_nat_of_succ_lt fun n => by
    have := two_steps hs (2*n+1)
    rw [(odd_two_mul_add_one n).neg_one_pow, neg_one_mul, neg_pos] at this
    exact sub_neg.mp this
  have lt (n : ℕ) : r s (2*n) < r s (2*n+1) := by
    have := difference hs (2*n)
    rw [(even_two_mul n).neg_one_pow, one_mul] at this
    linarith [gap_pos hs (2*n)]
  have cross (n m : ℕ) : r s (2*n) < r s (2*m+1) :=
    (up.monotone (le_max_left n m)).trans_lt
      ((lt _).trans_le (down.antitone (le_max_right n m)))
  have bdd : BddAbove (Set.range fun n => r s (2*n)) :=
    ⟨r s 1, by rintro _ ⟨n, rfl⟩; exact (cross n 0).le⟩
  let α := ⨆ n, r s (2*n)
  have lo (n : ℕ) : r s (2*n) < α := (up n.lt_succ_self).trans_le (le_ciSup bdd (n+1))
  have hi (n : ℕ) : α < r s (2*n+1) :=
    (ciSup_le fun m => (cross m (n+1)).le).trans_lt (down n.lt_succ_self)
  have between (k : ℕ) : 0 < (-1)^k * (α - r s k) ∧ (-1)^k * (α - r s k) < gapSize s k := by
    have D := difference hs k
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · rw [(even_two_mul n).neg_one_pow, one_mul] at *
      constructor <;> linarith [lo n, hi n]
    · rw [(odd_two_mul_add_one n).neg_one_pow] at *
      have L := lo (n+1)
      rw [show 2*(n+1) = 2*n+1+1 by ring] at L
      constructor <;> linarith [hi n]
  refine ⟨α, ?_, between⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (gap_zero hs)
  have e : dist (r s k) α = (-1)^k * (α - r s k) := by
    rw [dist_comm, Real.dist_eq, ← abs_of_pos (between k).1, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
  rw [e]
  exact (between k).2.le

/-- Step 2. The limit is irrational. -/
theorem irrational {α : ℝ}
    (hb : ∀ k, 0 < (-1)^k * (α - r s k) ∧ (-1)^k * (α - r s k) < gapSize s k) :
    Irrational α := by
  rintro ⟨u, rfl⟩
  let k := u.den
  have y : (0:ℝ) < u.den := by exact_mod_cast u.den_pos
  have q1 := Qr hs k
  have q2 := Qr hs (k+1)
  let z : ℤ := (-1)^k * (Q s (k+1) * u.num - P s (k+1) * u.den)
  have E : (z:ℝ) = (-1)^k * ((u:ℝ) - r s k) * (Q s (k+1) * u.den) := by
    unfold z r
    rw [Rat.cast_def]
    push_cast
    field_simp
  have z0 : 0 < z := by
    have : (0:ℝ) < z := by rw [E]; exact mul_pos (hb k).1 (mul_pos q1 y)
    exact_mod_cast this
  have z1 : (z:ℝ) * Q s (k+2) < u.den := by
    have T := mul_lt_mul_of_pos_right (hb k).2 (mul_pos (mul_pos q1 y) q2)
    have F : gapSize s k * (Q s (k+1) * u.den * Q s (k+1+1)) = u.den := by
      unfold gapSize
      change 1 / ((Q s (k+1+1):ℝ) * Q s (k+1)) * _ = _
      field_simp
    rw [F, ← mul_assoc, ← E] at T
    exact T
  have big : ((k+1 : ℕ):ℤ) ≤ Q s (k+2) := Q_grow hs (k+1)
  have z2 : z * Q s (k+2) < u.den := by exact_mod_cast z1
  have : Q s (k+2) ≤ z * Q s (k+2) := le_mul_of_one_le_left (by omega) z0
  push_cast at big
  omega

omit hs in
/-- Step 3, the shift of the numerators and denominators. -/
lemma shift (s : ℕ → ℤ) (k : ℕ) :
    P s (k+1) = s 0 * P (fun i => s (i+1)) k + Q (fun i => s (i+1)) k ∧
      Q s (k+1) = P (fun i => s (i+1)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [P, Q]
    | 1 => simp [P, Q]; ring
    | k+2 =>
      have A := ih k (by omega)
      have B := ih (k+1) (by omega)
      change s (k+1+1) * P s (k+1+1) + P s (k+1) = s 0 * (s (k+1+1) * _ + _) + (s (k+1+1) * _ + _)
        ∧ s (k+1+1) * Q s (k+1+1) + Q s (k+1) = s (k+1+1) * _ + _
      rw [A.1, A.2, B.1, B.2]
      constructor <;> ring

/-- Step 3 for the first digit: leaving out the first digit gives the next complete quotient. -/
theorem first_digit {α : ℝ} (hα : Tendsto (r s) atTop (𝓝 α)) :
    a α 0 = s 0 ∧ Tendsto (r fun i => s (i+1)) atTop (𝓝 (t α 1)) := by
  have hs' : ∀ k, 1 ≤ (fun i => s (i+1)) (k+1) := fun k => hs (k+1)
  obtain ⟨β, lim, b⟩ := converge (s := fun i => s (i+1)) hs'
  have b1 : 1 < β := by
    have B := (b 0).1
    have A : (1:ℝ) ≤ s 1 := by exact_mod_cast hs 0
    simp [r, P, Q] at B
    linarith
  have R (k : ℕ) : r s (k+1) = s 0 + (r (fun i => s (i+1)) k)⁻¹ := by
    have A := shift s (k+1)
    have B := Qr hs (k+1)
    unfold r
    rw [A.2] at B
    rw [A.1, A.2]
    push_cast
    field_simp
  have E : α = s 0 + β⁻¹ := by
    refine tendsto_nhds_unique (hα.comp (tendsto_add_atTop_nat 1)) ?_
    exact (tendsto_const_nhds.add (lim.inv₀ (by linarith))).congr fun k => (R k).symm
  have i0 : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have i1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ b1
  have F : ⌊α⌋ = s 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨F, ?_⟩
  have T : t α 1 = β := by
    change 1 / (α - ⌊α⌋) = β
    rw [F, E, add_sub_cancel_left, one_div, inv_inv]
  rwa [T]

omit hs in
lemma t_shift (x : ℝ) (k : ℕ) : t x (k+1) = t (t x 1) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [t, ih]; rfl

/-- Step 3. The partial quotients of the limit are the given numbers. -/
theorem digits {α : ℝ} (hα : Tendsto (r s) atTop (𝓝 α)) (k : ℕ) : a α k = s k := by
  induction k generalizing s α with
  | zero => exact (first_digit hs hα).1
  | succ k ih =>
    have := ih (s := fun i => s (i+1)) (fun k => hs (k+1)) (first_digit hs hα).2
    unfold a at *
    rwa [t_shift]

omit hs in
/-- Step 4, first part: by the bounds for the error, the convergents of a number converge to it. -/
theorem to_number {x : ℝ} (h : Irrational x) : Tendsto (r (a x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with k hk
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have e := ((Error.error h).2.2 k).2
  have hd := Error.digit_pos h
  rw [dist_comm, Real.dist_eq, r, ← p_eq, ← q_eq]
  refine e.le.trans (one_div_le_one_div_of_le K ?_)
  have A : (k:ℝ) ≤ q x (k+1) := by rw [q_eq]; exact_mod_cast Q_grow hd k
  have B : (1:ℝ) ≤ q x (k+1) := by rw [q_eq]; exact_mod_cast (Q_pos hd k).2
  have C : (1:ℝ) ≤ a x (k+1) := by exact_mod_cast hd k
  nlinarith [mul_nonneg (sub_nonneg.mpr C) (sq_nonneg (q x (k+1):ℝ))]

omit hs in
/-- Step 4. Two irrational numbers with the same partial quotients are equal. -/
theorem unique {x y : ℝ} (hx : Irrational x) (hy : Irrational y) (e : ∀ k, a x k = a y k) :
    x = y := by
  have A := to_number hx
  rw [funext e] at A
  exact tendsto_nhds_unique A (to_number hy)

/-- The form that is used later: the limit of the fractions is irrational and has the digits. -/
theorem of_limit {α : ℝ} (hα : Tendsto (r s) atTop (𝓝 α)) :
    Irrational α ∧ ∀ k, a α k = s k := by
  obtain ⟨β, lim, b⟩ := converge hs
  obtain rfl := tendsto_nhds_unique hα lim
  exact ⟨irrational hs b, digits hs hα⟩

/-- nt.continued-fractions.every-sequence.proof. For given digits `s 0`, `s k ≥ 1` the fractions
`p_k/q_k = P s (k+1) / Q s (k+1)` converge to an irrational number (a), whose partial quotients
are the given ones (b), and no other irrational number has these partial quotients (c). -/
theorem everySequence : ∃ α : ℝ,
    (Tendsto (fun k => (P s (k+1) : ℝ) / Q s (k+1)) atTop (𝓝 α) ∧ Irrational α) ∧
    (∀ k, a α k = s k) ∧
    ∀ β : ℝ, Irrational β → (∀ k, a β k = s k) → β = α := by
  obtain ⟨α, lim, b⟩ := converge hs
  have I := irrational hs b
  have D := digits hs lim
  exact ⟨α, ⟨lim, I⟩, D, fun β hβ e => unique hβ I fun k => (e k).trans (D k).symm⟩

end
end Arche.Lessons.ContinuedFractions.EverySequence
