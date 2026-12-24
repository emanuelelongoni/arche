import Arche.Lessons.ContinuedFractions.Comparison

namespace Arche.Lessons.ContinuedFractions.Best
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Comparison
noncomputable section

/-- Best approximation of the first kind. -/
def First (x : ℝ) (u v : ℤ) : Prop :=
  IsCoprime u v ∧ 1 ≤ v ∧ ∀ u' v' : ℤ, 1 ≤ v' → v' ≤ v → (u':ℚ)/v' ≠ (u:ℚ)/v →
    |x - (u:ℝ)/v| < |x - (u':ℝ)/v'|

/-- Best approximation of the second kind. -/
def Second (x : ℝ) (u v : ℤ) : Prop :=
  IsCoprime u v ∧ 1 ≤ v ∧ ∀ u' v' : ℤ, 1 ≤ v' → v' ≤ v → (u':ℚ)/v' ≠ (u:ℚ)/v →
    |v * x - u| < |v' * x - u'|

/-- Numerator and denominator of the fraction number `s` in block `k`. As `p x k` is `p_{k-1}`,
this is `(p_{k-1} + s p_k) / (q_{k-1} + s q_k)`. -/
def num (x : ℝ) (k : ℕ) (s : ℤ) : ℤ := p x k + s * p x (k+1)
def den' (x : ℝ) (k : ℕ) (s : ℤ) : ℤ := q x k + s * q x (k+1)

lemma dist_eq (x : ℝ) (u v : ℤ) (hv : 1 ≤ v) : |x - (u:ℝ)/v| = |v * x - u| / v := by
  have V : (0:ℝ) < v := by exact_mod_cast hv
  rw [eq_div_iff V.ne', ← abs_of_pos V, ← abs_mul, abs_of_pos V]
  congr 1
  field_simp

/-- Two reduced fractions with the same value have the same numerator and denominator. -/
lemma reduced {u v u' v' : ℤ} (c : IsCoprime u v) (c' : IsCoprime u' v') (hv : 1 ≤ v)
    (hv' : 1 ≤ v') (E : (u:ℚ)/v = (u':ℚ)/v') : u = u' ∧ v = v' := by
  have V : (v:ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have V' : (v':ℚ) ≠ 0 := by exact_mod_cast (show v' ≠ 0 by omega)
  rw [div_eq_div_iff V V'] at E
  have E' : u * v' = u' * v := by exact_mod_cast E
  have d1 : v ∣ v' := c.symm.dvd_of_dvd_mul_left ⟨u', by linarith⟩
  have d2 : v' ∣ v := c'.symm.dvd_of_dvd_mul_left ⟨u, by linarith⟩
  have hvv : v = v' := Int.dvd_antisymm (by omega) (by omega) d1 d2
  subst hvv
  exact ⟨mul_right_cancel₀ (by omega : v ≠ 0) E', rfl⟩

/-- Step 1. Part (a): the second kind implies the first kind. -/
lemma first_of_second {x : ℝ} {u v : ℤ} (H : Second x u v) : First x u v := by
  refine ⟨H.1, H.2.1, fun u' v' h1 h2 hne => ?_⟩
  have V' : (0:ℝ) < v' := by exact_mod_cast h1
  have L : (v':ℝ) ≤ v := by exact_mod_cast h2
  rw [dist_eq x u v H.2.1, dist_eq x u' v' h1]
  exact (div_lt_div_of_pos_right (H.2.2 u' v' h1 h2 hne) (V'.trans_le L)).trans_le
    (div_le_div_of_nonneg_left (abs_nonneg _) V' L)

variable {x : ℝ} (h : Irrational x)
include h

/-- Step 2. A best approximation of the second kind is a convergent. -/
lemma convergent_of_second {u v : ℤ} (H : Second x u v) :
    ∃ k, u = p x (k+1) ∧ v = q x (k+1) := by
  obtain ⟨n, lo, hi⟩ := locate h H.2.1
  have c := compare h n u v (by have := H.2.1; omega) hi
  refine ⟨n, reduced H.1 (convergents h n).2.1 H.2.1 (pos h n).2 ?_⟩
  by_contra ne
  exact absurd (H.2.2 _ _ (pos h n).2 lo (Ne.symm ne)) (not_lt.mpr c)

/-- Step 3. For `k ≥ 1` the convergent `p_k/q_k` is best of the second kind. Here `k = m + 1`. -/
lemma second_of_convergent (m : ℕ) : Second x (p x (m+2)) (q x (m+2)) := by
  have Q := (pos h (m+1)).2
  refine ⟨(convergents h (m+1)).2.1, Q, fun u v h1 h2 hne => ?_⟩
  rcases h2.lt_or_eq with lt | eq
  · -- a smaller denominator lies between `q_j` and `q_{j+1}` with `j ≤ k - 1`
    obtain ⟨j, lo, hi⟩ := locate h h1
    have hj : j < m+1 := by
      by_contra c
      have := q_mono h (show m+2 ≤ j+1 by omega)
      omega
    refine lt_of_lt_of_le ?_ (compare h j u v h1 hi)
    rw [abs_delta h, abs_delta h]
    exact e_anti h (by omega)
  · -- the same denominator: the numerators differ by at least one
    subst eq
    have V : (0:ℝ) < q x (m+2) := by exact_mod_cast Q
    have np : p x (m+2) - u ≠ 0 := fun c => hne (by rw [sub_eq_zero.mp c])
    have one : (1:ℝ) ≤ |(p x (m+2):ℝ) - u| := by exact_mod_cast Int.one_le_abs np
    have two : (2:ℝ) ≤ q x (m+3) := by
      have := q_strict h m
      exact_mod_cast (show 2 ≤ q x (m+3) by omega)
    have small : |q x (m+2) * x - p x (m+2)| < 1/2 := by
      have c := (convergents h (m+1)).2.2.2.1
      rw [dist_eq x _ _ Q, div_lt_iff₀ V] at c
      refine c.trans_le ?_
      rw [show 1 / ((q x (m+2):ℝ) * q x (m+3)) * q x (m+2) = 1 / q x (m+3) by field_simp]
      exact one_div_le_one_div_of_le two_pos two
    have tri := abs_sub_le (p x (m+2):ℝ) (q x (m+2) * x) u
    rw [abs_sub_comm (p x (m+2):ℝ) (q x (m+2) * x)] at tri
    linarith

/-! Step 4. The two lists. Block `k` contains the fractions with `0 ≤ s ≤ a_{k+1}`; its end is the
beginning of block `k + 2`. Even blocks lie above `α`, odd blocks below. -/

omit h in
lemma num_end (x : ℝ) (k : ℕ) : num x k (a x (k+1)) = p x (k+2) ∧
    den' x k (a x (k+1)) = q x (k+2) := by
  simp only [num, den', p, q]; constructor <;> ring

omit h in
/-- Neighbours in a list have determinant one. -/
lemma neighbours (x : ℝ) (k : ℕ) (s : ℤ) :
    num x k s * den' x k (s+1) - num x k (s+1) * den' x k s = (-1)^k := by
  have d := det x k
  simp only [num, den']
  linear_combination -d

omit h in
lemma coprime (k : ℕ) (s : ℤ) : IsCoprime (num x k s) (den' x k s) := by
  have S : ((-1:ℤ)^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  refine ⟨(-1)^k * q x (k+1), -(-1)^k * p x (k+1), ?_⟩
  have d := det x k
  simp only [num, den']
  linear_combination (-(-1)^k) * d + S

lemma den_pos (k : ℕ) {s : ℤ} (hs : 1 ≤ s) : 1 ≤ den' x k s := by
  have := pos h k
  unfold den'
  nlinarith

/-- The fractions of block `k` lie on the side of `α` given by the parity of `k`. -/
lemma side (k : ℕ) (s : ℤ) (hs : s ≤ a x (k+1)) :
    0 < (-1:ℝ)^k * (num x k s - den' x k s * x) := by
  have E : (-1:ℝ)^k * (num x k s - den' x k s * x) = (a x (k+1) - s) * e x (k+1) + e x (k+2) := by
    have r := e_rec x k
    have : (-1:ℝ)^k * (num x k s - den' x k s * x) = e x k - s * e x (k+1) := by
      simp only [e, num, den', pow_succ]
      push_cast
      ring
    rw [this, r]; ring
  rw [E]
  have : (0:ℝ) ≤ a x (k+1) - s := sub_nonneg.mpr (by exact_mod_cast hs)
  nlinarith [e_pos h (k+1), e_pos h (k+2), mul_nonneg this (e_pos h (k+1)).le]

omit h in
/-- The distance of a fraction from `α`, without absolute value. -/
lemma dist_side (k : ℕ) (u v : ℤ) (hv : 1 ≤ v) (S : 0 < (-1:ℝ)^k * ((u:ℝ) - v * x)) :
    |x - (u:ℝ)/v| = (-1:ℝ)^k * ((u:ℝ)/v - x) := by
  have V : (0:ℝ) < v := by exact_mod_cast hv
  have P : 0 < (-1:ℝ)^k * ((u:ℝ)/v - x) := by
    have := div_pos S V
    rwa [mul_div_assoc, sub_div, mul_div_cancel_left₀ _ V.ne'] at this
  rw [← abs_of_pos P, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]

/-- No room between neighbours: a fraction strictly between two consecutive fractions of a list
has a larger denominator than the one closer to `α`. -/
lemma no_room (k : ℕ) (s : ℤ) (hs : s + 1 ≤ a x (k+1)) (hM : 1 ≤ den' x k s)
    (hM' : 1 ≤ den' x k (s+1)) (u v : ℤ) (hv : 1 ≤ v) (S : 0 < (-1:ℝ)^k * ((u:ℝ) - v * x))
    (near : |x - (num x k (s+1) : ℝ)/den' x k (s+1)| < |x - (u:ℝ)/v|)
    (far : |x - (u:ℝ)/v| ≤ |x - (num x k s : ℝ)/den' x k s|)
    (ne : (u:ℚ)/v ≠ (num x k s : ℚ)/den' x k s) : den' x k (s+1) < v := by
  rw [dist_side k _ _ hM' (side h k _ hs), dist_side k _ _ hv S] at near
  rw [dist_side k _ _ hM (side h k _ (by omega)), dist_side k _ _ hv S] at far
  have nb := congrArg (Int.cast : ℤ → ℝ) (neighbours x k s)
  push_cast at nb
  have ne' : (u:ℝ)/v ≠ (num x k s : ℝ)/den' x k s := by exact_mod_cast ne
  generalize num x k s = P at *
  generalize num x k (s+1) = P' at *
  generalize den' x k s = Q at *
  generalize den' x k (s+1) = Q' at *
  have V : (0:ℝ) < v := by exact_mod_cast hv
  have hQ : (0:ℝ) < Q := by exact_mod_cast hM
  have hQ' : (0:ℝ) < Q' := by exact_mod_cast hM'
  have sq : (-1:ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  -- the gap between the neighbours
  have gapPQ : (-1:ℝ)^k * ((P:ℝ)/Q - P'/Q') = 1 / (Q * Q') := by
    rw [div_sub_div _ _ hQ.ne' hQ'.ne', mul_comm (Q:ℝ) P', nb, mul_div_assoc', sq]
  -- the gap between the first neighbour and the fraction is at least `1/(Q v)`
  have strict : 0 < (-1:ℝ)^k * ((P:ℝ)/Q - u/v) := by
    refine lt_of_le_of_ne (by linarith) (Ne.symm (mul_ne_zero (by simp) ?_))
    exact sub_ne_zero.mpr ne'.symm
  have form : (-1:ℝ)^k * ((P:ℝ)/Q - u/v) = (((-1)^k * (P * v - Q * u) : ℤ) : ℝ) / (Q * v) := by
    rw [div_sub_div _ _ hQ.ne' V.ne', mul_div_assoc']; push_cast; rfl
  have big : 1 / ((Q:ℝ) * v) ≤ (-1:ℝ)^k * ((P:ℝ)/Q - u/v) := by
    rw [form] at strict ⊢
    have i := (div_pos_iff_of_pos_right (mul_pos hQ V)).mp strict
    have i' : 1 ≤ (-1)^k * (P * v - Q * u) := by exact_mod_cast i
    exact div_le_div_of_nonneg_right (by exact_mod_cast i') (mul_pos hQ V).le
  have lt : 1 / ((Q:ℝ) * v) < 1 / (Q * Q') := by rw [← gapPQ]; linarith
  have := (one_div_lt_one_div (mul_pos hQ V) (mul_pos hQ hQ')).mp lt
  exact_mod_cast lt_of_mul_lt_mul_left this hQ.le

omit h in
/-- A closer fraction with a denominator that is not larger excludes the first kind. -/
lemma beaten {u v u' v' : ℤ} (h1 : 1 ≤ v') (h2 : v' ≤ v)
    (c : |x - (u':ℝ)/v'| < |x - (u:ℝ)/v|) : ¬ First x u v := fun F => by
  have ne : (u':ℚ)/v' ≠ (u:ℚ)/v := fun E => by
    have E' : (u':ℝ)/v' = (u:ℝ)/v := by exact_mod_cast E
    rw [E'] at c
    exact lt_irrefl _ c
  exact lt_asymm c (F.2.2 u' v' h1 h2 ne)

/-- The lists converge to `α`: far out in the list with first block `c`, the beginning of a block
is closer to `α` than a given distance. -/
lemma lists_converge (c : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ j, |x - (p x (2*j+c+2) : ℝ)/q x (2*j+c+2)| < d := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1/d)
  refine ⟨N, ?_⟩
  have Q : 1 ≤ q x (2*N+c+2) := (pos h _).2
  have Q' : (0:ℝ) < q x (2*N+c+2) := by exact_mod_cast Q
  rw [dist_eq x _ _ Q, abs_delta h, div_lt_iff₀ Q']
  have one : e x (2*N+c+2) < 1 := by
    have := e_anti h (show 0 < 2*N+c+2 by omega)
    rwa [show e x 0 = 1 by simp [e, p, q]] at this
  have l : ((2*N+c+1 : ℕ):ℤ) ≤ q x (2*N+c+2) := le_q h (2*N+c+1)
  have l' : (N:ℝ) ≤ q x (2*N+c+2) := by exact_mod_cast (show (N:ℤ) ≤ q x (2*N+c+2) by omega)
  have := (div_lt_iff₀ hd).mp (hN.trans_le l')
  linarith

/-- A fraction on the side of block `k` that is not in block `k`, not closer to `α` than its end
and not farther than its beginning, is not best of the first kind. The beginning is left out
if `k = 0`, where it would be `1/0`; there `a_0 + 1` takes its place. -/
lemma in_block (k : ℕ) (u v : ℤ) (hv : 1 ≤ v) (S : 0 < (-1:ℝ)^k * ((u:ℝ) - v * x))
    (stop : |x - (p x (k+2) : ℝ)/q x (k+2)| < |x - (u:ℝ)/v|)
    (start : k = 0 ∨ 1 ≤ k ∧ |x - (u:ℝ)/v| ≤ |x - (p x k : ℝ)/q x k| ∧ (u:ℚ)/v ≠ (p x k : ℚ)/q x k)
    (out : ∀ s : ℤ, 1 ≤ s → s ≤ a x (k+1) → (u:ℚ)/v ≠ (num x k s : ℚ)/den' x k s) :
    ¬ First x u v := by
  classical
  have A := digit_pos h k
  let C (s : ℕ) : Prop := |x - (num x k (s+1) : ℝ)/den' x k (s+1)| < |x - (u:ℝ)/v|
  have ex : ∃ s, C s := by
    refine ⟨(a x (k+1) - 1).toNat, ?_⟩
    have : (((a x (k+1) - 1).toNat : ℕ):ℤ) + 1 = a x (k+1) := by omega
    simp only [C]
    rw [this, (num_end x k).1, (num_end x k).2]
    exact stop
  -- the first fraction of the block that is closer to `α`
  have good : C (Nat.find ex) := Nat.find_spec ex
  have bound : ((Nat.find ex : ℕ):ℤ) + 1 ≤ a x (k+1) := by
    have : Nat.find ex ≤ (a x (k+1) - 1).toNat := Nat.find_min' ex (by
      have : (((a x (k+1) - 1).toNat : ℕ):ℤ) + 1 = a x (k+1) := by omega
      simp only [C]
      rw [this, (num_end x k).1, (num_end x k).2]
      exact stop)
    omega
  have prev : ∀ s, s < Nat.find ex → ¬ C s := fun s => Nat.find_min ex
  generalize Nat.find ex = s at good bound prev
  have D' := den_pos h k (s := (s:ℤ)+1) (by omega)
  rcases s with _ | s
  · rcases start with rfl | ⟨k1, far, ne⟩
    · -- larger than `a_0 + 1`, which has the denominator one
      refine beaten D' ?_ good
      simpa [den', q] using hv
    · have K : 1 ≤ q x k := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
        exact (pos h k).2
      have b0 : num x k 0 = p x k ∧ den' x k 0 = q x k := by simp [num, den']
      have good' : |x - (num x k (0+1) : ℝ)/den' x k (0+1)| < |x - (u:ℝ)/v| := by
        simpa only [C, Nat.cast_zero] using good
      have D0 : 1 ≤ den' x k (0+1) := by simpa only [Nat.cast_zero] using D'
      exact beaten D0 (no_room h k 0 (by simpa only [Nat.cast_zero] using bound)
        (by rw [b0.2]; exact K) D0 u v hv S good'
        (by rw [b0.1, b0.2]; exact far) (by rw [b0.1, b0.2]; exact ne)).le good'
  · have far := not_lt.mp (prev s (by omega))
    have good' : |x - (num x k ((s:ℤ)+1+1) : ℝ)/den' x k ((s:ℤ)+1+1)| < |x - (u:ℝ)/v| := by
      simpa only [C, Nat.cast_add, Nat.cast_one] using good
    have bound' : (s:ℤ)+1+1 ≤ a x (k+1) := by exact_mod_cast bound
    have D1 : 1 ≤ den' x k ((s:ℤ)+1+1) := den_pos h k (by omega)
    exact beaten D1 (no_room h k ((s:ℤ)+1) bound' (den_pos h k (by omega)) D1 u v hv S good' far
      (out _ (by omega) (by omega))).le good'

/-- Step 4. A best approximation of the first kind is `p_0/q_0` or a member of a list. -/
lemma list_of_first {u v : ℤ} (F : First x u v) : (u = p x 1 ∧ v = q x 1) ∨
    ∃ k s, 1 ≤ s ∧ s ≤ a x (k+1) ∧ u = num x k s ∧ v = den' x k s := by
  classical
  by_contra no
  rw [not_or] at no
  have hv := F.2.1
  have V : (0:ℝ) < v := by exact_mod_cast hv
  have out0 : (u:ℚ)/v ≠ (p x 1 : ℚ)/q x 1 := fun E =>
    no.1 (reduced F.1 (convergents h 0).2.1 hv (pos h 0).2 E)
  have out (k : ℕ) (s : ℤ) (h1 : 1 ≤ s) (h2 : s ≤ a x (k+1)) :
      (u:ℚ)/v ≠ (num x k s : ℚ)/den' x k s := fun E =>
    no.2 ⟨k, s, h1, h2, reduced F.1 (coprime k s) hv (den_pos h k h1) E⟩
  -- the fraction is on one of the two sides, because `α` is irrational
  have off : (u:ℝ) - v * x ≠ 0 := by
    have := (h.intCast_mul (show v ≠ 0 by omega)).ne_int u
    exact sub_ne_zero.mpr this.symm
  obtain ⟨c, hc, S⟩ : ∃ c, (c = 0 ∨ c = 1) ∧ 0 < (-1:ℝ)^c * ((u:ℝ) - v * x) := by
    rcases off.lt_or_gt with l | g
    · exact ⟨1, Or.inr rfl, by rw [pow_one]; linarith⟩
    · exact ⟨0, Or.inl rfl, by rw [pow_zero]; linarith⟩
  have d : 0 < |x - (u:ℝ)/v| := by
    rw [dist_side c u v hv S]
    have := div_pos S V
    rwa [mul_div_assoc, sub_div, mul_div_cancel_left₀ _ V.ne'] at this
  -- the first block of this list whose end is closer to `α` than the fraction
  have ex := lists_converge h c d
  have stop := Nat.find_spec ex
  have prev : ∀ j, j < Nat.find ex → _ := fun j => Nat.find_min ex
  generalize Nat.find ex = j at stop prev
  refine in_block h (2*j+c) u v hv ?_ stop ?_ (out _) F
  · rwa [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · rcases j with _ | j
    · rcases hc with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨le_rfl, not_lt.mp fun c => ?_, out0⟩
        -- smaller than `a_0`, which has the denominator one
        exact beaten (show 1 ≤ q x 1 by simp [q]) (by simpa [q] using hv) c F
    · refine Or.inr ⟨by omega, ?_, ?_⟩
      · have := not_lt.mp (prev j (by omega))
        rwa [show 2*(j+1)+c = 2*j+c+2 by ring]
      · have := out (2*j+c) _ (digit_pos h _) le_rfl
        rwa [(num_end x _).1, (num_end x _).2, ← show 2*(j+1)+c = 2*j+c+2 by ring] at this

/-- Step 5. If `a_1 ≥ 4`, then `a_0 + 1/2`, the fraction for `k = 0` and `t = 2`, is not best of
the first kind, because `a_0` is closer. -/
lemma half_not_first (h4 : 4 ≤ a x 1) : ¬ First x (num x 0 2) (den' x 0 2) := by
  have g : (0:ℝ) < x - a x 0 := sub_pos.mpr (gap h 0)
  have small : x - a x 0 < 1/4 := by
    have T : (4:ℝ) < t x 1 := lt_of_le_of_lt (by exact_mod_cast h4) (gap h 1)
    have E : t x 1 = 1 / (x - a x 0) := rfl
    rw [E, lt_div_iff₀ g] at T
    linarith
  refine beaten (u' := a x 0) (v' := 1) le_rfl (by simp [den', q]) ?_
  simp only [num, den', p, q]
  push_cast
  rw [abs_of_pos (by simpa using g), abs_of_neg (by linarith)]
  linarith

omit h in
/-- A number with `a_1 ≥ 4`: the seventh part of the root of two, `[0; 4, ...]`. -/
lemma example_number : Irrational (√2 / 7) ∧ a (√2 / 7) 0 = 0 ∧ a (√2 / 7) 1 = 4 := by
  have S := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have N := Real.sqrt_nonneg 2
  have L : 1.4 < √2 := by nlinarith
  have U : √2 < 1.42 := by nlinarith
  have A : ⌊√2 / 7⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  refine ⟨irrational_sqrt_two.div_natCast (by norm_num : (7:ℕ) ≠ 0), A, ?_⟩
  change ⌊1 / (√2 / 7 - ⌊√2 / 7⌋)⌋ = 4
  rw [A, Int.cast_zero, sub_zero, one_div_div, Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- nt.continued-fractions.best.proof. Parts (a), (b) and (c). The convergent `p_k/q_k` is
`p x (k+1) / q x (k+1)`, and `a_{k+1}` is `a x (k+1)`. The last part says that for the irrational
number `√2/7` the intermediate fraction with `k = 0` and `t = 2` is not best of the first kind. -/
theorem best :
    (∀ u v, Second x u v → First x u v) ∧
    (∀ u v, Second x u v → ∃ k, u = p x (k+1) ∧ v = q x (k+1)) ∧
    (∀ k, 1 ≤ k → Second x (p x (k+1)) (q x (k+1))) ∧
    (∀ u v, First x u v → (u = p x 1 ∧ v = q x 1) ∨
      ∃ (k : ℕ) (s : ℤ), 1 ≤ s ∧ s ≤ a x (k+1) ∧
        u = p x k + s * p x (k+1) ∧ v = q x k + s * q x (k+1)) ∧
    (∀ k, p x k + a x (k+1) * p x (k+1) = p x (k+2) ∧
      q x k + a x (k+1) * q x (k+1) = q x (k+2)) ∧
    ∃ y : ℝ, Irrational y ∧ ∃ (k : ℕ) (s : ℤ), 1 ≤ s ∧ s < a y (k+1) ∧
      ¬ First y (p y k + s * p y (k+1)) (q y k + s * q y (k+1)) := by
  refine ⟨fun _ _ => first_of_second, fun _ _ => convergent_of_second h, ?_,
    fun _ _ => list_of_first h, num_end x, ?_⟩
  · rintro (_ | m) hk
    · omega
    · exact second_of_convergent h m
  · obtain ⟨i, -, A⟩ := example_number
    exact ⟨_, i, 0, 2, by norm_num, by rw [A]; norm_num, half_not_first i A.ge⟩

end
end Arche.Lessons.ContinuedFractions.Best
