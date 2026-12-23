import Arche.Lessons.Mixing.Distance
import Arche.Lessons.Mixing.Eigenvalues

/-! The relaxation time of a reversible chain bounds the distance `d(t)` on both sides. -/

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.MarkovChains.Reversible
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance Arche.Lessons.Mixing.Eigenvalues
noncomputable section
namespace Arche.Lessons.Mixing.Spectral
variable {S : Type} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {p : S → ℝ}

/-- The relaxation time `1 / (1 - λ)` with `λ = max_{j ≥ 2} |λ_j|`. -/
def trel (P : Matrix S S ℝ) : ℝ := 1 / (1 - lamStar P)

/-- The smallest weight. -/
def pmin [Nonempty S] (p : S → ℝ) : ℝ := univ.inf' univ_nonempty p

omit [DecidableEq S] in
lemma pmin_pos [Nonempty S] (h : Rev P p) : 0 < pmin p :=
  (lt_inf'_iff _).mpr fun x _ => h.pos x

omit [DecidableEq S] in
lemma pmin_le [Nonempty S] (p : S → ℝ) (x : S) : pmin p ≤ p x := inf'_le _ (mem_univ x)

/-- Step 1, the bound before the choice of `t`. -/
lemma upper [Nonempty S] (h : Rev P p) (n2 : 2 ≤ Fintype.card S) (t : ℕ) :
    d P p t ≤ lamStar P ^ t / (2 * pmin p) := by
  obtain ⟨B, b1, -, est⟩ := h.frame
  obtain ⟨-, maj⟩ := lamStar_spec B b1 n2
  have m := pmin_pos h
  refine d_le fun x => ?_
  rw [tv_eq_half (pow_row_mem h.chain t x) h.mem]
  have e (y) : |(P ^ t) x y - p y| ≤ lamStar P ^ t * (p y / pmin p) := by
    refine (est _ lamStar_nonneg maj t x y).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg lamStar_nonneg t))
    -- `√(π_y/π_x) ≤ π_y / π_min`
    rw [Real.sqrt_le_left (div_nonneg (h.pos y).le m.le), div_pow, sq, sq]
    rw [div_le_div_iff₀ (h.pos x) (mul_pos m m)]
    have : pmin p * pmin p ≤ p y * p x := mul_le_mul (pmin_le p y) (pmin_le p x) m.le (h.pos y).le
    nlinarith [mul_le_mul_of_nonneg_left this (h.pos y).le]
  calc _ ≤ 1 / 2 * ∑ y, lamStar P ^ t * (p y / pmin p) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => e y) (by norm_num)
    _ = _ := by rw [← mul_sum, ← sum_div, h.one]; field_simp

/-- Step 2: an eigenfunction gives a lower bound. -/
lemma lower [Nonempty S] (h : Rev P p) (n2 : 2 ≤ Fintype.card S) (t : ℕ) :
    lamStar P ^ t ≤ 2 * d P p t := by
  obtain ⟨B, b1, -, -⟩ := h.frame
  obtain ⟨⟨j, hj, ej⟩, -⟩ := lamStar_spec B b1 n2
  have z : ∑ y, p y * B.f j y = 0 := by
    have := B.orth j B.first
    rw [B.one, ite_eq_right hj] at this
    simpa [innerW] using this
  have power (k : ℕ) : (P^k) *ᵥ B.f j = (B.l j ^ k) • B.f j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, B.eigen, smul_smul, pow_succ]
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun x => |B.f j x|) univ_nonempty
  have pos : 0 < |B.f j x| := by
    by_contra! c
    have z (y) := abs_nonpos_iff.mp ((hx y (mem_univ y)).trans c)
    have bad := B.orth j j
    simp [innerW, z] at bad
  have eq : B.l j ^ t * B.f j x = ∑ y, ((P ^ t) x y - p y) * B.f j y := by
    simp only [sub_mul, sum_sub_distrib, z, sub_zero]
    exact (congrFun (power t) x).symm
  apply le_of_mul_le_mul_right _ pos
  rw [← ej, ← abs_pow, ← abs_mul, eq]
  have half := tv_eq_half (pow_row_mem h.chain t x) h.mem
  calc _ ≤ ∑ y, |((P ^ t) x y - p y) * B.f j y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |(P ^ t) x y - p y| * |B.f j x| := sum_le_sum fun y _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx y (mem_univ y)) (abs_nonneg _)
    _ = 2 * tv ((P ^ t) x) p * |B.f j x| := by rw [← sum_mul, half]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (row_le_d P p t x) (by norm_num)) (abs_nonneg _)

/-- prob.mixing.spectral.proof -/
theorem spectral [Nonempty S] (h : Rev P p) (n2 : 2 ≤ Fintype.card S) (l1 : lamStar P < 1)
    (ε : ℝ) (e0 : 0 < ε) (_e1 : ε < 1 / 2) (t : ℕ) :
    (trel P * Real.log (1 / (ε * pmin p)) ≤ t → d P p t ≤ ε) ∧
    (d P p t ≤ ε → (trel P - 1) * Real.log (1 / (2 * ε)) ≤ t) := by
  have g : 0 < 1 - lamStar P := by linarith
  have l0 : 0 ≤ lamStar P := lamStar_nonneg
  have m := pmin_pos h
  constructor
  · intro ht
    refine (upper h n2 t).trans ?_
    rw [trel, one_div_mul_eq_div, div_le_iff₀ g] at ht
    have a : lamStar P ≤ Real.exp (-(1 - lamStar P)) := by
      have := Real.add_one_le_exp (-(1 - lamStar P)); linarith
    have b : lamStar P ^ t ≤ ε * pmin p := by
      calc _ ≤ Real.exp (-(1 - lamStar P)) ^ t := pow_le_pow_left₀ l0 a t
        _ = Real.exp (-(t * (1 - lamStar P))) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (1 / (ε * pmin p))) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log (mul_pos e0 m)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos e0 m]
  · intro hd
    rcases l0.eq_or_lt with z | pos
    · rw [trel, ← z]; simp
    have b : lamStar P ^ t ≤ 2 * ε := (lower h n2 t).trans (by linarith)
    have c : Real.log (1 / (2 * ε)) ≤ t * Real.log (1 / lamStar P) := by
      have := Real.log_le_log (pow_pos pos t) b
      rw [Real.log_pow] at this
      rw [one_div, one_div, Real.log_inv, Real.log_inv]
      linarith
    have r : Real.log (1 / lamStar P) ≤ (1 - lamStar P) / lamStar P := by
      have := Real.log_le_sub_one_of_pos (one_div_pos.mpr pos)
      refine this.trans (le_of_eq ?_)
      field_simp
    have e : trel P - 1 = lamStar P / (1 - lamStar P) := by rw [trel]; field_simp; ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ g]
    calc lamStar P * Real.log (1 / (2 * ε))
        ≤ lamStar P * (t * ((1 - lamStar P) / lamStar P)) := mul_le_mul_of_nonneg_left
          (c.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg t))) l0
      _ = _ := by field_simp

end Arche.Lessons.Mixing.Spectral
