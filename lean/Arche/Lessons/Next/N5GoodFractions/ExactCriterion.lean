import Arche.Lessons.Next.N5GoodFractions.Recognise

/-!
When a fraction is a convergent (`nt.good-fractions.exact-criterion`).

`seg b 0 n` is `[b₀; b₁, …, bₙ]`. The convergent `p_k / q_k` of `α` is `p α (k+1) / q α (k+1)`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.ExactCriterion

open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.First.W8Digits.Matrix
open Arche.Lessons.Next.N5GoodFractions.Recognise
open Arche.Lessons.ContinuedFractions.EverySequence (P Q p_eq q_eq Q_pos Q_rec)
open Arche.Lessons.Approximation.ContinuedFraction (a t p q convergents large pos)

/-- `u / v` is one of the convergents of `α`. -/
def IsConvergent (α : ℝ) (u v : ℤ) : Prop :=
  ∃ k : ℕ, (u / v : ℝ) = p α (k + 1) / q α (k + 1)

/-- `v'` is the denominator, in lowest terms, of `[b₀; …, b_{n-1}]`, and `0` if `n = 0`. -/
def Before (b : ℕ → ℤ) (n : ℕ) (v' : ℤ) : Prop :=
  (n = 0 → v' = 0) ∧
    ∀ k, n = k + 1 → 1 ≤ v' ∧ ∃ u' : ℤ, IsCoprime u' v' ∧ seg b 0 k = u' / v'

lemma before_Q {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) (n : ℕ) : Before b n (Q b n) :=
  ⟨fun h => by rw [h]; rfl, fun k h => by
    subst h; exact ⟨(fraction hb k).2, P b (k + 1), coprime b k, (fraction hb k).1⟩⟩

lemma Before.eq {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) {n : ℕ} {v' : ℤ} (h : Before b n v') :
    v' = Q b n := by
  rcases n with _ | k
  · exact h.1 rfl
  · obtain ⟨h1, u', co, e⟩ := h.2 k rfl
    exact (first_column hb h1 co e).2.symm

/-- Step 1. The remainder `ω` that belongs to the error: it exists, it is unique, and it is larger
than one exactly if the inequality holds. -/
lemma remainder {α : ℝ} {n : ℕ} {u u' v v' : ℤ} (hv : 1 ≤ v)
    (det : u * v' - u' * v = (-1) ^ (n + 1)) (sgn : 0 < (-1) ^ n * (α - u / v)) :
    ∃ ω : ℝ, (0 < v * ω + v' ∧ α = (u * ω + u') / (v * ω + v')) ∧
      (∀ ω' : ℝ, 0 < v * ω' + v' → α = (u * ω' + u') / (v * ω' + v') → ω' = ω) ∧
      (0 ≤ v' → (1 < ω ↔ |α - u / v| < 1 / (v * (v + v')))) := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have s2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have δ : |α - u / v| = (-1) ^ n * (α - u / v) := by
    rw [← abs_of_pos sgn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have D : (u * v' - u' * v : ℝ) = -(-1) ^ n := by
    have := congrArg (Int.cast : ℤ → ℝ) det
    push_cast at this
    rw [this, pow_succ]; ring
  -- the error of the image of `x`
  have err (x : ℝ) (hx : 0 < v * x + v') :
      (u * x + u') / (v * x + v') - u / v = (-1) ^ n / (v * (v * x + v')) := by
    rw [div_sub_div _ _ hx.ne' v0.ne', div_eq_div_iff (mul_pos hx v0).ne' (mul_pos v0 hx).ne']
    linear_combination -(v * (v * x + v')) * D
  rw [δ]
  generalize hd : (-1) ^ n * (α - u / v) = d at *
  have αe : α - u / v = (-1) ^ n * d := by rw [← hd, ← mul_assoc, s2, one_mul]
  have key (x : ℝ) (hx : 0 < v * x + v') :
      α = (u * x + u') / (v * x + v') ↔ v * x + v' = 1 / (v * d) := by
    have h1 : α = (u * x + u') / (v * x + v') ↔ (-1) ^ n * d = (-1) ^ n / (v * (v * x + v')) := by
      rw [← αe, ← err x hx, sub_left_inj]
    have n0 : ((-1 : ℝ) ^ n) ≠ 0 := by positivity
    rw [h1, div_eq_mul_one_div, mul_right_inj' n0, eq_div_iff (by positivity),
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have w (x : ℝ) : v * ((x - v') / v) + v' = x := by field_simp; ring
  have pd : 0 < 1 / (v * d) := by positivity
  refine ⟨(1 / (v * d) - v') / v, ⟨by rw [w]; exact pd, (key _ (by rw [w]; exact pd)).mpr (w _)⟩,
    fun x hx h => ?_, fun h0 => ?_⟩
  · rw [eq_div_iff v0.ne', ← (key x hx).mp h]; ring
  · have v1 : (0 : ℝ) ≤ v' := by exact_mod_cast h0
    rw [lt_div_iff₀ v0, one_mul, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity),
      lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith

variable {α : ℝ} {u v : ℤ}

/-- Steps 2 and 3, for a chosen expansion. -/
lemma criterion (hα : Irrational α) (hv : 1 ≤ v) (co : IsCoprime u v) {n : ℕ} {b : ℕ → ℤ}
    (hb : ∀ k, 1 ≤ b (k + 1)) (e : seg b 0 n = u / v) (sgn : 0 < (-1) ^ n * (α - u / v)) :
    IsConvergent α u v ↔ |α - u / v| < 1 / (v * (v + Q b n)) := by
  obtain ⟨eP, eQ⟩ := first_column hb hv co e
  have det := determinant b n
  rw [eP, eQ] at det
  obtain ⟨ω, ⟨-, val⟩, uni, big⟩ := remainder hv det sgn
  rw [← big (Q_mono hb n).1]
  constructor
  · -- Step 3
    rintro ⟨k, hk⟩
    obtain ⟨-, -, V, -, ev, od⟩ := convergents hα k
    have ha : ∀ i, 1 ≤ a α (i + 1) := fun i =>
      Int.le_floor.mpr (by push_cast; exact (large hα i).le)
    have hk' : seg (a α) 0 k = u / v := by rw [(fraction ha k).1, hk, p_eq, q_eq]
    have par : (-1 : ℤ) ^ n = (-1) ^ k := by
      rcases Nat.even_or_odd n with h | h <;> rcases Nat.even_or_odd k with g | g
      · rw [h.neg_one_pow, g.neg_one_pow]
      · have := od g
        rw [h.neg_one_pow, hk] at sgn; linarith
      · have := ev g
        rw [h.neg_one_pow, hk] at sgn; linarith
      · rw [h.neg_one_pow, g.neg_one_pow]
    obtain ⟨rfl, same⟩ := expansion_unique hb ha par hv e hk'
    have c1 := P_congr (s := b) (r := a α) (n + 1) fun i hi => same i (by omega)
    have c0 := P_congr (s := b) (r := a α) n fun i hi => same i (by omega)
    rw [← p_eq, ← q_eq] at c0 c1
    have L := large hα n
    have q0 : (0 : ℝ) ≤ q α n := by exact_mod_cast (pos hα n).1
    have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    rw [← uni (t α (n + 1)) (by rw [c0.2]; positivity) ?_]
    · exact L
    · rw [c0.1, c0.2, ← eP, ← eQ, c1.1, c1.2]
      conv_lhs => rw [V]
      ring_nf
  · -- Step 2
    intro hω
    obtain ⟨-, -, C⟩ := digits_of_matrix hb hω (n := n) (α := α) (by rw [eP, eQ]; exact val)
    obtain ⟨c1, c2⟩ := C (n + 1) le_rfl
    exact ⟨n, by rw [c1, c2, eP, eQ]⟩

/-- Of the two expansions one has the parity that belongs to the side of `u / v`. -/
lemma chosen (hα : Irrational α) (hv : 1 ≤ v) : ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧
    seg b 0 n = u / v ∧ 0 < (-1) ^ n * (α - u / v) := by
  rcases lt_or_gt_of_ne (hα.ne_rational u v) with h | h
  · obtain ⟨n, b, hb, s, e⟩ := expansion u hv (e := -1) (by simp)
    refine ⟨n, b, hb, e, ?_⟩
    rw [show ((-1 : ℝ) ^ n) = -1 by exact_mod_cast s]; linarith
  · obtain ⟨n, b, hb, s, e⟩ := expansion u hv (e := 1) (by simp)
    refine ⟨n, b, hb, e, ?_⟩
    rw [show ((-1 : ℝ) ^ n) = 1 by exact_mod_cast s]; linarith

/-- Step 4, which is part (b). -/
theorem half_square (hα : Irrational α) (hv : 1 ≤ v) (co : IsCoprime u v)
    (h : |α - u / v| < 1 / (2 * v ^ 2)) : IsConvergent α u v := by
  obtain ⟨n, b, hb, e, sgn⟩ := chosen (u := u) hα hv
  refine (criterion hα hv co hb e sgn).mpr (h.trans_le ?_)
  have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have q0 : (0 : ℝ) ≤ Q b n := by exact_mod_cast (Q_mono hb n).1
  have q1 : (Q b n : ℝ) ≤ v := by
    exact_mod_cast (first_column hb hv co e).2 ▸ (Q_mono hb n).2
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- `nt.good-fractions.exact-criterion`. For an irrational `α` and `u / v` in lowest terms: there is
exactly one expansion `[b₀; b₁, …, bₙ]` of `u / v` with even `n` if `u / v < α` and odd `n` if
`u / v > α`. With the denominator `v'` of `[b₀; …, b_{n-1}]`, and `v' = 0` if `n = 0`, part (a) holds.
The last statement is part (b). -/
theorem exact_criterion (hα : Irrational α) (hv : 1 ≤ v) (co : IsCoprime u v) :
    (∃ (n : ℕ) (b : ℕ → ℤ) (v' : ℤ), ((∀ k, 1 ≤ b (k + 1)) ∧ seg b 0 n = u / v ∧
        ((u / v : ℝ) < α → Even n) ∧ (α < u / v → Odd n)) ∧ Before b n v' ∧
      ∀ (m : ℕ) (c : ℕ → ℤ), (∀ k, 1 ≤ c (k + 1)) → seg c 0 m = u / v →
        ((u / v : ℝ) < α → Even m) → (α < u / v → Odd m) → m = n ∧ ∀ k ≤ n, c k = b k) ∧
    (∀ (n : ℕ) (b : ℕ → ℤ) (v' : ℤ), (∀ k, 1 ≤ b (k + 1)) → seg b 0 n = u / v →
      ((u / v : ℝ) < α → Even n) → (α < u / v → Odd n) → Before b n v' →
        (IsConvergent α u v ↔ |α - u / v| < 1 / (v * (v + v')))) ∧
    (|α - u / v| < 1 / (2 * v ^ 2) → IsConvergent α u v) := by
  have ne := hα.ne_rational u v
  have sg {n : ℕ} (h1 : (u / v : ℝ) < α → Even n) (h2 : α < u / v → Odd n) :
      0 < (-1) ^ n * (α - u / v) := by
    rcases lt_or_gt_of_ne ne with h | h
    · rw [(h2 h).neg_one_pow]; linarith
    · rw [(h1 h).neg_one_pow]; linarith
  refine ⟨?_, fun n b v' hb e h1 h2 hv' => ?_, half_square hα hv co⟩
  · obtain ⟨n, b, hb, e, s⟩ := chosen (u := u) hα hv
    have par : ((u / v : ℝ) < α → Even n) ∧ (α < u / v → Odd n) := by
      constructor <;> intro h
      · by_contra g
        rw [(Nat.not_even_iff_odd.mp g).neg_one_pow] at s; linarith
      · by_contra g
        rw [(Nat.not_odd_iff_even.mp g).neg_one_pow] at s; linarith
    refine ⟨n, b, Q b n, ⟨hb, e, par⟩, before_Q hb n, fun m c hc ec g1 g2 => ?_⟩
    have pp : (-1 : ℤ) ^ m = (-1) ^ n := by
      rcases lt_or_gt_of_ne ne with h | h
      · rw [(g2 h).neg_one_pow, (par.2 h).neg_one_pow]
      · rw [(g1 h).neg_one_pow, (par.1 h).neg_one_pow]
    obtain ⟨rfl, same⟩ := expansion_unique hc hb pp hv ec e
    exact ⟨rfl, same⟩
  · rw [hv'.eq hb]
    exact criterion hα hv co hb e (sg h1 h2)

/-- The remark. The bound of (a) lies between `1/(2v²)` and `1/v²`. The fraction `4/3 = [1; 2, 1]` is
no convergent of `√2`: its error is greater than `1/15`, although it is less than `1/9`. -/
theorem remark : (∀ {n : ℕ} {b : ℕ → ℤ}, (∀ k, 1 ≤ b (k + 1)) → 1 ≤ Q b (n + 1) ∧
      (1 / (2 * (Q b (n + 1)) ^ 2) : ℝ) ≤ 1 / (Q b (n + 1) * (Q b (n + 1) + Q b n)) ∧
      (1 / (Q b (n + 1) * (Q b (n + 1) + Q b n)) : ℝ) ≤ 1 / (Q b (n + 1)) ^ 2) ∧
    (value 1 [2, 1] = 4 / 3 ∧ value 1 [2] = 3 / 2) ∧
    (0.0808 < |√2 - 4 / 3| ∧ |√2 - 4 / 3| < 0.0809 ∧ (1 : ℝ) / (3 * (3 + 2)) = 1 / 15 ∧
      (1 / 15 : ℝ) < 0.0808 ∧ (0.0809 : ℝ) < 1 / 9) ∧ ¬ IsConvergent √2 4 3 := by
  have S := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have L : 1.41415 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have U : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have abs : |√2 - 4 / 3| = √2 - 4 / 3 := abs_of_pos (by norm_num at *; linarith)
  have v1 : value 1 [2, 1] = 4 / 3 := by norm_num [value, cf]
  refine ⟨fun {n b} hb => ?_, ⟨v1, by norm_num [value, cf]⟩,
    ⟨by rw [abs]; norm_num at *; linarith, by rw [abs]; norm_num at *; linarith, by norm_num,
      by norm_num, by norm_num⟩, fun h => ?_⟩
  · have h1 := (Q_pos hb n).2
    have v0 : (1 : ℝ) ≤ Q b (n + 1) := by exact_mod_cast h1
    have q0 : (0 : ℝ) ≤ Q b n := by exact_mod_cast (Q_mono hb n).1
    have q1 : (Q b n : ℝ) ≤ Q b (n + 1) := by exact_mod_cast (Q_mono hb n).2
    exact ⟨h1, one_div_le_one_div_of_le (by positivity) (by nlinarith),
      one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩
  · have hb := toSeq_pos (d := 1) (l := [2, 1]) (by simp [Allowed])
    have e : seg (toSeq 1 [2, 1]) 0 2 = ((4 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) := by
      push_cast; exact v1
    have := (criterion irrational_sqrt_two (by norm_num) (by norm_num) hb e
      (by push_cast; norm_num at *; linarith)).mp h
    have q2 : Q (toSeq 1 [2, 1]) 2 = 2 := by norm_num [Q, toSeq]
    rw [q2] at this
    push_cast at this
    rw [abs] at this
    norm_num at *; linarith

end Arche.Lessons.Next.N5GoodFractions.ExactCriterion
