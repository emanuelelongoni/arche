import Arche.Lessons.ContinuedFractions.Comparison
import Arche.Lessons.ContinuedFractions.Error

/-! Auxiliary lemmas for the theorems on the constants: the pairs `(p, q)` with
`|α - p/q| < 1/(c q²)`, infinitely many of them from infinitely many good convergents, and
finitely many for a quadratic irrational number and a large constant. -/

namespace Arche.Lessons.ContinuedFractions.Pairs
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Comparison
open Arche.Lessons.ContinuedFractions.Error
open Filter
noncomputable section

/-- The pairs of integers `p` and `q ≥ 1` with `|α - p/q| < 1/(c q²)`. -/
def pairs (x c : ℝ) : Set (ℤ × ℤ) :=
  {z | 1 ≤ z.2 ∧ |x - (z.1:ℝ)/z.2| < 1/(c * (z.2:ℝ)^2)}

/-- The fractions, as rational numbers in lowest terms, with the same property. -/
def fractions (x c : ℝ) : Set ℚ := {r | |x - r| < 1/(c * (r.den:ℝ)^2)}

/-- Infinitely many fractions give infinitely many pairs. -/
lemma pairs_infinite {x c : ℝ} (H : (fractions x c).Infinite) : (pairs x c).Infinite := by
  have inj : Set.InjOn (fun r : ℚ => (r.num, (r.den:ℤ))) (fractions x c) := by
    intro r _ s _ e
    simp only [Prod.mk.injEq, Nat.cast_inj] at e
    exact Rat.ext e.1 e.2
  refine (H.image inj).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨by have := r.den_pos; show (1:ℤ) ≤ r.den; omega, ?_⟩
  have : ((r.num:ℤ):ℝ) / ((r.den:ℤ):ℝ) = r := by exact_mod_cast Rat.num_div_den r
  show |x - ((r.num:ℤ):ℝ) / ((r.den:ℤ):ℝ)| < 1/(c * (((r.den:ℕ):ℤ):ℝ)^2)
  rw [this, Int.cast_natCast]
  exact hr

/-- Good convergents for infinitely many `k` are infinitely many fractions, because their
denominators are different. -/
lemma fractions_infinite {x : ℝ} (h : Irrational x) {c : ℝ}
    (H : ∀ N, ∃ k, N ≤ k ∧ |x - (p x (k+1):ℝ)/q x (k+1)| < 1/(c * (q x (k+1):ℝ)^2)) :
    (fractions x c).Infinite := by
  have dens : ∀ k, ((((p x (k+1):ℚ)/q x (k+1)).den : ℕ):ℤ) = q x (k+1) := fun k => by
    have co := (convergents h k).2.1
    exact Rat.den_div_eq_of_coprime (pos h k).2 (Int.isCoprime_iff_nat_coprime.mp co)
  intro fin
  obtain ⟨B, hB⟩ := (fin.image fun r : ℚ => r.den).bddAbove
  obtain ⟨k, hk, good⟩ := H (B+1)
  have mem : ((p x (k+1):ℚ)/q x (k+1)) ∈ fractions x c := by
    have d : ((((p x (k+1):ℚ)/q x (k+1)).den : ℕ):ℝ) = q x (k+1) := by exact_mod_cast dens k
    change |x - (((p x (k+1):ℚ)/q x (k+1) : ℚ):ℝ)| <
      1/(c * ((((p x (k+1):ℚ)/q x (k+1)).den : ℕ):ℝ)^2)
    rw [d]; push_cast; exact good
  have b := hB (Set.mem_image_of_mem _ mem)
  have g := le_q h k
  have d := dens k
  have b' : ((p x (k+1):ℚ)/q x (k+1)).den ≤ B := b
  omega

/-- The formula for the error: the convergent is good for `c` exactly if `c < α_{k+1} + β_k`. -/
lemma good_iff {x : ℝ} (h : Irrational x) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    |x - (p x (k+1):ℝ)/q x (k+1)| < 1/(c * (q x (k+1):ℝ)^2) ↔ c < t x (k+1) + beta x k := by
  have Q := pow_pos (Error.q_pos h k) 2
  have L : 0 < t x (k+1) + beta x k := by linarith [large h k, beta_nonneg h k]
  rw [(Error.error h).1 k, one_div_lt_one_div (mul_pos L Q) (mul_pos hc Q), mul_lt_mul_iff_left₀ Q]

/-- `α_k = a_k + 1/α_{k+1}`. -/
lemma t_step (x : ℝ) (k : ℕ) : t x k = a x k + 1 / t x (k+1) := by
  have : t x (k+1) = 1 / (t x k - a x k) := rfl
  rw [this, one_div_one_div]; ring

/-- The partial quotients of `α_m` are those of `α` from the number `m` on. -/
lemma digit_tail (x : ℝ) (m n : ℕ) : a (t x m) n = a x (m+n) := by
  have T : ∀ n, t (t x m) n = t x (m+n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [t, ih, ← add_assoc, t]
  rw [a, a, T]

/-- The numbers `β_k` are rational. -/
lemma beta_ne {x y : ℝ} (hy : Irrational y) (k : ℕ) : beta x k ≠ y := fun E =>
  hy ⟨(q x k : ℚ)/q x (k+1), by push_cast; exact E⟩

/-- A nonzero integer excludes better approximations: let `y` be an irrational root of
`X² - A X - B` and let `s > 0` be the difference of `y` and the other root `A - y`. For `c > s`
only finitely many pairs belong to `y` and `c`. -/
lemma finite_pairs {y s c : ℝ} (hy : Irrational y) (A B : ℤ) (root : y^2 = A * y + B)
    (diff : 2 * y - A = s) (hs : 0 < s) (hc : s < c) : (pairs y c).Finite := by
  have c0 : 0 < c := hs.trans hc
  have gap : 0 < 1 - s/c := by rw [sub_pos, div_lt_one c0]; exact hc
  set M : ℤ := ⌈1/c^2 / (1 - s/c)⌉
  set K : ℤ := ⌈(M:ℝ) * |y| + 1/c⌉
  apply ((Set.finite_Icc (-K) K).prod (Set.finite_Icc 1 M)).subset
  rintro ⟨u, v⟩ ⟨hv, e⟩
  change 1 ≤ v at hv
  change |y - (u:ℝ)/v| < 1/(c * (v:ℝ)^2) at e
  have V1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have V : (0:ℝ) < v := by linarith
  have v0 : v ≠ 0 := by omega
  -- write `u = v y + θ/v` with `|θ| < 1/c`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (u:ℝ) = v * y + θ/v := ⟨v * (u - v * y), by field_simp; ring⟩
  have small : |θ| < 1/c := by
    have E : y - (u:ℝ)/v = -(θ/(v:ℝ)^2) := by rw [hθ]; field_simp; ring
    rw [E, abs_neg, abs_div, abs_of_pos (pow_pos V 2), div_lt_iff₀ (pow_pos V 2)] at e
    refine e.trans_eq ?_
    field_simp
  have small' : |θ/v| < 1/c := by
    rw [abs_div, abs_of_pos V]
    exact (div_le_self (abs_nonneg _) V1).trans_lt small
  -- the integer is not zero, because both roots are irrational
  have form : ((u^2 - A*u*v - B*v^2 : ℤ):ℝ) = (θ/v) * (v*s + θ/v) := by
    have F : ((u^2 - A*u*v - B*v^2 : ℤ):ℝ) = (u - v*y) * (u - v*y + v*s) := by
      push_cast
      rw [← diff]
      linear_combination (v:ℝ)^2 * root
    rw [F, hθ]; ring
  have nonzero : u^2 - A*u*v - B*v^2 ≠ 0 := by
    intro z
    have F : ((u:ℝ) - v*y) * (u - v*(A - y)) = 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) z
      push_cast at this
      linear_combination this - (v:ℝ)^2 * root
    rcases mul_eq_zero.mp F with w | w
    · exact (hy.intCast_mul v0).ne_int u (by linarith)
    · exact ((hy.intCast_sub A).intCast_mul v0).ne_int u (by linarith)
  have one : (1:ℝ) ≤ |((u^2 - A*u*v - B*v^2 : ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs nonzero
  have est : 1 ≤ s/c + 1/c^2/(v:ℝ)^2 := by
    rw [form, abs_mul] at one
    have t1 : |θ/v| = |θ|/v := by rw [abs_div, abs_of_pos V]
    have t2 : |v*s + θ/v| ≤ v*s + |θ|/v := by
      rw [← t1, ← abs_of_pos (mul_pos V hs)]
      exact (abs_add_le _ _).trans_eq (by rw [abs_abs])
    calc 1 ≤ |θ/v| * |v*s + θ/v| := one
      _ ≤ |θ|/v * (v*s + |θ|/v) := by rw [t1]; exact mul_le_mul_of_nonneg_left t2 (by positivity)
      _ = |θ| * s + |θ| ^ 2/(v:ℝ)^2 := by field_simp
      _ ≤ (1/c)*s + (1/c)^2/(v:ℝ)^2 := by gcongr
      _ = s/c + 1/c^2/(v:ℝ)^2 := by ring
  -- this bounds `v`
  have vM : v ≤ M := by
    have : (v:ℝ) ≤ 1/c^2 / (1 - s/c) := by
      rw [le_div_iff₀ gap]
      have a := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr est) (pow_pos V 2).le
      rw [div_mul_cancel₀ _ (pow_pos V 2).ne'] at a
      nlinarith [mul_nonneg gap.le (mul_nonneg V.le (sub_nonneg.mpr V1))]
    exact_mod_cast this.trans (Int.le_ceil _)
  -- and for each `v` there are only finitely many `u`
  have uK : |u| ≤ K := by
    have : |(u:ℝ)| ≤ M * |y| + 1/c := by
      rw [hθ]
      refine (abs_add_le _ _).trans (add_le_add ?_ small'.le)
      rw [abs_mul, abs_of_pos V]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast vM) (abs_nonneg _)
    exact_mod_cast this.trans (Int.le_ceil _)
  exact ⟨abs_le.mp uK, hv, vM⟩

end
end Arche.Lessons.ContinuedFractions.Pairs
