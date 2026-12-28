import Mathlib.Analysis.Complex.ExponentialBounds
import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.Derivatives.Flat
import Arche.Lessons.SecondProofs.AbsolutelyMonotone

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.deriv.taylor.wandering-centre`, stated in the section
"When the polynomials never arrive", in the last pause of "Signs are enough" and in part 2 of the
problem "Peak, valley or neither?".
-/

namespace Arche.Developments.WanderingCentre.Claim6

open Filter Topology Real
open scoped ContDiff

/-- The flat function `e^(-1/x²)`, with the value 0 at 0. -/
noncomputable def f (x : ℝ) : ℝ := if x = 0 then 0 else exp (-(1 / x ^ 2))

/-- The certificate of the atom `ana.deriv.false-taylor` is about the same function. -/
lemma f_eq : f = Arche.Lessons.Derivatives.Flat.flat := rfl

lemma smooth (n : ℕ) : Differentiable ℝ (iteratedDeriv n f) ∧ iteratedDeriv n f 0 = 0 := by
  rw [f_eq]
  exact Arche.Lessons.Derivatives.Flat.witness.1 n

lemma positive {x : ℝ} (hx : x ≠ 0) : 0 < f x := by simp [f, hx, exp_pos]

/-- `e^y` grows faster than every power of `y`; take `y = 1/x²`. -/
lemma powers (k : ℕ) : Tendsto (fun x => f x / x ^ k) (𝓝[≠] 0) (𝓝 0) := by
  have y : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) (𝓝[≠] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : x ≠ 0 := hx
      exact Set.mem_Ioi.mpr (by positivity)
  have a := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp y
  have b : Tendsto (fun x : ℝ => x ^ k) (𝓝[≠] 0) (𝓝 (0 ^ k)) :=
    ((continuous_pow k).tendsto 0).mono_left nhdsWithin_le_nhds
  have c := b.mul a
  rw [mul_zero] at c
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := hx
  simp only [Function.comp, f, this, ite_false, one_div]
  field_simp
  rw [div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  exact mul_one_div_cancel (pow_ne_zero _ this)

/-- A function is kept on the right of 0 and replaced by 0 elsewhere. -/
noncomputable def cut (h : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then h x else 0

/-- If the value and the slope at 0 are 0, the two halves fit together. -/
lemma cut_slope {h h' : ℝ → ℝ} (d : ∀ x, HasDerivAt h (h' x) x) (h0 : h 0 = 0) (h0' : h' 0 = 0)
    (x : ℝ) : HasDerivAt (cut h) (cut h' x) x := by
  rcases lt_trichotomy x 0 with l | rfl | r
  · rw [show cut h' x = 0 by simp [cut, l.le]]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds l] with y hy
    simp [cut, (Set.mem_Iio.mp hy).le]
  · have e := hasDerivAt_iff_isLittleO.mp (d 0)
    rw [show cut h' 0 = 0 by simp [cut], hasDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO e
    by_cases hy : 0 < y <;> simp [cut, hy, h0, h0']
  · rw [show cut h' x = h' x by simp [cut, r]]
    refine (d x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds r] with y hy
    simp [cut, Set.mem_Ioi.mp hy]

lemma cut_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (cut (iteratedDeriv n f)) (cut (iteratedDeriv (n + 1) f) x) x :=
  cut_slope (fun y => by
    simpa only [iteratedDeriv_succ] using ((smooth n).1 y).hasDerivAt) (smooth n).2
    (smooth (n + 1)).2 x

/-- The derivatives of the glued function are the glued derivatives. -/
lemma cut_iterated (n : ℕ) : iteratedDeriv n (cut f) = cut (iteratedDeriv n f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (cut_deriv n x).deriv

/-- The glued function has derivatives of all orders. -/
lemma cut_smooth : ContDiff ℝ ∞ (cut f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun n _ => ?_
  rw [cut_iterated]
  exact fun x => (cut_deriv n x).differentiableAt

lemma cut_eq : cut f = fun x : ℝ => if 0 < x then exp (-(1 / x ^ 2)) else 0 := by
  funext x
  by_cases h : 0 < x
  · simp [cut, f, h, h.ne']
  · simp [cut, h]

/-- The argument of the pause: if no derivative of `f` were negative between 0 and `b`, then with 0
in the place of `f` on the left the signs would be enough between `-b` and `b`. -/
lemma some_negative {b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, ∃ x ∈ Set.Ioo 0 b, iteratedDeriv n f x < 0 := by
  by_contra! none
  have mono : Arche.Lessons.SecondProofs.AbsolutelyMonotone.AbsMono (cut f) (-b) b := by
    refine ⟨cut_smooth.contDiffOn, fun n x hx => ?_⟩
    · rw [cut_iterated, cut]
      split_ifs with h
      · exact none n x ⟨h, hx.2⟩
      · exact le_rfl
  have sum := (Arche.Lessons.SecondProofs.AbsolutelyMonotone.bernstein.1 (cut f) (-b) b
    (by linarith) mono).1 0 ⟨by linarith, hb⟩ (b / 2) ⟨by linarith, by linarith⟩
    (by rw [sub_zero, sub_zero, abs_of_pos (by linarith)]; linarith)
  have zero (n : ℕ) : iteratedDeriv n (cut f) 0 = 0 := by simp [cut_iterated, cut]
  simp only [zero, zero_div, zero_mul] at sum
  have := sum.unique hasSum_zero
  rw [cut, ite_eq_left (by linarith)] at this
  exact (positive (by linarith)).ne' this

/-- The claim `m6`. -/
theorem certificate :
    -- `f` has derivatives of all orders on the whole line, and all are 0 at 0
    (ContDiff ℝ ∞ f ∧ ∀ n : ℕ, iteratedDeriv n f 0 = 0) ∧
    -- so all Taylor polynomials at 0 are 0
    (∀ (n : ℕ) (x : ℝ), taylorPoly f n 0 x = 0) ∧
    -- `f` goes to 0 faster than every power of `x`
    (∀ k : ℕ, Tendsto (fun x => f x / x ^ k) (𝓝[≠] 0) (𝓝 0)) ∧
    -- and it is positive outside of 0
    (∀ x, x ≠ 0 → 0 < f x) ∧
    -- `f(0.1) = e^(-100)` lies between `10^(-44)` and `10^(-43)`: exactly 43 zeros after the point
    (f 0.1 = exp (-100) ∧ 1 / 10 ^ 44 < exp (-100) ∧ exp (-100) < 1 / 10 ^ 43) ∧
    -- on every interval from 0 to the right some derivative is negative somewhere
    (∀ b > 0, ∃ n : ℕ, ∃ x ∈ Set.Ioo 0 b, iteratedDeriv n f x < 0) ∧
    -- `e^(-1/x²)` to the right of 0 and 0 elsewhere: derivatives of all orders, all 0 at 0
    (ContDiff ℝ ∞ (fun x : ℝ => if 0 < x then exp (-(1 / x ^ 2)) else 0) ∧
      ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => if 0 < x then exp (-(1 / x ^ 2)) else 0) 0 = 0) ∧
    -- `f` and `-f` have the same derivatives at 0, all 0; but at 0 the one has a strict valley and
    -- the other a strict peak
    (ContDiff ℝ ∞ (fun x => -f x) ∧
      (∀ n : ℕ, iteratedDeriv n (fun x => -f x) 0 = 0 ∧
        iteratedDeriv n (fun x => -f x) 0 = iteratedDeriv n f 0) ∧
      (∀ x, x ≠ 0 → f 0 < f x) ∧ ∀ x, x ≠ 0 → -f x < -f 0) := by
  have f0 : f 0 = 0 := by simp [f]
  have sm : ContDiff ℝ ∞ f := contDiff_of_differentiable_iteratedDeriv fun n _ => (smooth n).1
  have neg (n : ℕ) : iteratedDeriv n (fun x => -f x) 0 = 0 := by
    rw [iteratedDeriv_fun_neg, (smooth n).2, neg_zero]
  have e : exp 100 = (exp 1 ^ 10) ^ 10 := by rw [← pow_mul]; rw [← exp_natCast_mul]; norm_num
  refine ⟨⟨sm, fun n => (smooth n).2⟩,
    fun n x => by simp [taylorPoly, (smooth _).2], powers, fun x hx => positive hx,
    ⟨by norm_num [f], ?_, ?_⟩, fun b hb => some_negative hb,
    cut_eq ▸ ⟨cut_smooth, fun n => by simp [cut_iterated, cut]⟩,
    sm.neg, fun n => ⟨neg n, (neg n).trans (smooth n).2.symm⟩,
    fun x hx => f0.trans_lt (positive hx),
    fun x hx => neg_lt_neg (f0.trans_lt (positive hx))⟩
  · rw [exp_neg, ← one_div, e]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have ten : exp 1 ^ 10 < 22027 :=
      (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)).trans (by norm_num)
    exact (pow_lt_pow_left₀ ten (by positivity) (by norm_num)).trans (by norm_num)
  · rw [exp_neg, ← one_div, e]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have ten : 22026 < exp 1 ^ 10 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num))
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ ten (by norm_num) (by norm_num))

end Arche.Developments.WanderingCentre.Claim6
