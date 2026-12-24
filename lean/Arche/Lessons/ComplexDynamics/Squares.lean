import Arche.Lessons.ComplexDynamics.FatouJulia

/-! The filled Julia sets of `z ^ 2` and `z ^ 2 - 2`: a disc and a segment. -/

open Set Metric Filter Topology Polynomial ComplexConjugate
open Arche.Lessons.ComplexDynamics.FatouJulia
namespace Arche.Lessons.ComplexDynamics.Squares

/-- The powers with exponents `2 ^ n` of a number of absolute value above `1` are unbounded. -/
lemma unbounded {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ n : ℕ, M < r^2^n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hr
  exact ⟨n, hn.trans_le (pow_le_pow_right₀ hr.le Nat.lt_two_pow_self.le)⟩

/-! ### Part (a) -/

lemma iter_sq (n : ℕ) (z : ℂ) : iter (X^2 : ℂ[X]) n z = z^2^n := by
  induction n with
  | zero => simp
  | succ n h => rw [iter_succ, h, eval_pow, eval_X, ← pow_mul, pow_succ]

lemma filled_sq : filled (X^2 : ℂ[X]) = closedBall 0 1 := by
  ext z
  rw [mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨M, hM⟩
    by_contra! h
    obtain ⟨n, hn⟩ := unbounded h M
    have := hM n
    rw [iter_sq, norm_pow] at this
    linarith
  · intro h
    exact ⟨1, fun n => by rw [iter_sq, norm_pow]; exact pow_le_one₀ (norm_nonneg _) h⟩

/-! ### Part (b) -/

noncomputable def Q : ℂ[X] := X^2 - C 2

lemma eval_Q (z : ℂ) : Q.eval z = z^2-2 := by simp [Q]

lemma step {w : ℂ} (hw : w ≠ 0) : Q.eval (w + 1/w) = w^2 + 1/w^2 := by
  rw [eval_Q]
  field_simp
  ring

lemma iter_Q {w : ℂ} (hw : w ≠ 0) (n : ℕ) : iter Q n (w + 1/w) = w^2^n + 1/w^2^n := by
  induction n with
  | zero => simp
  | succ n h => rw [iter_succ, h, step (pow_ne_zero _ hw), ← pow_mul, pow_succ]

lemma segment_sub : (Complex.ofReal '' Icc (-2) 2) ⊆ filled Q := by
  have real (n : ℕ) : ∀ x ∈ Icc (-2:ℝ) 2, ∃ y ∈ Icc (-2:ℝ) 2, iter Q n x = y := by
    induction n with
    | zero => exact fun x hx => ⟨x, hx, rfl⟩
    | succ n h =>
      intro x hx
      obtain ⟨y, hy, e⟩ := h x hx
      refine ⟨y^2-2, ⟨by nlinarith, by nlinarith [hy.1, hy.2]⟩, ?_⟩
      rw [iter_succ, e, eval_Q]
      push_cast
      rfl
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨2, fun n => ?_⟩
  obtain ⟨y, hy, e⟩ := real n x hx
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact hy

-- Two solutions of `w + 1/w = z` with the product `1`.
lemma solutions (z : ℂ) : ∃ w v : ℂ, w*v = 1 ∧ w+v = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (n := 2) (by norm_num)
  exact ⟨(z+s)/2, (z-s)/2, by linear_combination -hs/4, by ring⟩

lemma large {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc (-2) 2) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ w + 1/w = z := by
  obtain ⟨w, v, p, s⟩ := solutions z
  have hn : ‖w‖*‖v‖ = 1 := by rw [← norm_mul, p, norm_one]
  have hw : w ≠ 0 := left_ne_zero_of_mul_eq_one p
  have hv : v ≠ 0 := right_ne_zero_of_mul_eq_one p
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · refine ⟨v, ?_, by
      rw [← s, eq_inv_of_mul_eq_one_left p, one_div, add_comm]⟩
    by_contra! k
    nlinarith [norm_nonneg w, norm_nonneg v]
  · exfalso
    have vc : v = conj w := by
      have : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
      exact mul_left_cancel₀ hw (p.trans this.symm)
    have b := abs_le.mp ((Complex.abs_re_le_norm w).trans h.le)
    exact hz ⟨2*w.re, ⟨by linarith [b.1], by linarith [b.2]⟩, by
      rw [← s, vc, Complex.add_conj]⟩
  · exact ⟨w, h, by rw [← s, eq_inv_of_mul_eq_one_right p, one_div]⟩

lemma filled_Q : filled Q = Complex.ofReal '' Icc (-2) 2 := by
  refine Subset.antisymm (fun z => ?_) segment_sub
  rintro ⟨M, hM⟩
  by_contra hz
  obtain ⟨w, hw, rfl⟩ := large hz
  obtain ⟨n, hn⟩ := unbounded hw (M+1)
  have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have small : ‖1/w^2^n‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_pow]
    exact div_le_one_of_le₀ (one_le_pow₀ hw.le) (by positivity)
  have b := hM n
  rw [iter_Q h0] at b
  have := norm_sub_le (w^2^n + 1/w^2^n) (1/w^2^n)
  rw [add_sub_cancel_right, norm_pow] at this
  linarith

-- A segment has no interior points in the plane.
lemma thin : interior (Complex.ofReal '' Icc (-2) 2) = ∅ := by
  by_contra! h
  obtain ⟨z, hz⟩ := h
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨x, -, hx⟩ := interior_subset hz
  obtain ⟨y, -, hy⟩ := interior_subset (hs (show z + (r/2:ℝ)*Complex.I ∈ ball z r by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith))
  have := congrArg Complex.im hy
  rw [← hx] at this
  simp at this
  linarith

/-- ana.complex-dynamics.eg-squares. (a) For `z ^ 2` the iterates are `z ^ (2 ^ n)`, the filled
Julia set is the closed unit disc and the Julia set the unit circle. (b) For `z ^ 2 - 2` the
iterates of `w + 1/w` are `w ^ (2 ^ n) + w ^ (-2 ^ n)`, each `z` outside `[-2, 2]` is `w + 1/w` for
some `|w| > 1`, its orbit tends to infinity, and both sets are the segment `[-2, 2]`. -/
theorem squares :
    ((∀ n z, iter (X^2 : ℂ[X]) n z = z^2^n) ∧
      filled (X^2 : ℂ[X]) = closedBall 0 1 ∧ julia (X^2 : ℂ[X]) = sphere 0 1) ∧
    ((∀ z, Q.eval z = z^2-2) ∧
      (∀ w : ℂ, w ≠ 0 → ∀ n, iter Q n (w + 1/w) = w^2^n + 1/w^2^n) ∧
      (∀ z ∉ Complex.ofReal '' Icc (-2) 2, (∃ w : ℂ, 1 < ‖w‖ ∧ w + 1/w = z) ∧
        Tendsto (fun n => ‖iter Q n z‖) atTop atTop) ∧
      filled Q = Complex.ofReal '' Icc (-2) 2 ∧ julia Q = Complex.ofReal '' Icc (-2) 2) := by
  refine ⟨⟨iter_sq, filled_sq, ?_⟩, eval_Q, fun w hw => iter_Q hw,
    fun z hz => ⟨large hz, ?_⟩, filled_Q, ?_⟩
  · rw [julia, filled_sq, frontier_closedBall _ one_ne_zero]
  · obtain ⟨w, hw, rfl⟩ := large hz
    have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have t : Tendsto (fun n : ℕ => ‖w‖^2^n - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop_atTop_of_one_lt hw).comp
        (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num)))
    refine tendsto_atTop_mono (fun n => ?_) t
    have small : ‖1/w^2^n‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hw.le) (by positivity)
    have := norm_sub_le (w^2^n + 1/w^2^n) (1/w^2^n)
    rw [add_sub_cancel_right, norm_pow] at this
    rw [iter_Q h0]
    linarith
  · have closed : IsClosed (Complex.ofReal '' Icc (-2) 2) :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    rw [julia, filled_Q, closed.frontier_eq, thin, sdiff_empty]

end Arche.Lessons.ComplexDynamics.Squares
