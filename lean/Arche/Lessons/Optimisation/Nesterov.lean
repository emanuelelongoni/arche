import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.Nesterov
open Arche.Lessons.Optimisation.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {G : E → E} {L m : ℝ}

lemma compareStep (h : COne f G) (hs : Smooth G L) (hc : Conv f)
    (x y u : E) (step : x = y - (1/L) • G y) :
    f x-f u ≤ L*⟪y-x,y-u⟫ - L/2*‖x-y‖^2 := by
  have hl := hs.1
  have b := support h hc y u
  rw [← neg_sub y u, inner_neg_right] at b
  have d := descent h hs y
  rw [← step] at d
  have e : G y = L • (y-x) := by
    rw [step, sub_sub_cancel, smul_smul, mul_one_div, div_self hl.ne', one_smul]
  calc
    _ ≤ ⟪G y,y-u⟫ - 1/(2*L)*‖G y‖^2 := by linarith
    _ = _ := by
      rw [e, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl, norm_sub_rev x y]
      field_simp

omit [FiniteDimensional ℝ E] in
lemma potential (x y p a : E) (t : ℝ) (ht : 1 ≤ t)
    (cmp : ∀ u, f p-f u ≤ L*⟪y-p,y-u⟫ - L/2*‖p-y‖^2) :
    t^2*(f p-f a) + L/2*‖t • p-(t-1) • x-a‖^2 ≤
    (t^2-t)*(f x-f a) + L/2*‖t • y-(t-1) • x-a‖^2 := by
  let w := t • y-(t-1) • x-a
  have combined : t*(f p-f a)-(t-1)*(f x-f a) ≤ L*⟪y-p,w⟫ - L*t/2*‖p-y‖^2 := by
    rw [show w = (t-1) • (y-x)+(y-a) by unfold w; module,
      inner_add_right, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (cmp x) (sub_nonneg.mpr ht), cmp a]
  have pay : t*(L*⟪y-p,w⟫ - L*t/2*‖p-y‖^2) =
      L/2*(‖w‖^2-‖w-t • (y-p)‖^2) := by
    rw [norm_sub_sq_real w, real_inner_smul_right, real_inner_comm w,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t), norm_sub_rev p y]
    ring
  have e := mul_le_mul_of_nonneg_left combined (show 0 ≤ t by linarith)
  rw [pay, show w-t • (y-p) = t • p-(t-1) • x-a by unfold w; module] at e
  change _ ≤ _ + L/2*‖w‖^2
  linarith

/-- ana.optimisation.nesterov.proof, the potential and the growth of its weights. -/
theorem accelerated (h : COne f G) (hs : Smooth G L) (hc : Conv f)
    (a : E) (ha : ∀ u, f a ≤ f u) (x y : ℕ → E) (t : ℕ → ℝ)
    (t0 : t 0 = 1) (ts : ∀ i, t (i+1) = (1+Real.sqrt (1+4*t i^2))/2)
    (y0 : y 0 = x 0) (xs : ∀ i, x (i+1) = y i - (1/L) • G (y i))
    (ys : ∀ i, y (i+1) = x (i+1) + ((t i-1)/t (i+1)) • (x (i+1)-x i))
    (k : ℕ) (hk : 1 ≤ k) :
    f (x k)-f a ≤ 2*L*‖x 0-a‖^2/((k : ℝ)+1)^2 := by
  have recT (i : ℕ) : t (i+1)^2-t (i+1) = t i^2 := by
    rw [ts]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*t i^2 by positivity)]
  have growth (i : ℕ) : t i + 1/2 ≤ t (i+1) := by
    rw [ts]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*t i^2 by positivity),
      Real.sqrt_nonneg (1+4*t i^2)]
  have wt (i : ℕ) : 1+(i : ℝ)/2 ≤ t i := by
    induction i with
    | zero => simp [t0]
    | succ i ih => push_cast; linarith [growth i]
  have one (i : ℕ) : 1 ≤ t i := by linarith [wt i, Nat.cast_nonneg (α := ℝ) i]
  let z := fun i => t i • y i - (t i-1) • x i
  have shift (i : ℕ) : z (i+1) = t i • x (i+1)-(t i-1) • x i := by
    have ne : t (i+1) ≠ 0 := by linarith [one (i+1)]
    dsimp [z]
    rw [ys, smul_add, smul_smul, mul_div_cancel₀ _ ne]
    module
  have bound (i : ℕ) : t i^2*(f (x (i+1))-f a) + L/2*‖z (i+1)-a‖^2 ≤
      L/2*‖x 0-a‖^2 := by
    induction i with
    | zero =>
      rw [shift]
      apply (potential _ _ _ a _ (one 0) (fun u => compareStep h hs hc _ _ u (xs 0))).trans
      simp [t0,y0]
    | succ i ih =>
      rw [shift (i+1)]
      apply (potential _ _ _ a _ (one (i+1)) (fun u => compareStep h hs hc _ _ u (xs (i+1)))).trans
      rw [recT]
      exact ih
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hl := hs.1
  have b := bound i
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (wt i) 2) (sub_nonneg.mpr (ha (x (i+1))))
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith [show 0 ≤ L/2*‖z (i+1)-a‖^2 by positivity]

end
end Arche.Lessons.Optimisation.Nesterov
