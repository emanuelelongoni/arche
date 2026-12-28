import Mathlib

open Set Filter Topology
open scoped ContDiff
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Left

noncomputable section

def up (h : ℝ) (v : ℝ → ℝ) (x : ℝ) := v x / 2 + v (x+h) / 2
def down (h : ℝ) (v : ℝ → ℝ) (x : ℝ) := 3/2*v x - 1/2*v (x-h)
def away (h : ℝ) (v : ℝ → ℝ) (x : ℝ) := 1/2*v x + 1/2*v (x-h)

def Regular (f : ℝ → ℝ) (M : ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ ∀ x, |deriv (deriv f) x| ≤ M

lemma localError {f : ℝ → ℝ} {M : ℝ} (hf : Regular f M) (x h : ℝ) (hh : 0 < h) :
    |up h f x - f (x+h/2)| ≤ M*h^2/4 := by
  let g := fun t => (f (x+t)+f (x+h-t))/2
  have dg (t : ℝ) : HasDerivAt g ((deriv f (x+t)-deriv f (x+h-t))/2) t := by
    simpa [g,Function.comp_def,sub_eq_add_neg] using
      (((hf.1 (x+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)).add
        ((hf.1 (x+h-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub (x+h)))).div_const 2
  have pm := (abs_nonneg _).trans (hf.2.2 0)
  have bd (t : ℝ) (ht : t ∈ Icc 0 (h/2)) : ‖deriv g t‖ ≤ M*h/2 := by
    have e := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf.2.1 x) (fun x _ => (Real.norm_eq_abs _).trans_le (hf.2.2 x))
      (mem_univ (x+h-t)) (mem_univ (x+t))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at e
    rw [(dg t).deriv,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact e.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) pm)
  have a := (convex_Icc 0 (h/2)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (dg t).differentiableAt) bd (right_mem_Icc.mpr (by positivity))
      (left_mem_Icc.mpr (by positivity))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < h/2),
    show g 0 = up h f x by simp [g,up];ring,
    show g (h/2) = f (x+h/2) by unfold g;rw [show x+h-h/2=x+h/2 by ring];ring] at a
  linarith


lemma globalError {f : ℝ → ℝ} {M : ℝ} (hf : Regular f M) (h : ℝ) (hh : 0 < h)
    (n : ℕ) (x : ℝ) : |(up h)^[n] f x - f (x+n*h/2)| ≤ n*(M*h^2/4) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have a := abs_le.mp (ih x)
    have b := abs_le.mp (ih (x+h))
    have c := abs_le.mp (localError hf (x+n*h/2) h hh)
    unfold up at a b c ⊢
    rw [show x+n*h/2+h=x+h+n*h/2 by ring, show x+n*h/2+h/2=x+(n+1)*h/2 by ring] at c
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma fail :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∃ M, Regular f M) ∧
      ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → n*h/2 = 1 →
        |(down h)^[n] f 0 - f 1| = 1 ∧ |(away h)^[n] f 0 - f 1| = 1 := by
  let f : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have sm : ContDiff ℝ 2 (⇑f) := f.contDiff
  have sm' : ContDiff ℝ 1 (deriv (⇑f)) := sm.deriv'
  have cont : Continuous (deriv (deriv (⇑f))) := (ContDiff.deriv' (n := 0) sm').continuous
  obtain ⟨M,hM⟩ := (f.hasCompactSupport.deriv.deriv.isCompact_range cont).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  refine ⟨f, f.contDiff, ⟨M, sm.differentiable (by decide), sm'.differentiable one_ne_zero,
    fun x => ?_⟩, ?_⟩
  · simpa [Real.norm_eq_abs] using hM _ (mem_range_self x)
  intro n _ h hh _
  have van (k : ℕ) (x : ℝ) (hx : x ≤ 0) : (down h)^[k] (⇑f) x = 0 ∧ (away h)^[k] (⇑f) x = 0 := by
    induction k generalizing x with
    | zero =>
      have e : f x = 0 := f.zero_of_le_dist (by
        change 1/2 ≤ dist x 1
        rw [Real.dist_eq]
        exact le_trans (by linarith : 1/2 ≤ -(x-1)) (neg_le_abs _))
      simp [e]
    | succ k ih =>
      obtain ⟨a,b⟩ := ih x hx
      obtain ⟨c,d⟩ := ih (x-h) (by linarith)
      simp [Function.iterate_succ_apply',down,away,a,b,c,d]
  have peak := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  rw [(van n 0 le_rfl).1,(van n 0 le_rfl).2,peak]
  norm_num

lemma good {f : ℝ → ℝ} {M : ℝ} (hf : Regular f M) (d : ℝ) :
    Tendsto (fun h => M*d*h/2) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ h : ℝ, 0 < h → ∀ n : ℕ, n*h/2 = d → ∀ x : ℝ,
      |(up h)^[n] f x - f (x+d)| ≤ M*d*h/2 := by
  constructor
  · have c : Continuous (fun h : ℝ => M*d*h/2) := by fun_prop
    simpa using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  intro h hh n e x
  rw [← e]
  convert globalError hf h hh n x using 1
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Left
