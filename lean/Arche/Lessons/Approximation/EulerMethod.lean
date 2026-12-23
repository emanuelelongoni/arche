import Mathlib

namespace Arche.Lessons.Approximation.EulerMethod

open Set intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma remainder {a b M : ℝ} (ab : a ≤ b) (y v w : ℝ → E)
    (dy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t) (Icc a b) t)
    (cw : ContinuousOn w (Icc a b)) (mw : ∀ t ∈ Icc a b, ‖w t‖ ≤ M) :
    ‖y b - y a - (b-a) • v a‖ ≤ (b-a)^2*M/2 := by
  rw [← uIcc_of_le ab] at dy dv cw
  have cv : ContinuousOn v (uIcc a b) := fun t ht => (dv t ht).continuousWithinAt
  have ft := integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (u := fun _ => (1:ℝ)) (u' := fun _ => (0:ℝ))
    (fun t _ => (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt) dy
    intervalIntegrable_const cv.intervalIntegrable
  simp at ft
  have ib := integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (u := fun t => b-t) (u' := fun _ => (-1:ℝ))
    (fun t _ => by
      have d : HasDerivAt (fun x => b-x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub b
      exact d.hasDerivWithinAt) dv intervalIntegrable_const cw.intervalIntegrable
  simp [ft] at ib
  rw [show y b - y a - (b-a) • v a = ∫ t in a..b, (b-t) • w t by rw [ib]; abel]
  refine (norm_integral_le_integral_norm ab).trans ?_
  have ci : ContinuousOn (fun t => (b-t) • w t) (uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).smul cw
  calc
    _ ≤ ∫ t in a..b, (b-t)*M := integral_mono_on ab ci.norm.intervalIntegrable
      (by exact (by fun_prop : Continuous (fun t : ℝ => (b-t)*M)).intervalIntegrable _ _)
      (fun t ht => by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        exact mul_le_mul_of_nonneg_left (mw t ht) (sub_nonneg.mpr ht.2))
    _ = _ := by
      rw [integral_mul_const, integral_sub (g := fun x : ℝ => x) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _), integral_const, integral_id, smul_eq_mul]
      ring

/-- ana.approx.euler-method.proof. Integral local defect and geometric accumulation. -/
theorem errorBound (a b L M : ℝ) (ab : a ≤ b) (l : 0 < L) (N : ℕ) (hn : 0 < N)
    (f : ℝ → E → E) (y v w : ℝ → E) (z : ℕ → E)
    (lip : ∀ t ∈ Icc a b, ∀ x u, ‖f t x - f t u‖ ≤ L*‖x-u‖)
    (dy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t) (Icc a b) t)
    (cw : ContinuousOn w (Icc a b)) (mw : ∀ t ∈ Icc a b, ‖w t‖ ≤ M)
    (ode : ∀ t ∈ Icc a b, v t = f t (y t)) (init : z 0 = y a)
    (step : ∀ k < N, z (k+1) = z k + ((b-a)/N) • f (a+k*((b-a)/N)) (z k)) :
    let h := (b-a)/N
    ∀ k ≤ N, ‖y (a+k*h) - z k‖ ≤ h*M/(2*L)*(Real.exp (L*(a+k*h-a))-1) := by
  intro h
  let t (i : ℕ) := a+i*h
  let err (i : ℕ) := ‖y (t i) - z i‖
  have hp : 0 ≤ h := div_nonneg (sub_nonneg.mpr ab) (by positivity)
  have mp := (norm_nonneg _).trans (mw a (left_mem_Icc.mpr ab))
  have mesh (i : ℕ) (hi : i ≤ N) : t i ∈ Icc a b := by
    have e : (N:ℝ)*h = b-a := mul_div_cancel₀ _ (by positivity)
    exact ⟨le_add_of_nonneg_right (by positivity), by
      unfold t
      linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ N) hp]⟩
  have localErr (i : ℕ) (hi : i < N) :
      err (i+1) ≤ (1+h*L)*err i+h^2*M/2 := by
    have dt : t (i+1)-t i = h := by simp [t]; ring
    have sub : Icc (t i) (t (i+1)) ⊆ Icc a b :=
      Icc_subset_Icc (mesh i hi.le).1 (mesh _ hi).2
    have r := remainder (show t i ≤ t (i+1) by linarith) y v w
      (fun s hs => (dy s (sub hs)).mono sub) (fun s hs => (dv s (sub hs)).mono sub)
      (cw.mono sub) (fun s hs => mw s (sub hs))
    rw [dt, ode _ (mesh i hi.le)] at r
    let d := f (t i) (y (t i)) - f (t i) (z i)
    have hd : ‖h • d‖ ≤ h*(L*err i) := by
      rw [norm_smul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (lip _ (mesh i hi.le) _ _) hp
    have eq : y (t (i+1)) - z (i+1) = y (t i) - z i + h • d +
        (y (t (i+1)) - y (t i) - h • f (t i) (y (t i))) := by
      rw [step i hi]; unfold d t h; rw [smul_sub]; abel
    unfold err at *
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl hd)) r).trans ?_)
    exact le_of_eq (by ring)
  have geom (k : ℕ) (hk : k ≤ N) :
      err k ≤ h^2*M/2 * ∑ j ∈ Finset.range k, (1+h*L)^j := by
    induction k with
    | zero => simp [err,t,init]
    | succ k ih =>
      apply (localErr k hk).trans
      rw [Finset.sum_range_succ']
      simp only [pow_succ', ← Finset.mul_sum, pow_zero]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega))
        (by positivity : 0 ≤ 1+h*L)) le_rfl).trans (le_of_eq (by ring))
  intro k hk
  apply (geom k hk).trans
  calc
    _ = h*M/(2*L)*((1+h*L)^k-1) := by
      rw [← geom_sum_mul]; field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show L*(a+k*h-a) = k*(h*L) by ring, Real.exp_natCast_mul]
      exact sub_le_sub (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h*L)]) k) le_rfl

end Arche.Lessons.Approximation.EulerMethod
