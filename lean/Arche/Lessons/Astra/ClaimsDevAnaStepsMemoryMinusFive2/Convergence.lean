import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Counter

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Convergence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Shared

lemma localError {T η δ : ℝ} (f : ℝ → E → E) (y : ℝ → E)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (osc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist u v < δ → dist (f u (y u)) (f v (y v)) < η)
    (u v w : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ T)
    (short : w-u < δ) :
    ‖y w - (y u + (w-u) • f v (y v))‖ ≤ η*(w-u) := by
  let F := fun t => y t - t • f v (y v)
  have sub : Icc u w ⊆ Icc 0 T := Icc_subset_Icc hu hw
  have der (t : ℝ) (ht : t ∈ Icc u w) :
      HasDerivWithinAt F (f t (y t) - f v (y v)) (Icc u w) t := by
    simpa [F] using! ((hy t (sub ht)).mono sub).sub
      (((hasDerivAt_id' t).smul_const (f v (y v))).hasDerivWithinAt)
  have bnd (t : ℝ) (ht : t ∈ Icc u w) : ‖f t (y t) - f v (y v)‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (osc _ (sub ht) _ (sub ⟨huv,hvw⟩) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1,ht.2])).le
  have uw := huv.trans hvw
  have h := (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le der bnd
    (left_mem_Icc.mpr uw) (right_mem_Icc.mpr uw)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr uw)] at h
  convert h using 2
  unfold F
  rw [sub_smul]
  abel

lemma advance {T L η δ h : ℝ} (f : ℝ → E → E) (y : ℝ → E)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (osc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist u v < δ → dist (f u (y u)) (f v (y v)) < η)
    (lip : ∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L*‖x-w‖)
    (hl : 0 ≤ L) (hp : 0 < η) (hh : 0 < h) (hd : 2*h < δ)
    (u v w : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hw : w ≤ T)
    (step : w = v+h) (width : w-u ≤ 2*h) (x z : E)
    (ex : ‖x-y u‖ ≤ η * Real.exp (2*(L+1)*v))
    (ez : ‖z-y v‖ ≤ η * Real.exp (2*(L+1)*v)) :
    ‖x + (w-u) • f v z - y w‖ ≤ η * Real.exp (2*(L+1)*w) := by
  let M := η * Real.exp (2*(L+1)*v)
  have hv : 0 ≤ v := hu.trans huv
  have hm : η ≤ M := le_mul_of_one_le_right hp.le (Real.one_le_exp (by positivity))
  have hm0 : 0 ≤ M := hp.le.trans hm
  have hwu : 0 ≤ w-u := by linarith
  have loc := localError f y hy osc u v w hu huv (by linarith) hw (width.trans_lt hd)
  rw [norm_sub_rev] at loc
  have hf := (lip v ⟨hv,by linarith⟩ z (y v)).trans (mul_le_mul_of_nonneg_left ez hl)
  calc
    _ ≤ ‖x-y u‖ + ‖(w-u) • (f v z - f v (y v))‖ +
        ‖y u + (w-u) • f v (y v) - y w‖ := by
      rw [show x + (w-u) • f v z - y w = (x-y u) + (w-u) • (f v z - f v (y v)) +
          (y u + (w-u) • f v (y v) - y w) by rw [smul_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ M + 2*h*(L*M) + M*(2*h) := by
      rw [norm_smul,Real.norm_of_nonneg hwu]
      exact add_le_add (add_le_add ex (mul_le_mul width hf (norm_nonneg _) (by positivity)))
        (loc.trans (mul_le_mul hm width hwu hm0))
    _ = M*(2*(L+1)*h+1) := by ring
    _ ≤ M*Real.exp (2*(L+1)*h) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm0
    _ = _ := by unfold M; rw [step, mul_add _ v h, Real.exp_add, mul_assoc]

lemma good (a b c : ℝ) (rule : (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=0 ∧ c=1)) :
    Converges a b c 0 := by
  intro V _ _ _ T L ht hl f y hf lip hy z step start ε he
  let η := ε / (2 * Real.exp (2*(L+1)*T))
  have hp : 0 < η := by unfold η; positivity
  have cy : ContinuousOn y (Icc 0 T) := fun t h => (hy t h).continuousWithinAt
  have cf : ContinuousOn (fun t => f t (y t)) (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk cy) (fun _ hx => ⟨hx,mem_univ _⟩)
  obtain ⟨δ,hd,osc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) η hp
  have small : Tendsto (fun n : ℕ => 2 * (T / (n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  filter_upwards [small.eventually (gt_mem_nhds hd),start η hp,eventually_gt_atTop 0]
    with n hn init hn0
  let h := T / (n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let t (i : ℕ) := (i:ℝ)*h
  have time (k : ℕ) (hk : k ≤ n) : t k ≤ T := by
    have eq : t n = T := by unfold t h; field_simp
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans eq.le
  let B (r : ℝ) := η * Real.exp (2*(L+1)*r)
  have bm : Monotone B := by intro x y le; unfold B; gcongr
  have base (k : ℕ) (hk : k ≤ 1) : ‖z n k - y (t k)‖ ≤ B (t k) :=
    (init k hk).le.trans (le_mul_of_one_le_right hp.le (Real.one_le_exp (by unfold t; positivity)))
  have bound (k : ℕ) (hk : k ≤ n) : ‖z n k - y (t k)‖ ≤ B (t k) := by
    induction k using Nat.twoStepInduction with
    | zero => exact base _ (by decide)
    | one => exact base _ le_rfl
    | more k ih ih' =>
      have e := ih' (by omega)
      have tv : t (k+2) = t (k+1)+h := by unfold t; push_cast; ring
      have tu : t (k+1) = t k+h := by unfold t; push_cast; ring
      have aux := fun (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ t (k+1)) (hw : t (k+2)-u ≤ 2*h)
          (x : V) (hx : ‖x-y u‖ ≤ B (t (k+1))) =>
        advance f y hy (fun _ h₁ _ h₂ => osc _ h₁ _ h₂) lip hl hp hh hn
          u (t (k+1)) (t (k+2)) hu hv (time _ hk) tv hw x (z n (k+1)) hx e
      rw [step n k hk]
      rcases rule with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · have hv : t k ≤ t (k+1) := by linarith
        have g := aux (t k) (by unfold t; positivity) hv (by linarith) (z n k)
          ((ih (by omega)).trans (bm hv))
        rw [show t (k+2)-t k = h*2 by linarith, ← smul_smul] at g
        simp only [zero_smul, one_smul, zero_add, add_zero]
        exact g
      · have g := aux (t (k+1)) (by unfold t; positivity) le_rfl (by linarith) (z n (k+1)) e
        rw [show t (k+2)-t (k+1) = h by linarith] at g
        simp only [zero_smul, one_smul, add_zero]
        exact g
  intro k hk
  apply lt_of_le_of_lt ((bound k hk).trans (bm (time k hk)))
  unfold B η
  field_simp
  linarith

theorem which_converge :
    Converges 0 1 2 0 ∧ Converges 1 0 1 0 ∧ ¬ Converges 1 0 2 0 ∧ ¬ Converges 3 (-2) 0 (-1) ∧
    (∀ w : ℂ, w^2-1 = (w-1)*(w+1) ∧ w^2-w = w*(w-1) ∧ w^2-3*w+2 = (w-1)*(w-2)) ∧
    (∀ t h : ℝ, t+2*h = 3*(t+h)-2*t-h) :=
  ⟨good _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩), good _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩),
    Counter.bad.1, Counter.bad.2, fun w => by constructor <;> first | ring1 | constructor <;> ring,
    fun t h => by ring⟩

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Convergence
