import Arche.Lessons.Pde.Maximum

open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.Maximum
open Real Set Metric Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Settle

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

private lemma line {f : E n → ℝ} {x : E n} {i : Fin n} {s : ℝ}
    (h : DifferentiableAt ℝ f (x+s • e i)) :
    HasDerivAt (fun r : ℝ => f (x+r • e i)) (D f i (x+s • e i)) s := by
  have d : HasDerivAt (fun r : ℝ => x+r • e i) (e i) s := by
    simpa using ((hasDerivAt_id' s).smul_const (e i)).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt s d

private lemma stationary {h : E n → ℝ} (op : IsOpen U) (hh : Harm U h) :
    Heat U T (fun z => h z.1) := by
  intro x hx t _
  refine ⟨fun i => D (D h i) i x,fun i => ⟨fun s => D h i (x+s • e i),?_,?_⟩,?_⟩
  · have c : Continuous (fun s : ℝ => x+s • e i) := by fun_prop
    filter_upwards [c.continuousAt.preimage_mem_nhds (op.mem_nhds (by simpa using hx :
      x+(0:ℝ) • e i ∈ U))] with s hs
    exact line ((hh _ hs).1.differentiableAt (by decide))
  · have d : DifferentiableAt ℝ (D h i) x :=
      ((hh x hx).1.fderiv_right (m := 1) (by decide) |>.clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    simpa using line (x := x) (s := 0) (i := i) (f := D h i) (by simpa using d)
  · rw [(hh x hx).2]
    exact (hasDerivAt_const t (h x)).hasDerivWithinAt

def cap (i : Fin n) (a : E n) (R A : ℝ) (z : E n × ℝ) :=
  A/cos 1 * exp (-z.2/R^2) * cos ((z.1 i-a i)/R)

private lemma solves (i : Fin n) (a : E n) (R A : ℝ) : Heat U T (cap i a R A) := by
  intro x _ t _
  let C := A/cos 1 * exp (-t/R^2)
  let g := fun s : ℝ => (x i+s-a i)/R
  have dg (s : ℝ) : HasDerivAt g (1/R) s :=
    (((hasDerivAt_id' s).const_add (x i)).sub_const (a i)).div_const R
  refine ⟨fun j => if j = i then -cap i a R A (x,t)/R^2 else 0,?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      refine ⟨fun s => C * (-sin (g s)*(1/R)),Eventually.of_forall fun s => ?_,?_⟩
      · have m : (fun r : ℝ => cap i a R A (x+r • e i,t)) = fun r => C*cos (g r) := by
          funext r
          simp [cap,C,g,e]
        rw [m]
        exact (dg s).cos.const_mul C
      · convert! (((dg 0).sin.neg.mul_const (1/R)).const_mul C) using 1
        simp [cap,C,g]
        ring
    · have m : (fun r : ℝ => cap i a R A (x+r • e j,t)) = fun _ => cap i a R A (x,t) := by
        funext r
        simp [cap,e,h]
      simp only [m,ite_eq_right h]
      exact ⟨fun _ => 0,Eventually.of_forall fun s => hasDerivAt_const s _,hasDerivAt_const _ _⟩
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    apply HasDerivAt.hasDerivWithinAt
    convert! ((((hasDerivAt_id' t).neg.div_const (R^2)).exp.const_mul (A/cos 1)).mul_const
      (cos ((x i-a i)/R))) using 1
    simp [cap]
    ring

private lemma compare (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (ht : 0 < T) {v w : E n × ℝ → ℝ} (cv : ContinuousOn v (Q U T)) (hv : Heat U T v)
    (cw : ContinuousOn w (Q U T)) (hw : Heat U T w) (b : ∀ p ∈ P U T, v p ≤ w p) :
    ∀ p ∈ Q U T, v p ≤ w p := by
  obtain ⟨p,hp,m⟩ := parabolic op bd ne ht (cv.sub cw) (heatSub hv hw)
  exact fun q hq => sub_nonpos.mp ((m hq).trans (sub_nonpos.mpr (b p hp)))

set_option maxHeartbeats 500000 in
theorem certificate [Nonempty (Fin n)] (op : IsOpen U) (ne : U.Nonempty)
    {a : E n} {R : ℝ} (sub : U ⊆ ball a R)
    {u : E n × ℝ → ℝ} {h : E n → ℝ} (ch : ContinuousOn h (closure U)) (hh : Harm U h)
    (cu : ContinuousOn u (closure U ×ˢ Ici 0)) (hu : ∀ T : ℝ, 0 < T → Heat U T u)
    (b : ∀ x ∈ frontier U, ∀ t : ℝ, 0 ≤ t → u (x,t) = h x) :
    ∃ A : ℝ, IsGreatest ((fun x => |u (x,0) - h x|) '' closure U) A ∧
      ∀ x ∈ closure U, ∀ t : ℝ, 0 ≤ t → |u (x,t) - h x| ≤ exp (-t/R^2)/cos 1 * A := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have rp : 0 < R := (dist_nonneg (x := ne.choose) (y := a)).trans_lt
    (mem_ball.mp (sub ne.choose_spec))
  have bd : Bornology.IsBounded U := isBounded_ball.subset sub
  have ca : ContinuousOn (fun x => |u (x,0) - h x|) (closure U) :=
    ((cu.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousOn
      (fun _ hx => ⟨hx,by simp⟩)).sub ch).abs
  obtain ⟨y,hy,m⟩ := bd.isCompact_closure.exists_isMaxOn ne.closure ca
  let A := |u (y,0) - h y|
  have a0 : 0 ≤ A := abs_nonneg _
  have c1 : 0 < cos 1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  have low (x : E n) (hx : x ∈ closure U) : cos 1 ≤ cos ((x i-a i)/R) := by
    have hdist := mem_closedBall.mp ((closure_minimal (sub.trans ball_subset_closedBall)
      isClosed_closedBall) hx)
    rw [dist_eq_norm] at hdist
    have coord : |x i-a i| ≤ R := by simpa using (PiLp.norm_apply_le (x-a) i).trans hdist
    rw [← cos_abs ((x i-a i)/R)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three])
    rw [abs_div,abs_of_pos rp, div_le_iff₀ rp,one_mul]
    exact coord
  let w := cap i a R A
  have bound (z : E n × ℝ) (hz : z.1 ∈ closure U) :
      A * exp (-z.2/R^2) ≤ w z ∧ w z ≤ exp (-z.2/R^2)/cos 1 * A := by
    have hp : 0 ≤ A/cos 1 * exp (-z.2/R^2) := by positivity
    unfold w cap
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left (low _ hz) hp)
      field_simp
      exact le_rfl
    · apply le_trans (mul_le_mul_of_nonneg_left (cos_le_one _) hp)
      exact le_of_eq (by ring)
  refine ⟨A,⟨⟨y,hy,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact m hz
  intro x hx t ht
  let S := t+1
  have hs : 0 < S := by unfold S; linarith
  let H : E n × ℝ → ℝ := fun z => h z.1
  have cH : ContinuousOn H (Q U S) :=
    ch.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hH : Heat U S H := stationary op hh
  have cU : ContinuousOn u (Q U S) := cu.mono (fun _ hp => ⟨hp.1,hp.2.1⟩)
  have cw : ContinuousOn w (Q U S) := by unfold w cap; fun_prop
  have hw : Heat U S w := solves i a R A
  have border (p : E n × ℝ) (hp : p ∈ P U S) : |u p - H p| ≤ w p := by
    have lo := (bound p hp.1.1).1
    rcases p with ⟨z,s⟩
    change |u (z,s) - h z| ≤ _
    rcases hp.2 with r|r
    · change s = 0 at r
      subst s
      exact le_trans (m hp.1.1) (by simpa [A] using lo)
    · rw [b z r s hp.1.2.1,sub_self,abs_zero]
      exact le_trans (by positivity) lo
  have q : (x,t) ∈ Q U S := ⟨hx,ht,by change t ≤ t+1; linarith⟩
  apply le_trans _ (bound (x,t) hx).2
  exact abs_sub_le_iff.mpr
    ⟨compare op bd ne hs (cU.sub cH) (heatSub (hu S hs) hH) cw hw
      (fun p hp => (abs_sub_le_iff.mp (border p hp)).1) _ q,
     compare op bd ne hs (cH.sub cU) (heatSub hH (hu S hs)) cw hw
      (fun p hp => (abs_sub_le_iff.mp (border p hp)).2) _ q⟩

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Settle
