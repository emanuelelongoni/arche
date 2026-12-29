import Mathlib

open Set Filter Real
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Arrows

def rate (x : ℝ) := (x+1)*x*(3-x)

def Forward (x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (rate (x t)) (Ici 0) t

variable {x : ℝ → ℝ}

def along (x q : ℝ → ℝ) (s : ℝ) := q (x (max s 0))

lemma cont (h : Forward x) {q : ℝ → ℝ} (hc : Continuous q) : Continuous (along x q) := by
  have cx : ContinuousOn x (Ici 0) := fun t ht => (h t ht).continuousWithinAt
  exact hc.comp (cx.comp_continuous (continuous_id.max continuous_const) (fun s => mem_Ici.mpr (le_max_right s 0)))

/-- If the rate factors as (x-b)q(x), the signed distance from b evolves by a
strictly positive multiplier. Only the forward half-line is used. -/
lemma distance (h : Forward x) (b : ℝ) (q : ℝ → ℝ) (hc : Continuous q)
    (e : ∀ y, rate y = (y-b)*q y) (t : ℝ) (ht : 0 ≤ t) :
    x t - b = (x 0-b) * exp (∫ s in (0:ℝ)..t, along x q s) := by
  have ha := cont h hc
  let g := fun t => ∫ s in (0:ℝ)..t, along x q s
  have dg (s) : HasDerivAt g (along x q s) s := intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable _ _) ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  let w := fun s => (x s - b) * exp (-g s)
  have dw (s) (hs : 0 ≤ s) : HasDerivWithinAt w 0 (Ici 0) s := by
    refine (((h s hs).sub_const b).mul (dg s).neg.exp.hasDerivWithinAt).congr_deriv ?_
    rw [e,along,max_eq_left hs]
    ring
  have fixed : w t = w 0 := constant_of_has_deriv_right_zero
    (fun s hs => (dw s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (dw s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)
  simpa [w,g,exp_neg,← div_eq_mul_inv,div_eq_iff (exp_ne_zero _)] using fixed

lemma decay (h : Forward x) (b : ℝ) (q : ℝ → ℝ) (hc : Continuous q)
    (e : ∀ y, rate y = (y-b)*q y) (bound : ∀ t ≥ 0, q (x t) ≤ -1/10) :
    Tendsto x atTop (𝓝 b) := by
  have ha := cont h hc
  have lim : Tendsto (fun t => ∫ s in (0:ℝ)..t, along x q s) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ ((tendsto_const_mul_atBot_of_neg
      (show (-1/10:ℝ) < 0 by norm_num)).mpr tendsto_id)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      (ha.intervalIntegrable _ _) (g := fun _ => (-1/10:ℝ)) intervalIntegrable_const
      (fun s hs => by rw [along,max_eq_left hs.1]; exact bound s hs.1)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at le
    exact le.trans_eq (mul_comm _ _)
  have L := ((tendsto_exp_atBot.comp lim).const_mul (x 0-b)).add_const b
  rw [mul_zero,zero_add] at L
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (sub_eq_iff_eq_add.mp (distance h b q hc e t ht)).symm

lemma barriers (h : Forward x) (t : ℝ) (ht : 0 ≤ t) :
    (0 < x 0 → 0 < x t) ∧ (x 0 < 0 → x t < 0) ∧
    (x 0 ≤ 3 → x t ≤ 3) ∧ (3 ≤ x 0 → 3 ≤ x t) ∧ (-1 ≤ x 0 → -1 ≤ x t) ∧
    (x 0 = 0 → x t = 0) := by
  have a := distance h 0 (fun y => (y+1)*(3-y)) (by fun_prop)
    (fun y => by unfold rate; ring) t ht
  rw [sub_zero,sub_zero] at a
  have b := distance h 3 (fun y => -(y+1)*y) (by fun_prop)
    (fun y => by unfold rate; ring) t ht
  have c := distance h (-1) (fun y => y*(3-y)) (by fun_prop)
    (fun y => by unfold rate; ring) t ht
  refine ⟨fun p => a.symm ▸ mul_pos p (exp_pos _),?_,?_,?_,?_,?_⟩
  · intro hn; rw [a]; exact mul_neg_of_neg_of_pos hn (exp_pos _)
  · intro hu; rw [← sub_nonpos,b]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (exp_pos _).le
  · intro hl; rw [← sub_nonneg,b]
    exact mul_nonneg (sub_nonneg.mpr hl) (exp_pos _).le
  · intro hl; rw [← sub_nonneg,c]
    exact mul_nonneg (sub_nonneg.mpr hl) (exp_pos _).le
  · intro hz; rw [a,hz,zero_mul]

lemma lower (h : Forward x) (p : x 0 = 1/10) : ∀ t ≥ 0, 1/10 ≤ x t := by
  have hm : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => rate (x t)) (convex_Ici 0)
      (fun t ht => (h t ht).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    obtain ⟨pos,_,hi,_⟩ := barriers h t (interior_subset ht)
    have px := pos (by linarith)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hi (by linarith)))
  intro t ht
  rw [← p]
  exact hm self_mem_Ici (mem_Ici.mpr ht) ht

lemma upper (h : Forward x) (p : x 0 = -1/10) : ∀ t ≥ 0, x t ≤ -1/10 := by
  have hm : AntitoneOn x (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => rate (x t)) (convex_Ici 0)
      (fun t ht => (h t ht).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    obtain ⟨_,neg,_,_,lo,_⟩ := barriers h t (interior_subset ht)
    have nx := neg (by linarith)
    have lx := lo (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) nx.le) (by linarith)
  intro t ht
  rw [← p]
  exact hm self_mem_Ici (mem_Ici.mpr ht) ht

theorem where_does_it_go (x : ℝ → ℝ) (h : Forward x) :
    (x 0 = 10 → Tendsto x atTop (𝓝 3)) ∧
    (x 0 = -1/10 → Tendsto x atTop (𝓝 (-1))) ∧
    (x 0 = 1/10 → Tendsto x atTop (𝓝 3)) ∧
    (x 0 = 0 → (∀ t ≥ 0, x t = 0) ∧ Tendsto x atTop (𝓝 0)) := by
  have pos (hl : ∀ t ≥ 0, 1/10 ≤ x t) : Tendsto x atTop (𝓝 3) := by
    refine decay h 3 (fun y => -(y+1)*y) (by fun_prop) (fun y => by unfold rate; ring) ?_
    intro t ht
    nlinarith [hl t ht,sq_nonneg (x t)]
  refine ⟨fun p => pos (fun t ht => ?_),?_,fun p => pos (lower h p),?_⟩
  · exact le_trans (by norm_num : (1:ℝ)/10 ≤ 3) ((barriers h t ht).2.2.2.1 (by linarith))
  · intro p
    refine decay h (-1) (fun y => y*(3-y)) (by fun_prop) (fun y => by unfold rate; ring) ?_
    intro t ht
    nlinarith [upper h p t ht,sq_nonneg (x t)]
  · intro p
    have e (t : ℝ) (ht : 0 ≤ t) := (barriers h t ht).2.2.2.2.2 p
    exact ⟨e,tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (e t ht).symm)⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Arrows
