import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
import Arche.Lessons.Potential.MaximumPrinciple

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

lemma cont_tr (M : ℝ) (z : ℂ) : Continuous (fun x => tr M x z) := by
  have t : Continuous (fun x : X => (x,z)) := continuous_id.prodMk continuous_const
  have h := (tr_cont M).comp t
  simpa only [Function.comp_def] using h

lemma ae_ball (x : X) (r : ℝ) : ∀ᵐ z ∂nb x r, z ∈ ball x r :=
  ae_nb (ae_restrict_mem measurableSet_ball)

lemma ae_closed (x : X) (r : ℝ) : ∀ᵐ z ∂nb x r, z ∈ closedBall x r :=
  (ae_ball _ _).mono fun _ hz => ball_subset_closedBall hz

lemma harm_charge (z : ℂ) : Harm ({C.symm z}ᶜ) (charge z) := by
  have h := Ball.harmAffine (n := 2) isOpen_compl_singleton Ball.singHarm
    (-(C.symm z)) one_ne_zero
  apply Ball.harmCongr isOpen_compl_singleton (Ball.harmMono h ?_)
  · intro x _
    simp [Ball.sing,charge,sub_eq_neg_add,Real.log_inv]
  intro x hx
  simpa only [mem_preimage,mem_compl_iff,mem_singleton_iff,one_smul,neg_add_eq_zero] using
    (show C.symm z ≠ x from Ne.symm hx)

lemma charge_mean (hr : 0 < r) {z : ℂ} (h : C.symm z ∉ closedBall x r) :
    ∫ w, charge z w ∂nb x r = charge z x :=
  nbHarm isOpen_compl_singleton (harm_charge z) hr (subset_compl_singleton_iff.mpr h)

/-- The truncated logarithm. Its negative has a global minimum on
the flat part and is harmonic off it. Hence it satisfies the small-disc
inequality, which extends to all spheres and discs by the maximum theorem. -/
lemma trunc_sub (M : ℝ) (z : ℂ) : Sub univ (fun x => ((-tr M x z:ℝ) : EReal)) := by
  apply (subReal (f := fun x => -tr M x z) (cont_tr M z).neg.continuousOn).mpr
  intro x _
  by_cases e : dist x (C.symm z) ≤ Real.exp (-M)
  · refine ⟨1,one_pos,subset_univ _,fun r hr _ => ?_⟩
    have := nbProb x hr
    rw [tr_eq,max_eq_right e,Real.log_exp,neg_neg]
    have hi := int_car (isCompact_closedBall x r) (ae_closed x r) (cont_tr M z).neg
    calc -M = ∫ _w, -M ∂nb x r := by simp
         _ ≤ _ := integral_mono (integrable_const _) hi fun _ => neg_le_neg (tr_upper _ _ _)
  have o : IsOpen {v | Real.exp (-M) < dist v (C.symm z)} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  obtain ⟨δ,pδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (not_le.mp e))
  refine ⟨δ,pδ,subset_univ _,fun r hr hd' => ?_⟩
  have notin : C.symm z ∉ closedBall x r := fun hz => by
    have u : Real.exp (-M) < dist (C.symm z) (C.symm z) := hd (closedBall_subset_closedBall hd'.le hz)
    exact (Real.exp_pos _).not_ge (by simpa using u.le)
  have he : ∫ w, tr M w z ∂nb x r = charge z x := by
    refine Eq.trans (integral_congr_ae ?_) (charge_mean hr notin)
    filter_upwards [ae_closed x r] with w hw
    exact tr_exact (le_of_lt (hd (closedBall_subset_closedBall hd'.le hw)))
  rw [integral_neg,he,tr_exact (not_le.mp e).le]

lemma mean_tr (M : ℝ) (z : ℂ) (hr : 0 < r) (x : X) :
    ∫ w, tr M w z ∂nb x r ≤ tr M x z := by
  have := nbProb x hr
  have i : Integrable (fun w => -tr M w z) (nb x r) := int_car (isCompact_closedBall x r) (ae_closed x r) (cont_tr M z).neg
  have e := MaximumPrinciple.partDball (by decide) (trunc_sub M z) (x := x) hr (subset_univ _)
  rw [ballAvg,eint_real i, EReal.coe_le_coe_iff,integral_neg,neg_le_neg_iff] at e
  exact e

variable [IsFiniteMeasure μ]

lemma mean_pot (hK : IsCompact K) (hμ : OnSet (car K) μ) (M : ℝ) (hr : 0 < r) (x : X) :
    ∫ w, pot M μ w ∂nb x r ≤ pot M μ x := by
  have := nbProb x hr
  have hi := int_prod (isCompact_closedBall x r) (car_comp hK)
    (ae_closed x r) (lives hμ) (tr_cont M)
  unfold pot
  rw [integral_integral_swap hi]
  exact integral_mono hi.integral_prod_right (int_tr hK hμ _ _) fun z => mean_tr M z hr x

lemma separated (hA : IsCompact A) (ho : IsClosed K) (s : A ⊆ Kᶜ) :
    ∃ M : ℝ, ∀ w ∈ A, ∀ z ∈ K, Real.exp (-M) ≤ dist w z := by
  obtain ⟨δ,pδ,h⟩ := hA.exists_cthickening_subset_open ho.isOpen_compl s
  refine ⟨-Real.log δ, fun w hw z hz => ?_⟩
  rw [neg_neg,Real.exp_log pδ]
  by_contra! e
  exact h (mem_cthickening_of_dist_le z w _ A hw ((dist_comm z w).trans_le e.le)) hz

omit [IsFiniteMeasure μ] in
lemma pot_eq (hμ : OnSet (car K) μ) (x : X)
    (sep : ∀ z ∈ K, Real.exp (-M) ≤ dist x z) : pot M μ x = potential μ x := by
  apply integral_congr_ae
  filter_upwards [carried hμ] with z hz using tr_exact (sep _ hz)

lemma cont_potential (hK : IsCompact K) (hμ : OnSet (car K) μ) :
    ContinuousOn (potential μ) Kᶜ := by
  intro x hx
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hK.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨M,h⟩ := separated (isCompact_closedBall x r) hK.isClosed s
  suffices ContinuousAt (potential μ) x from this.continuousWithinAt
  apply ((pot_cont hK hμ M).continuousAt (x := x)).congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x hr] with w hw using (pot_eq hμ w (h w hw)).symm

theorem harm_potential (hK : IsCompact K) (hμ : OnSet (car K) μ) :
    Harm Kᶜ (potential μ) := by
  refine (converse hK.isClosed.isOpen_compl (cont_potential hK hμ) ?_).2
  intro x r hr s
  have := nbProb x hr
  obtain ⟨M,h⟩ := separated (isCompact_closedBall x r) hK.isClosed s
  have hi := int_prod (isCompact_closedBall x r) (car_comp hK)
    (ae_closed x r) (lives hμ) (tr_cont M)
  have he : ∫ w, potential μ w ∂nb x r = potential μ x := by
    calc
      _ = ∫ w, pot M μ w ∂nb x r := by
        apply integral_congr_ae
        filter_upwards [ae_closed x r] with w hw using (pot_eq hμ w (h w hw)).symm
      _ = _ := by
        unfold pot potential
        rw [integral_integral_swap hi]
        apply integral_congr_ae
        filter_upwards [carried hμ] with z hz
        refine Eq.trans (integral_congr_ae ?_) (charge_mean hr (fun e => s e hz))
        filter_upwards [ae_closed x r] with w hw using tr_exact (h _ hw _ hz)
  have b : volume.real (ball x r) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne).ne'
  rw [nbInt] at he
  have t := congrArg (fun z => volume.real (ball x r) * z) he
  rw [← mul_assoc,mul_inv_cancel₀ b,one_mul,volBall x hr,mul_assoc] at t
  exact t

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
