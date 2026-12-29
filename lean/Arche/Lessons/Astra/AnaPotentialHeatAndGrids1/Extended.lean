import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Extended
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

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel

/-- The actual extended potential, including the value at atoms. -/
def P (μ : Measure ℂ) (x : X) := eint μ (fun z => Energy.ker (C x) z)

lemma up {α : Type} [MeasurableSpace α] {η : Measure α} {v : α → EReal} {g : ℕ → α → ℝ}
    (i : ∀ n, Integrable (g n) η) (m : ∀ z, Monotone fun n => g n z)
    (l : ∀ z, Tendsto (fun n => (g n z : EReal)) atTop (𝓝 (v z))) :
    Tendsto (fun n => ((∫ z, g n z ∂η : ℝ) : EReal)) atTop (𝓝 (eint η v)) ∧
    eint η (fun z => -v z) = -eint η v := by
  let A := ∫⁻ z, (v z).toENNReal ∂η
  let B := ∫⁻ z, (-v z).toENNReal ∂η
  have m' (n) := (i n).aemeasurable
  have a : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (g n z) ∂η) atTop (𝓝 A) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (m' n).ennreal_ofReal)
      (ae_of_all _ fun z j k h => ENNReal.ofReal_le_ofReal (m z h))
      (ae_of_all _ fun z => EReal.continuous_toENNReal.continuousAt.tendsto.comp (l z))
  have b : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (-g n z) ∂η) atTop (𝓝 B) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun n => (m' n).neg.ennreal_ofReal)
      (ae_of_all _ fun z j k h => ENNReal.ofReal_le_ofReal (neg_le_neg (m z h)))
      (i 0).neg.lintegral_lt_top.ne (ae_of_all _ fun z => ?_)
    simpa only [Function.comp_def,← EReal.coe_neg,EReal.real_coe_toENNReal] using
      (EReal.continuous_toENNReal.tendsto _).comp (l z).neg
  have bf : (B : EReal) ≠ ⊤ := by
    refine mt EReal.coe_ennreal_eq_top_iff.mp (ne_of_lt (lt_of_le_of_lt ?_
      (show (∫⁻ z, ENNReal.ofReal (-g 0 z) ∂η) < ⊤ from (i 0).neg.lintegral_lt_top)))
    apply lintegral_mono
    intro z
    have d : (g 0 z : EReal) ≤ v z := ge_of_tendsto (l z) (.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (m z (Nat.zero_le n)))
    simpa only [← EReal.coe_neg,EReal.real_coe_toENNReal] using
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr d)
  constructor
  · have c := EReal.continuousAt_add (p := ((A:EReal),-(B:EReal)))
      (Or.inr (by simpa using bf)) (Or.inl (EReal.coe_ennreal_ne_bot _))
    have t := c.tendsto.comp ((EReal.tendsto_coe_ennreal.mpr a).prodMk_nhds
      (EReal.tendsto_coe_ennreal.mpr b).neg)
    refine t.congr' (.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [← eint_real (i n)]
    simp only [eint,sub_eq_add_neg,← EReal.coe_neg,EReal.real_coe_toENNReal]
  · unfold eint
    rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inr bf)]
    simp only [neg_neg,sub_eq_add_neg,add_comm,B]

variable [IsFiniteMeasure μ]

lemma lim_pot (hK : IsCompact K) (hμ : OnSet (car K) μ) (x : X) :
    Tendsto (fun n : ℕ => (pot n μ x : EReal)) atTop (𝓝 (P μ x)) := by
  suffices ∀ z, Tendsto (fun n : ℕ => (tr n x z : EReal)) atTop (𝓝 (Energy.ker (C x) z)) from
    (up (fun n : ℕ => int_tr hK hμ n x)
      (fun z _ _ h => kMono (Nat.cast_le.mpr h) _ _) this).1
  intro z
  simp only [tr,kMin]
  simpa using (EReal.tendsto_coe_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).min (tendsto_const_nhds (x := Energy.ker (C x) z))

lemma below (hK : IsCompact K) (hμ : OnSet (car K) μ) (M : ℝ) (x : X) :
    (pot M μ x : EReal) ≤ P μ x := by
  refine ge_of_tendsto (lim_pot hK hμ x) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
    with n hn using EReal.coe_le_coe_iff.mpr (pot_mono hK hμ hn x)

lemma neg_form (hK : IsCompact K) (hμ : OnSet (car K) μ) :
    (fun x => -P μ x) = fun x => ⨅ n : ℕ, ((-pot n μ x : ℝ) : EReal) := by
  ext x
  have m : Antitone (fun n : ℕ => -(pot n μ x : EReal)) :=
    fun _ _ h => EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr (pot_mono hK hμ (Nat.cast_le.mpr h) x))
  simp only [EReal.coe_neg]
  exact tendsto_nhds_unique (lim_pot hK hμ x).neg (tendsto_atTop_iInf m)

theorem sub_potential (hK : IsCompact K) (hμ : OnSet (car K) μ) : Super univ (P μ) := by
  refine ⟨fun x _ => ?_, ?_,
    fun x _ => ⟨1,one_pos,subset_univ _,fun r hr _ => ?_⟩⟩
  · exact ne_top_of_le_ne_top (show -(pot 0 μ x : EReal) ≠ ⊤ by simp) (EReal.neg_le_neg_iff.mpr (below hK hμ 0 x))
  · rw [neg_form hK hμ]
    exact (upperSemicontinuous_iInf (fun (n : ℕ) => (continuous_coe_real_ereal.comp
      (pot_cont hK hμ n).neg).upperSemicontinuous)).upperSemicontinuousOn univ
  · have := nbProb x hr
    have li := up (η := nb x r) (g := fun n : ℕ => pot n μ)
      (fun n => int_car (isCompact_closedBall x r) (ae_closed x r) (pot_cont hK hμ n))
      (fun w _ _ h => pot_mono hK hμ (Nat.cast_le.mpr h) w)
      (lim_pot hK hμ)
    rw [ballAvg,li.2,EReal.neg_le_neg_iff]
    exact le_of_tendsto_of_tendsto' li.1 (lim_pot hK hμ x) fun _ =>
      EReal.coe_le_coe_iff.mpr (mean_pot hK hμ _ hr x)

lemma off (hK : IsCompact K) (hμ : OnSet (car K) μ) (hx : x ∉ K) :
    P μ x = (potential μ x : EReal) := by
  obtain ⟨M,h⟩ := separated (isCompact_singleton (x := x)) hK.isClosed
    (singleton_subset_iff.mpr hx)
  refine tendsto_nhds_unique (lim_pot hK hμ x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with n hn
  exact congrArg Real.toEReal (pot_eq (M := n) hμ x (fun y hy =>
    (Real.exp_le_exp.mpr (neg_le_neg hn)).trans (h x rfl y hy))).symm

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Extended
