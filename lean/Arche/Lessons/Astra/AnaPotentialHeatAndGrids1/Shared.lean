import Mathlib
import Arche.Lessons.Potential.Capacity

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal

abbrev X := EuclideanSpace ℝ (Fin 2)
def C : X ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def car (K : Set X) := C '' K
def capacityOf (K : Set X) := cap (car K)
def charge (y : ℂ) (x : X) := -Real.log ‖x - C.symm y‖
def tr (M : ℝ) (x : X) (y : ℂ) := kM M (C x) y
def pot (M : ℝ) (μ : Measure ℂ) (x : X) := ∫ y, tr M x y ∂μ
def potential (μ : Measure ℂ) (x : X) := ∫ y, charge y x ∂μ
def mix (M : ℝ) (μ ν : Measure ℂ) := ∫ p, kM M p.1 p.2 ∂(μ.prod ν)

variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

lemma car_comp (h : IsCompact K) : IsCompact (car K) := h.image C.continuous
lemma car_ne (h : K.Nonempty) : (car K).Nonempty := h.image _
lemma car_mono (h : K ⊆ A) : car K ⊆ car A := image_mono h
lemma mem_car {z : ℂ} : z ∈ car K ↔ C.symm z ∈ K := by
  constructor
  · rintro ⟨x,hx,rfl⟩; rwa [C.symm_apply_apply]
  · exact fun hz => ⟨_,hz,C.apply_symm_apply _⟩

lemma lives {S : Set ℂ} (h : OnSet S μ) : ∀ᵐ z ∂μ, z ∈ S := by rw [ae_iff]; exact h
lemma carried (h : OnSet (car K) μ) : ∀ᵐ z ∂μ, C.symm z ∈ K :=
  (lives h).mono fun _ hz => mem_car.mp hz
lemma on_mono {S T : Set ℂ} (h : OnSet S μ) (e : S ⊆ T) : OnSet T μ :=
  measure_mono_null (compl_subset_compl.mpr e) h

lemma norm_C (x : X) (z : ℂ) : ‖C x-z‖ = dist x (C.symm z) := by
  rw [← dist_eq_norm,← C.dist_map x (C.symm z),C.apply_symm_apply]

lemma tr_eq (M : ℝ) (x : X) (z : ℂ) :
    tr M x z = -Real.log (max (dist x (C.symm z)) (Real.exp (-M))) := by
  rw [tr,kM,norm_C]

lemma tr_upper (M : ℝ) (x : X) (z : ℂ) : tr M x z ≤ M := by
  rw [tr_eq,neg_le]
  simpa using Real.log_le_log (Real.exp_pos (-M))
    (le_max_right (dist x (C.symm z)) (Real.exp (-M)))

lemma tr_lower {x : X} {z : ℂ} (hp : 0 < R) (h : dist x (C.symm z) ≤ R)
    (b : -Real.log R ≤ M) : -Real.log R ≤ tr M x z := by
  rw [tr_eq,neg_le_neg_iff]
  apply Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
  apply max_le h
  exact (Real.exp_le_exp.mpr (by linarith : -M ≤ Real.log R)).trans_eq (Real.exp_log hp)

lemma tr_exact {x : X} {z : ℂ} (h : Real.exp (-M) ≤ dist x (C.symm z)) :
    tr M x z = charge z x := by rw [tr_eq,max_eq_left h,dist_eq_norm]; rfl

lemma tr_cont (M : ℝ) : Continuous (fun p : X × ℂ => tr M p.1 p.2) :=
  by
    have e : Continuous (fun p : X × ℂ => (C p.1,p.2)) :=
      (C.continuous.comp continuous_fst).prodMk continuous_snd
    have h := (kCont M).comp e
    simpa only [Function.comp_def,tr] using h

lemma int_car {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {η : Measure α} [IsFiniteMeasure η] {S : Set α} (hs : IsCompact S)
    (hη : ∀ᵐ z ∂η, z ∈ S) {g : α → ℝ} (hg : Continuous g) : Integrable g η := by
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable b (hη.mono fun _ hz => hb _ hz)

lemma int_prod {α β : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [SecondCountableTopology α] [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
    [SecondCountableTopology β] {η : Measure α} [IsFiniteMeasure η] {ξ : Measure β}
    [IsFiniteMeasure ξ] {S : Set α} {T : Set β} (hs : IsCompact S) (ht : IsCompact T)
    (hη : ∀ᵐ z ∂η, z ∈ S) (hξ : ∀ᵐ z ∂ξ, z ∈ T)
    {g : α × β → ℝ} (hg : Continuous g) : Integrable g (η.prod ξ) := by
  apply int_car (hs.prod ht) _ hg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hη,
    Measure.quasiMeasurePreserving_snd.ae hξ] with p hp h using ⟨hp,h⟩

lemma int_mix [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set ℂ} (hs : IsCompact S)
    (hμ : OnSet S μ) (hν : OnSet S ν) (M : ℝ) :
    Integrable (fun p : ℂ × ℂ => kM M p.1 p.2) (μ.prod ν) :=
  int_prod hs hs (lives hμ) (lives hν) (kCont M)

lemma int_tr [IsFiniteMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ) (M : ℝ) (x : X) :
    Integrable (tr M x) μ :=
  by
    have e : Continuous (fun y : ℂ => (x,y)) := continuous_const.prodMk continuous_id
    have h := (tr_cont M).comp e
    exact int_car (car_comp hK) (lives hμ) (by simpa only [Function.comp_def] using h)

lemma pot_mono [IsFiniteMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ) (h : M ≤ N) (x : X) :
    pot M μ x ≤ pot N μ x :=
  integral_mono (int_tr hK hμ _ _) (int_tr hK hμ _ _) fun _ => kMono h _ _

lemma mix_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hK : IsCompact K)
    (hμ : OnSet (car K) μ) (hν : OnSet (car K) ν) (M : ℝ) :
    mix M μ ν = ∫ z, pot M ν (C.symm z) ∂μ := by
  rw [mix,integral_prod _ (int_mix (car_comp hK) hμ hν _)]
  simp only [pot,tr,LinearIsometryEquiv.apply_symm_apply]

lemma pot_cont [IsFiniteMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ) (M : ℝ) :
    Continuous (pot M μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨b,hb⟩ := ((isCompact_closedBall a 1).prod (car_comp hK)).exists_bound_of_continuousOn
    (tr_cont M).continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => b)
    (Eventually.of_forall fun x => (int_tr hK hμ M x).aestronglyMeasurable)
    _ (integrable_const _) _
  · filter_upwards [closedBall_mem_nhds a one_pos] with x hx
    exact (lives hμ).mono fun z hz => hb (x,z) ⟨hx,hz⟩
  · refine ae_of_all _ fun z => ?_
    have e : Continuous (fun x : X => (x,z)) := continuous_id.prodMk continuous_const
    exact ((tr_cont M).comp e).tendsto a

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
