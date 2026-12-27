import Mathlib
import Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Density
open Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust

def part (A : Set ℝ) (x r : ℝ) : ℝ :=
  volume.real (A ∩ Ioo (x-r) (x+r)) / volume.real (Ioo (x-r) (x+r))

lemma density (A : Set ℝ) : ∀ᵐ x ∂volume.restrict A, Tendsto (part A x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume A] with x hx
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
  rw [ENNReal.toReal_one] at h
  apply h.congr
  intro r
  simp only [Function.comp_apply,Real.closedBall_eq_Icc,ENNReal.toReal_div,part,Measure.real]
  rw [measure_congr (ae_eq_set_inter (s := A) .rfl Ioo_ae_eq_Icc),
    measure_congr Ioo_ae_eq_Icc]

lemma endpoint : Tendsto (part (Icc 0 1) 0) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr h1
  have h0 : 0 < r := hr
  have hi : Icc (0:ℝ) 1 ∩ Ioo (0-r) (0+r) = Ico 0 r := by
    ext z; simp only [mem_inter_iff,mem_Icc,mem_Ioo,mem_Ico]; constructor <;> intro h <;> grind
  rw [part,hi,Measure.real,Measure.real,Real.volume_Ico,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
  rw [show 0 + r - (0-r) = 2*r by ring,sub_zero]
  field_simp

lemma dust_example : IsClosed (dust (1/2)) ∧ volume (dust (1/2)) = ENNReal.ofReal (1/2) ∧
    ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ dust (1/2) := by
  have h := (any_length (s := 1/2) (by norm_num) (by norm_num)).2.2
  refine ⟨h.1,h.2,fun a b hab sub => ?_⟩
  obtain ⟨x,hx,hxb⟩ := exists_between hab
  obtain ⟨y,hy,hyb⟩ := exists_between hxb
  obtain ⟨z,hz,hc⟩ := half_stick.2.1 x (sub ⟨hx,hxb⟩) y (sub ⟨hx.trans hy,hyb⟩) hy
  obtain ⟨n,_,hn⟩ := mem_iUnion.mp hc
  exact hn (mem_iInter.mp (sub ⟨hx.trans hz.1,hz.2.trans hyb⟩) (n+1))

theorem from_close_by (A : Set ℝ) (hm : MeasurableSet A) (hp : 0 < volume A) :
    (∀ᵐ x ∂volume.restrict A, Tendsto (part A x) (𝓝[>] 0) (𝓝 1)) ∧
    (0 ∈ Icc (0:ℝ) 1 ∧ ¬ Tendsto (part (Icc 0 1) 0) (𝓝[>] 0) (𝓝 1)) ∧
    (∃ x ∈ A, ∃ r > 0, 99/100 < part A x r) ∧
    (∃ B : Set ℝ, MeasurableSet B ∧ 0 < volume B ∧ ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ B) := by
  refine ⟨density A,⟨by simp,fun h => (by norm_num : (1:ℝ)/2 ≠ 1) (tendsto_nhds_unique endpoint h)⟩,
    ?_,dust (1/2),dust_example.1.measurableSet,by rw [dust_example.2.1]; positivity,dust_example.2.2⟩
  have : NeZero (volume.restrict A) := ⟨by simp [hp.ne']⟩
  obtain ⟨x,hx,h⟩ := ((ae_restrict_mem hm).and (density A)).exists
  exact ⟨x,hx,((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (h.eventually (lt_mem_nhds (by norm_num : (99:ℝ)/100 < 1)))).exists⟩

/-- Even the bounds on open symmetric subintervals alone are impossible. -/
theorem one_tenth : ¬ ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 1 ∧
    ∀ x r : ℝ, 0 < r → Ioo (x-r) (x+r) ⊆ Icc 0 1 →
      1/10 ≤ part A x r ∧ part A x r ≤ 9/10 := by
  rintro ⟨A,hm,_,bounds⟩
  have h : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (part A x) (𝓝[>] 0) (𝓝 (A.indicator (fun _ => (1:ℝ)) x)) := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm] with x hx
    have ht := (ENNReal.tendsto_toReal (show A.indicator (1 : ℝ → ℝ≥0∞) x ≠ ∞ by
      by_cases e : x ∈ A <;> simp [e])).comp hx
    rw [show (A.indicator (1 : ℝ → ℝ≥0∞) x).toReal = A.indicator (fun _ => (1:ℝ)) x by
      by_cases e : x ∈ A <;> simp [e]] at ht
    apply ht.congr
    intro r
    simp only [Function.comp_apply,Real.closedBall_eq_Icc,ENNReal.toReal_div,part,Measure.real]
    rw [measure_congr (ae_eq_set_inter (s := A) .rfl Ioo_ae_eq_Icc),
      measure_congr Ioo_ae_eq_Icc]
  have : NeZero (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨x,hx,lim⟩ := ((ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0:ℝ)) (b := 1))).and (ae_restrict_of_ae h)).exists
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), part A x r ∈ Icc (1/10) (9/10) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hx.1),eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hx.2))] with r hr hrx hr1
    exact bounds x r hr fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hh := isClosed_Icc.mem_of_tendsto lim ev
  by_cases e : x ∈ A <;> norm_num [e] at hh

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Density
