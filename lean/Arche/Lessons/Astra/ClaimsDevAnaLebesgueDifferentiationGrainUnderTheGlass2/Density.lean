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

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Density
