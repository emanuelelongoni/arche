import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Tactic

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Split

def ac : Measure ℝ := (4 : ℝ≥0∞) • volume.restrict (Icc 0 (1/2))
def atom : Measure ℝ := (3 : ℝ≥0∞) • Measure.dirac (1/3)
def ν := ac + atom

lemma formula {A : Set ℝ} (h : MeasurableSet A) :
    ν A = 4 * volume (A ∩ Icc 0 (1/2)) + if (1:ℝ)/3 ∈ A then 3 else 0 := by
  rw [ν,ac,atom,add_apply,smul_apply,smul_apply,
    Measure.restrict_apply h,Measure.dirac_apply' _ h]
  by_cases e : (1:ℝ)/3 ∈ A <;> simp [e,-one_div]

/-- Include every shrinking family of positive-length Borel sets, without
requiring the test intervals to be centred or their endpoints to be included. -/
def near (x : ℝ) : Filter (Set ℝ) :=
  (𝓝 x).smallSets ⊓ 𝓟 {A | MeasurableSet A ∧ 0 < volume A}

def ratio (A : Set ℝ) := ν.real A / volume.real A

lemma local_ratio (x v : ℝ) (U : Set ℝ) (h : U ∈ 𝓝 x)
    (eq : ∀ A ⊆ U, MeasurableSet A → 0 < volume A → ratio A = v) :
    Tendsto ratio (near x) (𝓝 v) := by
  apply tendsto_const_nhds.congr'
  have h1 : ∀ᶠ A in near x, A ⊆ U :=
    (eventually_smallSets_subset.mpr h).filter_mono inf_le_left
  have h2 : ∀ᶠ A in near x, MeasurableSet A ∧ 0 < volume A :=
    (eventually_principal.mpr (fun _ h => h) :
      ∀ᶠ A in 𝓟 {A : Set ℝ | MeasurableSet A ∧ 0 < volume A},
        MeasurableSet A ∧ 0 < volume A).filter_mono inf_le_right
  filter_upwards [h1,h2] with A sub ha using (eq A sub ha.1 ha.2).symm

theorem split_it :
    ν = volume.withDensity ((Icc (0:ℝ) (1/2)).indicator (fun _ => 4)) + atom ∧
    atom ⟂ₘ (volume : Measure ℝ) ∧ ac univ = 2 ∧ atom univ = 3 ∧
    Tendsto ratio (near (1/4)) (𝓝 4) ∧ Tendsto ratio (near (3/4)) (𝓝 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [withDensity_indicator measurableSet_Icc,withDensity_const]; rfl
  · refine ⟨{(1:ℝ)/3}ᶜ,(measurableSet_singleton _).compl,?_,by simp⟩
    simp [atom]
  · rw [ac,smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul]
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · simp [atom]
  · apply local_ratio _ _ (Ioo 0 (1/3)) (Ioo_mem_nhds (by norm_num) (by norm_num))
    intro A sub hm hp
    have s : A ⊆ Icc 0 (1/2) := fun _ h => ⟨(sub h).1.le, (sub h).2.le.trans (by norm_num)⟩
    have e : (1:ℝ)/3 ∉ A := fun h => (lt_irrefl _ (sub h).2)
    have hn : volume A ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono s)
    have hz := ENNReal.toReal_pos hp.ne' hn
    rw [ratio,Measure.real,Measure.real,formula hm,ite_eq_right e,add_zero,
      inter_eq_self_of_subset_left s,ENNReal.toReal_mul,mul_div_cancel_right₀ _ hz.ne']
    norm_num
  · apply local_ratio _ _ (Ioo (1/2) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    intro A sub hm _
    have e : (1:ℝ)/3 ∉ A := fun h => by linarith [(sub h).1]
    have eq : A ∩ Icc 0 (1/2) = ∅ := eq_empty_of_forall_notMem fun x h =>
      ((sub h.1).1.not_ge h.2.2)
    rw [ratio,Measure.real,formula hm,ite_eq_right e,eq]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Split
