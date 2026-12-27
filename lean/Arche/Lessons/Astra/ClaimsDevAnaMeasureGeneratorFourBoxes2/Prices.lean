import Mathlib
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Prices

def prices (μ : Measure ℝ) (p : ℝ → ℝ → ℝ) :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
    Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    μ (⋃ i, Ico (a i) (b i)) = ∑ i, ENNReal.ofReal (p (a i) (b i))

lemma pieces (μ : Measure ℝ) (p : ℝ → ℝ → ℝ)
    (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Ico a b) = ENNReal.ofReal (p a b)) :
    prices μ p := by
  intro n a b h₁ h₂
  rw [measure_iUnion h₂ (fun _ => measurableSet_Ico), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => h _ _ (h₁ i).1 (h₁ i).2.1 (h₁ i).2.2

def tail (A : Set ℝ) : Prop := ∃ c : ℝ, c < 1 ∧ Ico c 1 ⊆ A
open Classical in
theorem choices :
    prices (volume.restrict (Ico 0 1)) (fun a b => b-a) ∧
    (¬ ∃ μ : Measure ℝ, ∀ b ∈ Icc (0:ℝ) 1, μ (Ico 0 b) =
      if tail (Ico 0 b) then 1 else 0) ∧
    (∀ A : Set ℝ, MeasurableSet A → Measure.dirac (0:ℝ) A = if 0 ∈ A then 1 else 0) ∧
    prices ((volume.restrict (Ico 0 1)).map Real.sqrt) (fun a b => b^2-a^2) := by
  refine ⟨pieces _ _ ?_, ?_, ?_, pieces _ _ ?_⟩
  · intro a b ha _ hb
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr (Ico_subset_Ico ha hb),
      Real.volume_Ico]
  · rintro ⟨μ,h⟩
    have u := h 1 (by simp)
    rw [ite_eq_left (show tail (Ico 0 1) from ⟨0,zero_lt_one,Subset.rfl⟩)] at u
    let b (n : ℕ) := 1 - 1/((n:ℝ)+1)
    have small (n) : μ (Ico 0 (b n)) = 0 := by
      have lo : 0 ≤ b n := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
      have hi : b n < 1 := sub_lt_self _ (by positivity)
      rw [h _ ⟨lo,hi.le⟩, ite_eq_right]
      rintro ⟨c,hc,sub⟩
      exact (sub (show max c (b n) ∈ Ico c 1 from ⟨le_max_left _ _,max_lt hc hi⟩)).2.not_ge
        (le_max_right _ _)
    have cover : Ico (0:ℝ) 1 ⊆ ⋃ n, Ico 0 (b n) := by
      rintro x ⟨a,c⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr c)
      exact mem_iUnion.mpr ⟨n,a,by unfold b; linarith⟩
    exact one_ne_zero (u.symm.trans (measure_mono_null cover (measure_iUnion_null small)))
  · intro A h
    simp [Measure.dirac_apply' _ h,indicator]
  · intro a b ha hab hb
    rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Ico,
      Measure.restrict_apply (measurableSet_Ico.preimage Real.continuous_sqrt.measurable)]
    have e : Real.sqrt ⁻¹' Ico a b ∩ Ico 0 1 = Ico (a^2) (b^2) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Ico]
      constructor
      · rintro ⟨⟨l,r⟩,hx,_⟩
        have := Real.sq_sqrt hx
        constructor <;> nlinarith [Real.sqrt_nonneg x]
      · rintro ⟨l,r⟩
        have hx : 0 ≤ x := (sq_nonneg _).trans l
        have := Real.sq_sqrt hx
        exact ⟨⟨by nlinarith [Real.sqrt_nonneg x],by nlinarith [Real.sqrt_nonneg x]⟩,
          hx,by nlinarith⟩
    rw [e, Real.volume_Ico]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Prices
