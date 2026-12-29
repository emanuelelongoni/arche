import Arche.Lessons.Astra.NtExplicit1.Nonreal

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Squares
noncomputable section

open Arche.Lessons.ExplicitFormula.Zeros
open Finset

def mass (ρ : ℂ) : ℝ := (ord ρ : ℝ) / |ρ.im|^2
def wt := strip.indicator mass

lemma mass_nonneg (ρ : ℂ) : 0 ≤ mass ρ := by unfold mass; positivity

lemma positive (ρ : ℂ) : 0 ≤ wt ρ := by
  by_cases h : ρ ∈ strip
  · rw [wt,Set.indicator_of_mem h]; exact mass_nonneg ρ
  · rw [wt,Set.indicator_of_notMem h]

/-- The nonreal zeros in a bounded box form a finite set. -/
theorem gap : ∃ η : ℝ, 0 < η ∧ ∀ ρ ∈ strip, 2 * η ≤ |ρ.im| := by
  by_cases h : (box 1).Nonempty
  · obtain ⟨z,hz,hmin⟩ := exists_min_image (box 1) (fun ρ => |ρ.im|) h
    obtain ⟨s,u⟩ := memBox.mp hz
    refine ⟨|z.im| / 2,half_pos (abs_pos.mpr (Nonreal.nonreal s)),fun ρ hρ => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rcases le_total |ρ.im| 1 with a|a
    · exact hmin ρ (memBox.mpr ⟨hρ,a⟩)
    · exact u.trans a
  · refine ⟨1/2, by norm_num, fun ρ hρ => ?_⟩
    have := lt_of_not_ge (show ¬ |ρ.im| ≤ 1 from fun he => h ⟨ρ,memBox.mpr ⟨hρ,he⟩⟩)
    linarith

lemma log_estimate {r : ℝ} (hr : 1 ≤ r) : Real.log (r+2) ≤ 4 * Real.sqrt r := by
  have cmp : Real.sqrt (r+2) ≤ 2 * Real.sqrt r := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < r+2))
  rw [Real.log_sqrt (by linarith)] at h
  linarith

/-- Count a unit band using the two windows centered at j and -j. -/
lemma band {C : ℝ} (hc : 0 < C) (count : ∀ T : ℝ,
    (∑ ρ ∈ near T, (ord ρ : ℝ)) ≤ C * Real.log (|T| + 2))
    (s : Finset ℂ) (j : ℕ) (hj : 0 < j)
    (hs : ∀ ρ ∈ s, ρ ∈ strip ∧ ⌊|ρ.im|⌋₊ = j) :
    ∑ ρ ∈ s, mass ρ ≤ 8 * C * (j : ℝ)^(-3/2 : ℝ) := by
  classical
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have j0 : (0:ℝ) < j := by positivity
  have height (ρ : ℂ) (hρ : ρ ∈ s) : (j:ℝ) ≤ |ρ.im| ∧ |ρ.im| < j+1 := by
    rw [← (hs ρ hρ).2]
    exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have cov : s ⊆ near j ∪ near (-j) := by
    intro ρ hρ
    obtain ⟨lo,hi⟩ := height ρ hρ
    rw [mem_union,memNear,memNear]
    rcases le_total 0 ρ.im with h|h
    · rw [abs_of_nonneg h] at lo hi
      exact .inl ⟨(hs _ hρ).1,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rw [abs_of_nonpos h] at lo hi
      exact .inr ⟨(hs _ hρ).1,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have num : ∑ ρ ∈ s, (ord ρ : ℝ) ≤ 8 * C * Real.sqrt j := by
    have a := count j
    have b := count (-j)
    rw [abs_neg] at b
    rw [abs_of_pos j0] at a b
    calc
      _ ≤ ∑ ρ ∈ near j ∪ near (-j), (ord ρ : ℝ) :=
        sum_le_sum_of_subset_of_nonneg cov (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ near j, (ord ρ : ℝ) + ∑ ρ ∈ near (-j), (ord ρ : ℝ) := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (log_estimate j1) hc.le]
  calc
    _ ≤ ∑ ρ ∈ s, (ord ρ : ℝ) / (j:ℝ)^2 := by
      exact sum_le_sum fun ρ hρ => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by positivity) (pow_le_pow_left₀ j0.le (height ρ hρ).1 _)
    _ ≤ 8 * C * Real.sqrt j / (j:ℝ)^2 := by rw [← sum_div]; gcongr
    _ = _ := by
      rw [show (-3/2:ℝ) = 1/2 - 2 by norm_num,Real.rpow_sub j0,
        Real.rpow_two,Real.sqrt_eq_rpow,mul_div_assoc]

/-- The reciprocal squares of the heights are summable with multiplicities.
Separate the band of height less than one before using the p-series. -/
theorem finite : Summable wt := by
  classical
  obtain ⟨C,hc,count,_,_⟩ := zerosControl
  let major (j : ℕ) := 8 * C * (j:ℝ)^(-3/2:ℝ)
  have summ : Summable major :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left _
  refine summable_of_sum_le (c := (∑ ρ ∈ box 1, mass ρ) + ∑' j, major j) positive ?_
  intro S
  rw [wt,Finset.sum_indicator_eq_sum_filter]
  let s := S.filter (· ∈ strip)
  let ht (ρ : ℂ) := ⌊|ρ.im|⌋₊
  let t := s.filter (fun ρ => ¬ ht ρ = 0)
  rw [← sum_filter_add_sum_filter_not s (fun ρ => ht ρ = 0)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun ρ _ _ => mass_nonneg ρ)
    intro ρ hρ
    obtain ⟨h,h0⟩ := mem_filter.mp hρ
    have l := Nat.lt_floor_add_one |ρ.im|
    change ⌊|ρ.im|⌋₊ = 0 at h0
    rw [h0] at l
    exact memBox.mpr ⟨(mem_filter.mp h).2,by simpa using l.le⟩
  · have maps : ∀ ρ ∈ t, ht ρ ∈ t.image ht := fun _ h => mem_image_of_mem ht h
    change ∑ ρ ∈ t, mass ρ ≤ _
    rw [← sum_fiberwise_of_maps_to maps]
    refine le_trans (sum_le_sum ?_) (summ.sum_le_tsum (t.image ht) (fun j _ => ?_))
    · intro j hj
      obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp hj
      apply band hc count _ _ (Nat.pos_of_ne_zero (mem_filter.mp hρ).2)
      intro z hz
      obtain ⟨h,e⟩ := mem_filter.mp hz
      exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,e⟩
    · unfold major
      positivity

end
end Arche.Lessons.Astra.NtExplicit1.Squares
