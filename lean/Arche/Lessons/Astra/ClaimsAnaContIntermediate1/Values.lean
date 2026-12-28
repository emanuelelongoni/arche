import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Values
noncomputable section

open Set

theorem which_values :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 2) → f 0 = -1 → f 2 = 3 →
      ∃ x ∈ Icc (0:ℝ) 2, f x = 0) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, f x ≠ 2) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f {x | x ≠ 0} ∧ f (-1) = -1 ∧ f 1 = 1 ∧
      ∀ x ≠ 0, f x ≠ 0) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → MapsTo f (Icc 0 1) (Icc 0 1) →
      ∃ x ∈ Icc (0:ℝ) 1, f x = x^2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f h a b
    exact intermediate_value_Icc (by norm_num) h (show (0:ℝ) ∈ Icc (f 0) (f 2) by
      norm_num [a,b])
  · exact ⟨id,continuousOn_id,rfl,rfl,fun x hx => ne_of_lt (hx.2.trans_lt (by norm_num))⟩
  · refine ⟨fun x => x / |x|,continuousOn_id.div continuousOn_id.abs
      (fun x hx => abs_ne_zero.mpr hx),by norm_num,by norm_num,?_⟩
    exact fun x hx => div_ne_zero hx (abs_ne_zero.mpr hx)
  · intro f h m
    have e : ContinuousOn (fun x => f x - x^2) (Icc 0 1) := h.sub (continuousOn_id.pow 2)
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one e
      (show (0:ℝ) ∈ Icc (f 1 - 1^2) (f 0 - 0^2) by
        constructor
        · simpa using (m (right_mem_Icc.mpr zero_le_one)).2
        · simpa using (m (left_mem_Icc.mpr zero_le_one)).1)
    exact ⟨x,hx,sub_eq_zero.mp he⟩

theorem two_functions (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : f 0 < g 0) (k : g 1 < f 1) :
    ∃ x ∈ Ioo (0:ℝ) 1, f x = g x := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Ioo zero_le_one (hf.sub hg)
    (show (0:ℝ) ∈ Ioo (f 0 - g 0) (f 1 - g 1) from ⟨sub_neg.mpr h, sub_pos.mpr k⟩)
  exact ⟨x,hx,sub_eq_zero.mp e⟩

theorem no_change :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (1/2:ℝ) ∈ Icc (0:ℝ) 1 ∧ f (1/2) = 0 := by
  exact ⟨fun x => (2*x-1)^2,by fun_prop,by norm_num,by norm_num,by norm_num,by norm_num⟩

def data (f : ℝ → ℝ) :=
  ContinuousOn f (Icc 0 5) ∧ f 0 = 1 ∧ f 1 = -2 ∧ f 2 = 3 ∧
    f 3 = 1 ∧ f 4 = -1 ∧ f 5 = -4

/-- Linear interpolation written as a sum of changes of slope. -/
def polygon (x : ℝ) : ℝ :=
  1 - 3*x + 8*max (x-1) 0 - 7*max (x-2) 0 - max (x-4) 0

theorem six_values :
    (∀ f, data f → ∃ a ∈ Ioo (0:ℝ) 1, ∃ b ∈ Ioo (1:ℝ) 2, ∃ c ∈ Ioo (3:ℝ) 4,
      f a = 0 ∧ f b = 0 ∧ f c = 0) ∧
    (data polygon ∧ {x ∈ Icc (0:ℝ) 5 | polygon x = 0} = {1/3,7/5,7/2}) := by
  refine ⟨?_,?_,?_⟩
  · rintro f ⟨h,h0,h1,h2,h3,h4,_⟩
    obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo' zero_le_one
      (h.mono (Icc_subset_Icc le_rfl (by norm_num : (1:ℝ) ≤ 5)))
      (show (0:ℝ) ∈ Ioo (f 1) (f 0) by norm_num [h0,h1])
    obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
      (h.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      (show (0:ℝ) ∈ Ioo (f 1) (f 2) by norm_num [h1,h2])
    obtain ⟨c,hc,ec⟩ := intermediate_value_Ioo' (by norm_num : (3:ℝ) ≤ 4)
      (h.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      (show (0:ℝ) ∈ Ioo (f 4) (f 3) by norm_num [h3,h4])
    exact ⟨a,ha,b,hb,c,hc,ea,eb,ec⟩
  · refine ⟨by unfold polygon; fun_prop,?_⟩
    norm_num [polygon,max_def]
  · ext x
    simp only [mem_ofPred_eq,mem_Icc,mem_insert_iff,mem_singleton_iff,polygon,max_def]
    split_ifs <;> grind

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Values
