import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Intervals
open Shared Set
lemma ends {a b c d : ℝ} (ns : ¬ Signed a b c d) :
    a+d ≠ b+c ∧ |a-d| ≠ |b-c| ∧ a+d ≠ |b-c| ∧ |a-d| ≠ b+c := by
  have h (x y z : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
      (hz : z = 1 ∨ z = -1) : x*a + y*b + z*c ≠ d :=
    fun e => ns ⟨x,y,z,hx,hy,hz,e⟩
  have h0 := h (1) (1) (1) (by simp) (by simp) (by simp)
  have h1 := h (1) (1) (-1) (by simp) (by simp) (by simp)
  have h2 := h (1) (-1) (1) (by simp) (by simp) (by simp)
  have h3 := h (1) (-1) (-1) (by simp) (by simp) (by simp)
  have h4 := h (-1) (1) (1) (by simp) (by simp) (by simp)
  have h5 := h (-1) (1) (-1) (by simp) (by simp) (by simp)
  have h6 := h (-1) (-1) (1) (by simp) (by simp) (by simp)
  have h7 := h (-1) (-1) (-1) (by simp) (by simp) (by simp)
  simp only [one_mul,neg_mul] at *
  rw [abs_eq_max_neg,abs_eq_max_neg]
  grind

theorem grashof {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) :
    (Icc |a-d| (a+d) ⊆ Icc |b-c| (b+c) ∨ Icc |b-c| (b+c) ⊆ Icc |a-d| (a+d)) ↔
      2 * (max (max a d) (max b c) + min (min a d) (min b c)) < a+b+c+d := by
  rw [Icc_subset_Icc_iff (abs_le.mpr (by constructor <;> linarith)),
    Icc_subset_Icc_iff (abs_le.mpr (by constructor <;> linarith))]
  obtain ⟨hu,hl,_,_⟩ := ends ns
  rw [abs_eq_max_neg,abs_eq_max_neg] at hl ⊢
  grind

lemma distances (p : ℂ) {c : ℝ} (hc : 0 < c) :
    Set.range (fun z : Circle => ‖p - (c : ℂ)*z.val‖) = Icc |‖p‖-c| (‖p‖+c) := by
  have cn : ‖(c:ℂ)‖ = c := by simp [abs_of_pos hc]
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    have h := abs_norm_sub_norm_le p ((c:ℂ)*z.val)
    have g := norm_sub_le p ((c:ℂ)*z.val)
    simp only [norm_mul,cn,Circle.norm_coe,mul_one] at h g
    exact ⟨h,g⟩
  obtain ⟨z,hz⟩ : ∃ z : Circle, p = (‖p‖:ℂ)*z.val := by
    by_cases h : p = 0
    · exact ⟨1,by simp [h]⟩
    have hn : 0 < ‖p‖ := norm_pos_iff.mpr h
    refine ⟨⟨p / (‖p‖:ℂ), ?_⟩,?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      simp [norm_div, div_self hn.ne']
    · change p = _ * (p / (‖p‖:ℂ))
      field_simp
  apply (isPreconnected_range (f := fun z : Circle => ‖p - (c : ℂ)*z.val‖) (by fun_prop)).Icc_subset
  · refine ⟨z,?_⟩
    dsimp only
    conv_lhs => arg 1; lhs; rw [hz]
    rw [← sub_mul,norm_mul,Circle.norm_coe,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  · refine ⟨-z,?_⟩
    dsimp only
    conv_lhs => arg 1; lhs; rw [hz]
    rw [Circle.coe_neg,mul_neg,sub_neg_eq_add,← add_mul,norm_mul,Circle.norm_coe,mul_one,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem rotation {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ t, ∃ u, G a c d t u = b^2) ↔ Icc |a-d| (a+d) ⊆ Icc |b-c| (b+c) := by
  have h := distances (d:ℂ) ha
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,abs_sub_comm d a,add_comm d a] at h
  rw [← h,Set.range_subset_iff]
  have ex := Circle.exp_surjective
  rw [← ex.forall]
  apply forall_congr'
  intro t
  let p := (a:ℂ)*(Circle.exp t).val-d
  rw [norm_sub_rev]
  change _ ↔ ‖p‖ ∈ _
  have e : (∃ u, G a c d t u = b^2) ↔
      b ∈ Set.range (fun z : Circle => ‖p - (c : ℂ)*z.val‖) := by
    rw [Set.mem_range,← ex.exists]
    apply exists_congr
    intro u
    dsimp only [p]
    rw [← G_exp,sub_sub,sq_eq_sq₀ (norm_nonneg _) hb.le]
  rw [e,distances _ hc]
  simp only [Set.mem_Icc,abs_le]
  grind
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Intervals
