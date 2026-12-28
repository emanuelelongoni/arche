import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Examples
open Set Real

def fractions : Set ℝ := {x | x ∈ Icc (1 : ℝ) 2 ∧ ∃ q : ℚ, (q : ℝ) = x}

theorem words :
    (let D := {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ x ≠ 0}
     let f := fun x : ℝ => 1 / x
     ContinuousOn f D ∧ f (-1) = -1 ∧ f 1 = 1 ∧ ∀ x ∈ D, f x ≠ 0) ∧
    (let g := fun x : ℝ => x ^ 2
     ContinuousOn g fractions ∧ g 1 = 1 ∧ g 2 = 4 ∧ ∀ x ∈ fractions, g x ≠ 2) ∧
    ¬ IsConnected fractions := by
  have skip : ∀ x ∈ fractions, x ^ 2 ≠ 2 := by
    rintro x ⟨hx, q, rfl⟩ h
    apply irrational_sqrt_two.ne_rat q
    rw [← h, Real.sqrt_sq (show 0 ≤ (q : ℝ) by linarith [hx.1])]
  have hc : ContinuousOn (fun x : ℝ => x ^ 2) fractions := by fun_prop
  refine ⟨⟨continuousOn_const.div continuousOn_id (fun _ hx => hx.2),
      by norm_num, by norm_num, fun _ hx => div_ne_zero one_ne_zero hx.2⟩,
    ⟨hc, by norm_num, by norm_num, skip⟩, ?_⟩
  intro h
  have h1 : (1 : ℝ) ∈ fractions := ⟨by norm_num, 1, by simp⟩
  have h2 : (2 : ℝ) ∈ fractions := ⟨by norm_num, 2, by norm_num⟩
  obtain ⟨x, hx, he⟩ := h.isPreconnected.intermediate_value h1 h2 hc
    (show (2 : ℝ) ∈ Icc (1 ^ 2) (2 ^ 2) by norm_num)
  exact skip x hx he


def step (x : ℝ) : ℝ := if x < 1 then 0 else 1

def cut : Set ℚ := {q | q ∈ Icc (1 : ℚ) 2 ∧ q ^ 2 ≤ 2}

theorem bench :
    (step 0 = 0 ∧ step 2 = 1 ∧ step 1 = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 2, step x ≠ 1/2) ∧
      IsLUB {x ∈ Icc (0 : ℝ) 2 | step x ≤ 1/2} 1) ∧
    (1 ∈ cut ∧ BddBelow cut ∧ BddAbove cut ∧ ¬ ∃ s : ℚ, IsLUB cut s) := by
  constructor
  · refine ⟨by norm_num [step], by norm_num [step], by norm_num [step], ?_, ?_⟩
    · intro x _
      unfold step
      split <;> norm_num
    · have hset : {x ∈ Icc (0 : ℝ) 2 | step x ≤ 1/2} = Ico 0 1 := by
        ext x
        simp only [mem_ofPred_eq, mem_Icc, mem_Ico, step]
        split <;> constructor <;> intro h <;> simp_all <;> linarith
      rw [hset]
      exact isLUB_Ico zero_lt_one
  have h1 : (1 : ℚ) ∈ cut := by norm_num [cut]
  refine ⟨h1, ⟨1, fun _ h => h.1.1⟩, ⟨2, fun _ h => h.1.2⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hlow : (1 : ℝ) ≤ s := by exact_mod_cast hs.1 h1
  have hhigh : √2 < (2 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  rcases lt_or_gt_of_ne (irrational_sqrt_two.ne_rat s) with h | h
  · obtain ⟨q, hq, hqs⟩ := exists_rat_btwn h
    have hu : q ∈ upperBounds cut := by
      intro r hr
      have hsq : (r : ℝ) ^ 2 ≤ 2 := by exact_mod_cast hr.2
      have hrq : (r : ℝ) ≤ q := (Real.le_sqrt_of_sq_le hsq).trans hq.le
      exact_mod_cast hrq
    exact hqs.not_ge (by exact_mod_cast hs.2 hu)
  · obtain ⟨q, hsq, hq⟩ := exists_rat_btwn h
    have hlo := hlow.trans hsq.le
    have hhi := hq.le.trans hhigh.le
    have hsq2 := (Real.lt_sqrt (show (0 : ℝ) ≤ q by linarith)).1 hq
    have hm : q ∈ cut := ⟨⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩,
      by exact_mod_cast hsq2.le⟩
    exact hsq.not_ge (by exact_mod_cast hs.1 hm)


/-- Real division by zero gives the chosen value at zero. -/
def wave (x : ℝ) : ℝ := Real.sin (1 / x)

private theorem attain {c δ : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hd : 0 < δ) :
    ∃ x ∈ Ioo (0 : ℝ) δ, wave x = c := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / δ - Real.arcsin c) / (2 * π))
  let t := Real.arcsin c + n * (2 * π)
  have ht : 1 / δ < t := by
    unfold t
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).1 hn]
  have hp := lt_trans (by positivity : 0 < 1 / δ) ht
  refine ⟨1 / t, ⟨by positivity, (div_lt_iff₀ hp).2 ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hd).1 ht
  · simp only [wave, one_div, inv_inv, t, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin' hc]

theorem sine :
    wave 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → wave x = Real.sin (1 / x)) ∧
    (∀ a b : ℝ, a < b → ∀ c ∈ uIcc (wave a) (wave b), ∃ x ∈ Icc a b, wave x = c) ∧
    ¬ ContinuousAt wave 0 := by
  have hz : wave 0 = 0 := by simp [wave]
  refine ⟨hz, fun _ _ => rfl, ?_, ?_⟩
  · intro a b hab c hc
    by_cases h : (0 : ℝ) ∈ Icc a b
    · have hbound (x : ℝ) : wave x ∈ Icc (-1 : ℝ) 1 :=
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      have hcc : c ∈ Icc (-1 : ℝ) 1 := by
        rcases mem_uIcc.mp hc with h' | h'
        · exact ⟨(hbound a).1.trans h'.1, h'.2.trans (hbound b).2⟩
        · exact ⟨(hbound b).1.trans h'.1, h'.2.trans (hbound a).2⟩
      by_cases hb : 0 < b
      · obtain ⟨x, hx, he⟩ := attain hcc hb
        exact ⟨x, ⟨h.1.trans hx.1.le, hx.2.le⟩, he⟩
      · have hn : -c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hcc.2], by linarith [hcc.1]⟩
        obtain ⟨x, hx, he⟩ := attain hn (show 0 < -a by linarith)
        refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1, h.2]⟩, ?_⟩
        simp only [wave, div_neg, Real.sin_neg] at he ⊢
        rw [he, neg_neg]
    · have hc' : ContinuousOn wave (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id (fun x hx he => h (he ▸ hx)))
      simpa only [uIcc_of_le hab.le, mem_image] using intermediate_value_uIcc hc' hc
  · intro ht
    obtain ⟨δ, hd, he⟩ := Metric.continuousAt_iff.mp ht 1 one_pos
    obtain ⟨x, hx, hw⟩ := attain (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) hd
    have hh := he (x := x) (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)
    norm_num [hw, hz, Real.dist_eq] at hh

end Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Examples

