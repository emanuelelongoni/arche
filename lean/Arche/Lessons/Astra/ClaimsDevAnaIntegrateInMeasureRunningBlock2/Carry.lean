import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Carry

open MeasureTheory Set

noncomputable def block (a b : ℝ) := (Ioo 0 b).indicator (fun _ => a)

noncomputable def tail (f : ℝ → ℝ) (M : ℝ) :=
  ∫ x in Icc (0:ℝ) 1 ∩ {x | M < |f x|}, |f x|

def Little (f : ℕ → ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → tail (f n) M < ε

lemma area {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ 1) :
    tail (block a b) M = if M < a then b*a else 0 := by
  let s := Icc (0:ℝ) 1 ∩ {x | M < |block a b x|}
  have he : (fun x => |block a b x|) = (Ioo 0 b).indicator (fun _ => a) := by
    funext x
    by_cases hx : x ∈ Ioo 0 b <;> simp [block,indicator,hx,abs_of_nonneg ha]
  rw [tail,he,integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real,
    Measure.restrict_apply measurableSet_Ioo]
  change (volume (Ioo 0 b ∩ s)).toReal • a = _
  split
  next hm =>
    have hsub : Ioo 0 b ⊆ s := by
      intro x hx
      exact ⟨⟨hx.1.le,hx.2.le.trans h⟩,by
        change M < |block a b x|
        simpa [block,hx,abs_of_nonneg ha] using hm⟩
    rw [inter_eq_left.mpr hsub,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hb,smul_eq_mul]
  next hm =>
    have hdis : Ioo 0 b ∩ s = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,_,hx'⟩
      change M < |block a b x| at hx'
      exact hm (by simpa [block,hx,abs_of_nonneg ha] using hx')
    simp [hdis]

lemma light (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ n → 1 ≤ a n) :
    Little (fun n => block (a n) (1 / (a n)^2)) := by
  intro ε he
  refine ⟨1/ε,fun n hn => ?_⟩
  have h := ha n hn
  have hp : 0 < a n := by linarith
  rw [area hp.le (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))]
  split
  next hm =>
    rw [show 1 / (a n)^2 * a n = 1 / a n by field_simp]
    exact (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hm)
  exact he

theorem which_carry_little :
    ¬ Little (fun n => block n (1 / n)) ∧
    Little (fun n => block (Real.sqrt n) (1 / n)) ∧
    Little (fun n => block n (1 / (n:ℝ)^2)) ∧
    Little (fun n x => 5 * Real.sin ((n:ℝ)^2*x)) := by
  refine ⟨?_,?_,light (fun n => n) (by intro n hn; exact_mod_cast hn),?_⟩
  · intro hl
    obtain ⟨M,hM⟩ := hl 1 one_pos
    obtain ⟨n,hn⟩ := exists_nat_gt (max M 1)
    obtain ⟨hm,hp⟩ := max_lt_iff.mp hn
    have hk : 1 ≤ n := by exact_mod_cast hp.le
    specialize hM n hk
    rw [area (by positivity) (by positivity) ((div_le_one (by positivity)).mpr hp.le),
      ite_eq_left hm,div_mul_cancel₀ _ (by positivity)] at hM
    exact lt_irrefl _ hM
  · simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
      light (fun n => Real.sqrt n) (by
        intro n hn
        exact Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  · intro ε he
    refine ⟨5,fun n _ => ?_⟩
    have eq : {x : ℝ | 5 < |5 * Real.sin ((n:ℝ)^2*x)|} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x
      rw [mem_ofPred_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
      exact not_lt.mpr (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _))
    rw [tail,eq,inter_empty,setIntegral_empty]; exact he

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Carry
