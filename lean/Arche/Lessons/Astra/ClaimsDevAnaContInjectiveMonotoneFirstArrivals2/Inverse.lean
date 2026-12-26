import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Inverse

open Set Function

def Back (f : ℝ → ℝ) (s : Set ℝ) := ContinuousOn (invFunOn f s) (f '' s)

private lemma interval {s : Set ℝ} (hs : OrdConnected s) {f : ℝ → ℝ}
    (hf : StrictMonoOn f s) : Back f s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have low : ∃ d > 0, ∀ y ∈ s, f x - f y < d → x - ε < y := by
    by_cases h : x - ε ∈ s
    · refine ⟨f x - f (x - ε), sub_pos.mpr (hf h hx (by linarith)), ?_⟩
      intro y hy he
      exact (hf.lt_iff_lt h hy).mp (by linarith)
    · refine ⟨1, one_pos, fun y hy _ => ?_⟩
      by_contra! hle
      exact h (hs.out hy hx ⟨hle, by linarith⟩)
  have high : ∃ d > 0, ∀ y ∈ s, f y - f x < d → y < x + ε := by
    by_cases h : x + ε ∈ s
    · refine ⟨f (x + ε) - f x, sub_pos.mpr (hf hx h (by linarith)), ?_⟩
      intro y hy he
      exact (hf.lt_iff_lt hy h).mp (by linarith)
    · refine ⟨1, one_pos, fun y hy _ => ?_⟩
      by_contra! hle
      exact h (hs.out hx hy ⟨by linarith, hle⟩)
  obtain ⟨d,hd,lo⟩ := low
  obtain ⟨e,he,hi⟩ := high
  refine ⟨min d e, lt_min hd he, ?_⟩
  rintro _ ⟨y,hy,rfl⟩ hlt
  rw [Real.dist_eq, abs_lt] at hlt
  rw [hf.injOn.leftInvOn_invFunOn hx, hf.injOn.leftInvOn_invFunOn hy, Real.dist_eq, abs_lt]
  constructor
  · linarith [lo y hy (by linarith [min_le_left d e])]
  · linarith [hi y hy (by linarith [min_le_right d e])]

theorem what_is_sure_of_the_inverse :
    (∀ f : ℝ → ℝ, StrictMonoOn f (Icc 0 1) → InjOn f (Icc 0 1) ∧ Back f (Icc 0 1)) ∧
    ∃ f : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧ ¬ OrdConnected (f '' Icc 0 1) ∧
      ¬ ContinuousOn f (Icc 0 1) := by
  refine ⟨fun _ hf => ⟨hf.injOn, interval ordConnected_Icc hf⟩, ?_⟩
  let f : ℝ → ℝ := fun x => if x < 1 then x else 2
  have miss : (1 : ℝ) ∉ f '' Icc 0 1 := by
    rintro ⟨x,_,hx⟩
    unfold f at hx
    split at hx <;> linarith
  have bet : (1 : ℝ) ∈ Icc (f 0) (f 1) := by norm_num [f]
  refine ⟨f, ?_, ?_, fun h => miss (intermediate_value_Icc zero_le_one h bet)⟩
  · intro x hx y hy hxy
    simp only [f]
    split_ifs <;> linarith [hy.2]
  · intro h
    exact miss (h.out (mem_image_of_mem f (left_mem_Icc.mpr zero_le_one))
      (mem_image_of_mem f (right_mem_Icc.mpr zero_le_one)) bet)

noncomputable def torn : ℝ → ℝ := fun x => if x < 3/2 then x else x-1

def gap : Set ℝ := Ico 0 1 ∪ Icc 2 3

private lemma torn_inc : StrictMonoOn torn gap := by
  intro x hx y hy hxy
  simp only [gap, mem_union, mem_Ico, mem_Icc] at hx hy
  unfold torn
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> split_ifs <;> linarith

private lemma torn_cont : ContinuousOn torn gap := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rcases hx with hx | hx
  · apply (continuousAt_id (x := x)).congr
    filter_upwards [gt_mem_nhds (show x < 3/2 by linarith [hx.2])] with y hy
    exact (ite_eq_left hy).symm
  · apply (show ContinuousAt (fun y : ℝ => y - 1) x by fun_prop).congr
    filter_upwards [lt_mem_nhds (show 3/2 < x by linarith [hx.1])] with y hy
    exact (ite_eq_right (not_lt.mpr hy.le)).symm

private lemma torn_jump : ¬ Back torn gap := by
  intro h
  have two : (2 : ℝ) ∈ gap := by norm_num [gap]
  have cont := h (torn 2) (mem_image_of_mem torn two)
  obtain ⟨d,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp cont 1 one_pos
  obtain ⟨x,hx,hx'⟩ := exists_between (show max (1 - d) 0 < (1 : ℝ) by
    exact max_lt (by linarith) one_pos)
  have xg : x ∈ gap := Or.inl ⟨le_of_lt (max_lt_iff.mp hx).2,hx'⟩
  have lt : dist (torn x) (torn 2) < d := by
    rw [Real.dist_eq, abs_lt]
    simp only [torn, ite_eq_left (show x < 3/2 by linarith), ite_eq_right (show ¬(2:ℝ) < 3/2 by norm_num)]
    constructor <;> linarith [(max_lt_iff.mp hx).1]
  have bad := hδ (mem_image_of_mem torn xg) lt
  rw [torn_inc.injOn.leftInvOn_invFunOn xg, torn_inc.injOn.leftInvOn_invFunOn two,
    Real.dist_eq, abs_lt] at bad
  linarith

def Good (f : ℝ → ℝ) (s : Set ℝ) := ContinuousOn f s ∧ StrictMonoOn f s

theorem where_the_way_back_tears :
    (Good (fun x => x ^ 3) univ ∧ Back (fun x => x ^ 3) univ) ∧
    (Good (fun x => x / (1 - x)) (Ico 0 1) ∧ Back (fun x => x / (1 - x)) (Ico 0 1)) ∧
    (Good torn gap ∧ ¬ Back torn gap) ∧
    (Good id (Icc 0 1 ∪ Icc 2 3) ∧ Back id (Icc 0 1 ∪ Icc 2 3)) := by
  have cube : StrictMonoOn (fun x : ℝ => x ^ 3) univ :=
    (Odd.strictMono_pow (by decide : Odd 3)).strictMonoOn univ
  have frac : StrictMonoOn (fun x : ℝ => x / (1-x)) (Ico 0 1) := by
    intro x hx y hy hxy
    rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
    linarith
  refine ⟨⟨⟨by fun_prop, cube⟩, interval ordConnected_univ cube⟩,
    ⟨⟨?_, frac⟩, interval ordConnected_Ico frac⟩,
    ⟨⟨torn_cont, torn_inc⟩, torn_jump⟩, ⟨⟨continuousOn_id, strictMonoOn_id⟩, ?_⟩⟩
  · exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => (sub_pos.mpr hx.2).ne')
  · apply continuousOn_id.congr
    rintro _ ⟨x,hx,rfl⟩
    exact (strictMono_id.strictMonoOn (Icc (0:ℝ) 1 ∪ Icc 2 3)).injOn.leftInvOn_invFunOn hx

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Inverse
