import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins3.Sets
open Set MeasureTheory Filter Topology

def E (f s : ℝ → ℝ) (c : ℝ) := {x ∈ Ioc (0 : ℝ) 1 | c * s x ≤ f x}

noncomputable def step (x : ℝ) : ℝ := if x ≤ 1/16 then 4 else if x ≤ 1/4 then 2 else 1

def ramp (n : ℕ) (c : ℝ) := E (fun x => min 1 (n*x)) (fun _ => 1) c

lemma ramp_eq (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c) (h : c ≤ 1) :
    ramp n c = Icc (c/n) 1 := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  ext x
  simp only [ramp, E, mem_ofPred_eq, mem_Ioc, mul_one, le_min_iff, mem_Icc,
    div_le_iff₀ pos, mul_comm x (n : ℝ)]
  exact ⟨fun p => ⟨p.2.2,p.1.2⟩, fun p =>
    ⟨⟨lt_of_lt_of_le (div_pos hc pos) ((div_le_iff₀ pos).mpr (by rw [mul_comm]; exact p.1)),p.2⟩,h,p.1⟩⟩

lemma bounds (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    step x ≤ 4 ∧ step x ≤ 1 / Real.sqrt x := by
  have pos := Real.sqrt_pos.2 hx.1
  rw [le_div_iff₀ pos]
  unfold step
  split_ifs with h k
  · have := Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 1/4 ∧ x ≤ (1/4)^2 by constructor <;> linarith)
    constructor <;> linarith
  · have := Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 1/2 ∧ x ≤ (1/2)^2 by constructor <;> linarith)
    constructor <;> linarith
  · have := Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 1 ∧ x ≤ 1^2 by simpa using hx.2)
    constructor <;> linarith

theorem certificate (c : ℝ) (hc : 0 < c) (h : c ≤ 1) :
    (∀ n : ℕ, 0 < n → E (fun _ => 1 - 1/(n : ℝ)) (fun _ => 1) 1 = ∅) ∧
    (c < 1 → ∀ n : ℕ, 1/(1-c) ≤ n →
      E (fun _ => 1 - 1/(n : ℝ)) (fun _ => 1) c = Ioc 0 1) ∧
    (∀ n : ℕ, 0 < n → ramp n c = Icc (c/n) 1 ∧ ramp n c ≠ Ioc 0 1) ∧
    Tendsto (fun n => volume.real (ramp n c)) atTop (𝓝 1) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, step x ≤ 1 / Real.sqrt x) ∧
    ∀ n : ℕ, 4*c ≤ n →
      E (fun x => min (n : ℝ) (1 / Real.sqrt x)) step c = Ioc 0 1 := by
  refine ⟨?_,?_,?_,?_,fun x hx => (bounds x hx).2,?_⟩
  · intro n hn
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have := hx.2
    have hp : (0 : ℝ) < 1/n := by positivity
    linarith
  · intro lt n hn
    have hp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    have he := (div_le_iff₀ (sub_pos.mpr lt)).mp hn
    have hb : 1/(n : ℝ) ≤ 1-c := (div_le_iff₀ hp).mpr (by linarith)
    exact Set.ext fun x => ⟨fun hx => hx.1,fun hx => ⟨hx,by linarith⟩⟩
  · intro n hn
    rw [ramp_eq n hn c hc h]
    refine ⟨rfl,fun eq => ?_⟩
    have hp : (0 : ℝ) < c/n := by positivity
    have h1 : c/(n : ℝ) ≤ 1 := div_le_self hc.le (by exact_mod_cast hn) |>.trans h
    have hx : c/(n : ℝ)/2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [← eq] at hx
    linarith [hx.1]
  · have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [ramp_eq n hn c hc h, Real.volume_real_Icc, max_eq_left]
    exact sub_nonneg.mpr ((div_le_self hc.le (by exact_mod_cast hn)).trans h)
  · intro n hn
    refine Set.ext fun x => ⟨fun hx => hx.1,fun hx => ⟨hx,le_min ?_ ?_⟩⟩
    · nlinarith [(bounds x hx).1]
    · exact (mul_le_of_le_one_left (by unfold step; split_ifs <;> norm_num) h).trans (bounds x hx).2

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins3.Sets
