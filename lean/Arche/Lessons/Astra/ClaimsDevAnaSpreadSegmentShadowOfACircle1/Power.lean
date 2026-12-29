import Mathlib

open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Power

def F (k x : ℝ) := (1+x)^(-k) + (2*x)^(-k) - (1-x)^(-k)
def square (x : ℝ) := 1/(1+x)^2 + 1/(4*x^2) - 1/(1-x)^2

private lemma decreases {k : ℝ} (hk : 1 ≤ k) : StrictAntiOn (F k) (Ioo 0 1) := by
  intro x hx y hy xy
  have hn : -k < 0 := by linarith
  unfold F
  exact sub_lt_sub
    (add_lt_add (rpow_lt_rpow_of_neg (by linarith [hx.1]) (by linarith) hn)
      (rpow_lt_rpow_of_neg (by linarith [hx.1]) (by linarith) hn))
    (rpow_lt_rpow_of_neg (by linarith [hy.2]) (by linarith) hn)

private lemma left (k : ℝ) : 0 < F k (1/3) := by
  unfold F
  rw [show (1:ℝ)-1/3 = 2*(1/3) by norm_num, add_sub_cancel_right]
  positivity

private lemma right {k x : ℝ} (hk : 1 ≤ k) (hx : x ∈ Ioo (0:ℝ) 1)
    (large : 2 ≤ (2*x/(1-x))^k) : F k x < 0 := by
  have h1 := hx.1
  have h2 := hx.2
  have hp : 0 < 1-x := by linarith
  have p := rpow_lt_rpow_of_neg (by linarith : 0 < 2*x)
    (by linarith : 2*x < 1+x) (by linarith : -k < 0)
  rw [div_rpow (by positivity) (by linarith), le_div_iff₀ (by positivity : 0 < (1-x)^k)] at large
  unfold F
  refine lt_of_lt_of_le (b := (2*x)^(-k) + (2*x)^(-k) - (1-x)^(-k)) (by linarith) ?_
  rw [rpow_neg (by positivity : 0 ≤ 2*x), rpow_neg (by linarith : 0 ≤ 1-x)]
  field_simp
  linarith

private lemma roots {k : ℝ} (hk : 1 ≤ k) : ∃! x, x ∈ Ioo 0 1 ∧ F k x = 0 := by
  have r : F k (1/2) < 0 := by
    apply right hk (by constructor <;> norm_num)
    norm_num
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk
  have c : ContinuousOn (F k) (Icc (1/3) (1/2)) := by
    intro x hx
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 2*x := by linarith [hx.1]
    have d : 0 < 1-x := by linarith [hx.2]
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := positivity)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' (by norm_num) c (show (0:ℝ) ∈ _ from ⟨r.le,(left k).le⟩)
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ⟨x,⟨hi,eq⟩,fun y hy => (decreases hk).injOn hy.1 hi (hy.2.trans eq.symm)⟩

theorem certificate :
    StrictAntiOn square (Ioo 0 1) ∧ 0 < square (1/3) ∧ square (1/√5) < 0 ∧
    (∀ k : ℝ, 1 ≤ k → ∃! x, x ∈ Ioo 0 1 ∧ F k x = 0) ∧
    ∀ x : ℝ → ℝ, (∀ k, 1 ≤ k → x k ∈ Ioo 0 1 ∧ F k (x k) = 0) →
      Tendsto x atTop (𝓝 (1/3)) := by
  have anti : StrictAntiOn square (Ioo 0 1) := by
    have eq (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : F 2 x = square x := by
      unfold F square
      have a := hx.1
      rw [rpow_neg (by positivity : 0 ≤ 1+x),rpow_neg (by positivity : 0 ≤ 2*x),
        rpow_neg (by linarith [hx.2] : 0 ≤ 1-x)]
      norm_num [rpow_two,mul_pow,one_div]
    intro x hx y hy h
    rw [← eq x hx,← eq y hy]
    exact decreases (by norm_num) hx hy h
  refine ⟨anti,by norm_num [square],?_,fun k hk => roots hk,?_⟩
  · have h : 2 < √5 ∧ √5 < 5/2 := by
      constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5), sqrt_nonneg 5]
    apply lt_trans (anti (a := 2/5) (by constructor <;> norm_num)
      ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < √5)).mpr (by linarith)⟩
      ((lt_div_iff₀ (by positivity : 0 < √5)).mpr (by linarith)))
    norm_num [square]
  · intro x hx
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
      obtain ⟨hi,eq⟩ := hx k hk
      apply ha.trans
      by_contra! h
      have := (decreases hk).antitoneOn hi (show 1/3 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num) h
      linarith [left k]
    · intro b hb
      by_cases h : b < 1
      · let c := 2*b/(1-b)
        have hc : 1 < c := (lt_div_iff₀ (by linarith : 0 < 1-b)).mpr (by linarith)
        have hl := log_pos hc
        filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/log c)] with k hk hlarge
        obtain ⟨hi,eq⟩ := hx k hk
        have e : 2 ≤ c^k := by
          rw [rpow_def_of_pos (by linarith : 0 < c)]
          linarith [(div_le_iff₀ hl).mp hlarge,add_one_le_exp (log c*k)]
        have neg := right hk (show b ∈ Ioo (0:ℝ) 1 from ⟨by linarith,h⟩) e
        by_contra! bad
        have := (decreases hk).antitoneOn ⟨by linarith,h⟩ hi bad
        linarith
      · filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
        exact lt_of_lt_of_le (hx k hk).1.2 (le_of_not_gt h)

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Power
