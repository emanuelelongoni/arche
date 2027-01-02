import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Boxes

open Finset
noncomputable section

-- Index i denotes the box with 30+i tickets. All arithmetic is rational.
def N (i : ℕ) : ℚ := i + 30
def w (i : ℕ) : ℚ := 1 / ((i + 30).choose 4 : ℚ)
def biased (i : ℕ) := w i / N i
def mass (f : ℕ → ℚ) (last : ℕ) := ∑ i ∈ range (last - 29), f i
def chance (f : ℕ → ℚ) := mass f 61 / mass f 100
def mean (f : ℕ → ℚ) (last : ℕ) := mass (fun i => N i * f i) last / mass f last

lemma formula (i : ℕ) : w i = 24 / ((i+30:ℚ)*(i+29)*(i+28)*(i+27)) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (i+30) 4
  norm_num [Nat.descFactorial, Nat.factorial] at h
  have e := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at e
  unfold w
  rw [show ((i+30:ℚ)*(i+29)*(i+28)*(i+27)) = 24 * ((i + 30).choose 4 : ℚ) by
    linear_combination e]
  generalize ((i + 30).choose 4 : ℚ) = c
  rw [div_eq_mul_inv, div_eq_mul_inv,mul_inv_rev]
  ring

def tailW (i : ℕ) : ℚ := 8/((i+29:ℚ)*(i+28)*(i+27))
def tailM (i : ℕ) : ℚ := 12/((i+28:ℚ)*(i+27))

lemma mass_w (last : ℕ) : mass w last = tailW 0 - tailW (last-29) := by
  have diff (i : ℕ) : w i = tailW i - tailW (i+1) := by
    rw [formula]
    simp only [tailW, Nat.cast_add, Nat.cast_one]
    ring_nf
    field_simp
    ring
  unfold mass
  simp_rw [diff]
  exact sum_range_sub' _ _

lemma moment (last : ℕ) :
    mass (fun i => N i * w i) last = tailM 0 - tailM (last-29) := by
  have diff (i : ℕ) : N i * w i = tailM i - tailM (i+1) := by
    rw [formula]
    simp only [N,tailM, Nat.cast_add, Nat.cast_one]
    ring_nf
    field_simp
    ring
  unfold mass
  simp_rw [diff]
  exact sum_range_sub' _ _

theorem enlarged : mean w 1000 = 137750/3169 ∧ 43.46 < mean w 1000 ∧ mean w 1000 < 43.47 := by
  norm_num [mean,moment,mass_w,tailM,tailW]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma biased_mass :
    0.9578 < mass biased 61 / mass biased 100 ∧ mass biased 61 / mass biased 100 < 0.9579 ∧
    38.31 < mass w 100 / mass biased 100 ∧ mass w 100 / mass biased 100 < 38.32 := by
  rw [mass_w]
  simp only [biased,mass,formula,N]
  norm_num [tailW, sum_range_succ]

theorem original :
    0.9192 < chance w ∧ chance w < 0.9193 ∧ 41.03 < mean w 100 ∧ mean w 100 < 41.04 ∧
    0.9578 < chance biased ∧ chance biased < 0.9579 ∧
    38.31 < mean biased 100 ∧ mean biased 100 < 38.32 := by
  have e : (fun i => N i * biased i) = w := by
    funext i
    unfold biased N
    field_simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [chance,mass_w,tailW]
  · norm_num [chance,mass_w,tailW]
  · norm_num [mean,moment,mass_w,tailM,tailW]
  · norm_num [mean,moment,mass_w,tailM,tailW]
  · unfold mean chance
    rw [e]
    exact biased_mass
end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes1.Boxes

