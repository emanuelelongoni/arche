import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.cont.extreme.fastest-kilometre`: how far one may go from a
point `x` of `(0, 1]` until the value of `1 / x` has changed by `1`.
-/

open Set Filter Topology

/-- The number `d` is good at the point `x`: on `(0, 1]` the value of `1 / x` changes by less than `1` if
one goes less than `d` away from `x`. -/
def Good (x d : ℝ) : Prop := ∀ y : ℝ, 0 < y → y ≤ 1 → |y - x| < d → |1 / y - 1 / x| < 1

/-- The point `x / (1 + x)` is in `(0, 1]`, to the left of `x` at the distance `x ^ 2 / (1 + x)`, and
there the value is larger by exactly `1`. -/
theorem left_point {x : ℝ} (h0 : 0 < x) :
    0 < x / (1 + x) ∧ x / (1 + x) ≤ 1 ∧ x - x / (1 + x) = x ^ 2 / (1 + x) ∧
      1 / (x / (1 + x)) = 1 / x + 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · field_simp

/-- To the right one may go at least as far, end included. -/
theorem right_side {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h : y - x ≤ x ^ 2 / (1 + x)) :
    |1 / y - 1 / x| < 1 := by
  have hy : 0 < y := h0.trans_le hxy
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_sub_div _ _ hy.ne' h0.ne', abs_div, abs_of_pos (mul_pos hy h0), div_lt_one (mul_pos hy h0),
    abs_of_nonpos (by linarith)]
  nlinarith [mul_pos h0 h0, mul_nonneg h0.le (sub_nonneg.2 hxy)]

theorem good_iff {x : ℝ} (h0 : 0 < x) (d : ℝ) : Good x d ↔ d ≤ x ^ 2 / (1 + x) := by
  obtain ⟨p0, p1, pd, pv⟩ := left_point h0
  have pos : 0 < x ^ 2 / (1 + x) := by positivity
  constructor
  · intro h
    by_contra! lt
    have := h _ p0 p1 (by rw [abs_sub_comm, pd, abs_of_pos pos]; exact lt)
    rw [pv] at this
    simp at this
  · intro h y y0 y1 hy
    rcases le_total x y with le | le
    · exact right_side h0 le (by linarith [le_abs_self (y - x)])
    · have hy' : x / (1 + x) < y := by linarith [neg_abs_le (y - x)]
      have a := one_div_lt_one_div_of_lt p0 hy'
      have b := one_div_le_one_div_of_le y0 le
      rw [pv] at a
      rw [abs_lt]
      constructor <;> linarith

/-- `x ^ 2 / (1 + x)` is the largest number that is good at `x`. -/
theorem greatest {x : ℝ} (h0 : 0 < x) : IsGreatest {d | Good x d} (x ^ 2 / (1 + x)) :=
  ⟨(good_iff h0 _).2 le_rfl, fun d hd => (good_iff h0 d).1 hd⟩

theorem tends : Tendsto (fun x : ℝ => x ^ 2 / (1 + x)) (𝓝[>] 0) (𝓝 0) := by
  have n : ContinuousAt (fun x : ℝ => x ^ 2) 0 := (continuous_pow 2).continuousAt
  have d : ContinuousAt (fun x : ℝ => 1 + x) 0 := (continuous_const.add continuous_id).continuousAt
  have c : ContinuousAt (fun x : ℝ => x ^ 2 / (1 + x)) 0 := n.div₀ d (by norm_num)
  have := c.tendsto
  norm_num at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The claim `m3`. -/
theorem certificate :
    (∀ x : ℝ, 0 < x → x ≤ 1 →
      IsGreatest {d | Good x d} (x ^ 2 / (1 + x)) ∧ 0 < x ^ 2 / (1 + x)) ∧
    Tendsto (fun x : ℝ => x ^ 2 / (1 + x)) (𝓝[>] 0) (𝓝 0) ∧
    IsGreatest {d | Good 1 d} (1 / 2) ∧
    IsGreatest {d | Good (1 / 2) d} (1 / 6) ∧
    IsGreatest {d | Good (1 / 4) d} (1 / 20) := by
  refine ⟨fun x h0 _ => ⟨greatest h0, by positivity⟩, tends, ?_, ?_, ?_⟩
  · convert greatest one_pos using 1; norm_num
  · convert greatest (x := 1 / 2) (by norm_num) using 1; norm_num
  · convert greatest (x := 1 / 4) (by norm_num) using 1; norm_num

end Arche.Developments.FastestKilometre.Claim3
