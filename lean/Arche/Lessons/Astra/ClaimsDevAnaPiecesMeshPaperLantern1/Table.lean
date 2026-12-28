import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Shared

noncomputable section
open Real Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Table
open Shared

/-- Rounding to the nearest multiple of the indicated unit. Strict bounds exclude ties. -/
def Rounded (actual printed unit : ℝ) : Prop := |actual - printed| < unit/2

def Bounds (n a b c d : ℝ) : Prop :=
  a ≤ sin (π/n) ∧ sin (π/n) ≤ b ∧ c ≤ 1 - cos (π/n) ∧ 1 - cos (π/n) ≤ d

lemma taylor {n a b c d : ℝ} (hn : 10 ≤ n) (x : ℝ) (hx : x = 3.14159265/n)
    (hs : a + 0.00000001 ≤ x - x^3/6 + x^5/120 - x^7/5040 ∧
          x - x^3/6 + x^5/120 - x^7/5040 ≤ b - 0.00000001)
    (hc : c + 0.00000001 ≤ x^2/2 - x^4/24 + x^6/720 ∧
          x^2/2 - x^4/24 + x^6/720 ≤ d - 0.00000001) : Bounds n a b c d := by
  have hp : 0 < n := by linarith
  have xpos : 0 ≤ x := by rw [hx]; positivity
  have xl : |x| ≤ 0.32 := by rw [abs_of_nonneg xpos, hx, div_le_iff₀ hp]; linarith
  have diff : |π/n - x| ≤ 0.000000001 := by
    rw [hx, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have se := abs_le.mp ((abs_sin_sub_sin_le _ _).trans diff)
  have ce := abs_le.mp ((abs_cos_sub_cos_le _ _).trans diff)
  have x1 := xl.trans (by norm_num : (0.32:ℝ) ≤ 1)
  have s := abs_le.mp ((abs_sin_sub_sum_range_le x1 4).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) xl _) (by positivity)))
  have e := abs_le.mp ((abs_cos_sub_sum_range_le x1 4).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) xl _) (by positivity)))
  norm_num [Finset.sum_range_succ, Nat.factorial] at s e
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ten : Bounds 10 0.3090169 0.3090171 0.0489434 0.0489436 := by
  apply taylor (by norm_num) _ rfl <;> norm_num

lemma twenty : Bounds 20 0.1564344 0.1564346 0.0123116 0.0123118 := by
  apply taylor (by norm_num) _ rfl <;> norm_num

lemma forty : Bounds 40 0.0784590 0.0784592 0.0030826 0.0030828 := by
  apply taylor (by norm_num) _ rfl <;> norm_num

lemma rounded {n a b c d : ℝ} (h : Bounds n a b c d)
    {m r u : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r+u/2)
    (lo : (r-u/2)^2 < (2*n*a)^2 * (1+m^2*c^2))
    (hi : (2*n*b)^2 * (1+m^2*d^2) < (r+u/2)^2) :
    Rounded (area n m) r u := by
  obtain ⟨as',sb,cg,gd⟩ := h
  have hs := ha.trans as'
  have hg := hc.trans cg
  have eq : area n m ^ 2 = (2*n*sin (π/n))^2 * (1+m^2*(1-cos (π/n))^2) := by
    rw [area, mul_pow, Real.sq_sqrt (by positivity)]
  have he : 0 ≤ area n m := by unfold area; positivity
  have l : (r-u/2)^2 < area n m ^ 2 := by rw [eq]; exact lo.trans_le (by gcongr)
  have k : area n m ^ 2 < (r+u/2)^2 := by rw [eq]; exact lt_of_le_of_lt (by gcongr) hi
  rw [Rounded, abs_lt]
  constructor <;> nlinarith

lemma chord (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℝ => n * sin (x/n)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℝ => x/n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact (div_pos hx hn).ne'
  have he := (Real.tendsto_sin_div_nhdsNE_zero.comp ht).const_mul x
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma gap : Tendsto (fun n : ℝ => n^2 * (1-cos (π/n))) atTop (𝓝 (π^2 / 2)) := by
  have h := ((chord (π/2) (by positivity)).pow 2).const_mul 2
  rw [show 2 * (π/2)^2 = π^2/2 by ring] at h
  refine h.congr fun n => ?_
  rw [mul_pow, sin_sq_eq_half_sub, show 2 * (π/2/n) = π/n by ring]
  ring

lemma finite {m : ℝ → ℝ} {a : ℝ}
    (hm : Tendsto (fun n : ℝ => m n * (1-cos (π/n))) atTop (𝓝 a)) :
    Tendsto (fun n : ℝ => area n (m n)) atTop (𝓝 (2*π*√(1+a^2))) := by
  refine (((chord π pi_pos).const_mul 2).mul ((hm.pow 2).const_add 1).sqrt).congr fun n => ?_
  rw [area, mul_pow, ← mul_assoc]

lemma limits :
    Tendsto (fun n : ℝ => area n n) atTop (𝓝 (2*π)) ∧
    Tendsto (fun n : ℝ => area n (n^2)) atTop (𝓝 (2*π*√(1+π^4/4))) ∧
    Tendsto (fun n : ℝ => area n (n^3)) atTop atTop := by
  have he : Tendsto (fun n : ℝ => n * (1-cos (π/n))) atTop (𝓝 0) := by
    refine (gap.div_atTop (tendsto_id (α := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    simp only [id]
    field_simp
  have hu : Tendsto (fun n : ℝ => n^3 * (1-cos (π/n))) atTop atTop := by
    refine (tendsto_id.atTop_mul_pos (by positivity) gap).congr fun n => ?_
    simp only [id]
    ring
  refine ⟨by simpa using finite (m := id) he, ?_, ?_⟩
  · rw [show π^4/4 = (π^2/2)^2 by ring]
    exact finite gap
  · have hl := hu.atTop_mul_atTop₀ hu
    have hr := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
      (show (fun n : ℝ => n^3 * (1-cos (π/n)) * (n^3 * (1-cos (π/n)))) ≤
        (fun n : ℝ => 1 + (n^3)^2*(1-cos (π/n))^2) from
        fun n => by dsimp only; rw [← sq, mul_pow]; exact le_add_of_nonneg_left zero_le_one) hl)
    refine (((chord π pi_pos).const_mul 2).pos_mul_atTop (by positivity) hr).congr fun n => ?_
    rw [area, ← mul_assoc]
    rfl

set_option maxHeartbeats 600000 in
theorem certificate :
    Rounded (area 10 10) 6.88 0.01 ∧
    Rounded (area 20 20) 6.44 0.01 ∧
    Rounded (area 40 40) 6.32 0.01 ∧
    Rounded (area 10 (10^2)) 30.9 0.1 ∧
    Rounded (area 20 (20^2)) 31.4 0.1 ∧
    Rounded (area 40 (40^2)) 31.6 0.1 ∧
    Rounded (area 10 (10^3)) 303 1 ∧
    Rounded (area 20 (20^3)) 616 1 ∧
    Rounded (area 40 (40^3)) 1240 10 ∧
    Tendsto (fun n : ℕ => area n n) atTop (𝓝 (2*π)) ∧
    Tendsto (fun n : ℕ => area n ((n:ℝ)^2)) atTop (𝓝 (2*π*√(1+π^4/4))) ∧
    Tendsto (fun n : ℕ => area n ((n:ℝ)^3)) atTop atTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, limits.1.comp tendsto_natCast_atTop_atTop,
    limits.2.1.comp tendsto_natCast_atTop_atTop, limits.2.2.comp tendsto_natCast_atTop_atTop⟩
  · apply rounded ten <;> norm_num
  · apply rounded twenty <;> norm_num
  · apply rounded forty <;> norm_num
  · apply rounded ten <;> norm_num
  · apply rounded twenty <;> norm_num
  · apply rounded forty <;> norm_num
  · apply rounded ten <;> norm_num
  · apply rounded twenty <;> norm_num
  · apply rounded forty <;> norm_num

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Table
