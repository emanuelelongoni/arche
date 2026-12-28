import Mathlib

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Trace
open Filter Topology Real Set
noncomputable section

lemma sine (n : ℕ) (x : ℝ) : |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, one_mul]
    simpa only [mul_one, one_mul] using
      add_le_add (mul_le_mul ih (abs_cos_le_one x) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (abs_cos_le_one (n*x)) (abs_nonneg (sin x)))

lemma cosine (n : ℕ) (x y : ℝ) :
    |cos (n*x) - cos (n*y)| ≤ (n:ℝ)^2 * |cos x - cos y| := by
  rw [cos_sub_cos, cos_sub_cos x y, ← mul_add, ← mul_sub, mul_div_assoc, mul_div_assoc]
  simp only [abs_mul]
  calc
    _ ≤ |(-2:ℝ)| * (n * |sin ((x+y)/2)|) * (n * |sin ((x-y)/2)|) := by
      gcongr <;> apply sine
    _ = _ := by ring

def wave (b : ℕ → ℝ) (s x : ℝ) (n : ℕ) := b n * exp (-(n:ℝ)^2*s) * cos (n*x)

def q := exp (-1)
lemma geom : Summable (fun n : ℕ => q^n) :=
  summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))

/-- A geometric estimate after removing the two lowest modes. -/
lemma decay (n : ℕ) {s : ℝ} (hs : 4 ≤ s) :
    exp (-((n:ℝ)+2)^2*s) * ((n:ℝ)+2)^2 ≤ exp (-s)*exp (-s)*q^n := by
  calc
    _ ≤ exp (-((n:ℝ)+2)^2*s) * exp (((n:ℝ)+2)^2) := by
      gcongr
      linarith [add_one_le_exp (((n:ℝ)+2)^2)]
    _ ≤ _ := by
      unfold q
      rw [← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      have hn : 0 ≤ (n:ℝ) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hs)
        (show 0 ≤ ((n:ℝ)+2)^2 - 2 by nlinarith)]

variable {b : ℕ → ℝ} {B s : ℝ}

lemma series (hb : ∀ n, |b n| ≤ B) (hs : 4 ≤ s) (x : ℝ) :
    Summable (wave b s x) := by
  have hB := (abs_nonneg _).trans (hb 0)
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_norm_bounded (geom.mul_left (B * (exp (-s)*exp (-s)))) fun n => ?_
  rw [Real.norm_eq_abs, wave, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  push_cast
  calc
    _ ≤ B * exp (-((n:ℝ)+2)^2*s) * ((n:ℝ)+2)^2 := by
      gcongr
      · exact hb _
      · exact (abs_cos_le_one _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc B]
      exact mul_le_mul_of_nonneg_left (decay n hs) hB

lemma compare (hb : ∀ n, |b n| ≤ B) (hs : 4 ≤ s)
    (small : B * exp (-s) * (∑' n : ℕ, q^n) < b 1)
    (x y : ℝ) (hd : cos y < cos x) :
    (∑' n, wave b s y n) < ∑' n, wave b s x n := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hx := series hb hs x
  have hy := series hb hs y
  let d := cos x - cos y
  have hpos : 0 < d := sub_pos.mpr hd
  let C := B * (exp (-s)*exp (-s)) * d
  have he : (∑' n : ℕ, (wave b s y (n+2) - wave b s x (n+2))) ≤
      ∑' n : ℕ, C * q^n := by
    refine Summable.tsum_le_tsum (fun n => ?_)
      (((summable_nat_add_iff 2).mpr hy).sub ((summable_nat_add_iff 2).mpr hx)) (geom.mul_left C)
    dsimp only [wave]
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_sub_comm]
    calc
      _ ≤ B * exp (-(↑(n+2 : ℕ):ℝ)^2*s) * ((↑(n+2 : ℕ):ℝ)^2 * d) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le) _
          (abs_nonneg _) (by positivity)
        simpa only [abs_of_pos (sub_pos.mpr hd)] using cosine (n+2) x y
      _ = B * (exp (-((n:ℝ)+2)^2*s) * ((n:ℝ)+2)^2) * d := by push_cast; ring
      _ ≤ B * (exp (-s)*exp (-s)*q^n) * d := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay n hs) hB) hpos.le
      _ = C * q^n := by unfold C; ring
  rw [(((summable_nat_add_iff 2).mpr hy).tsum_sub ((summable_nat_add_iff 2).mpr hx)),
    tsum_mul_left] at he
  have hh : C * (∑' n : ℕ, q^n) < b 1 * exp (-s) * (cos x - cos y) := by
    unfold C d
    convert mul_lt_mul_of_pos_right small (mul_pos (exp_pos (-s)) hpos) using 1 <;>
      unfold d <;> ring
  rw [← hy.sum_add_tsum_nat_add 2, ← hx.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e₀ (z : ℝ) : wave b s z 0 = b 0 := by simp [wave]
  have e₁ (z : ℝ) : wave b s z 1 = b 1 * exp (-s) * cos z := by simp [wave]
  rw [e₀, e₀, e₁, e₁]
  linarith [he.trans_lt hh]

theorem certificate (b : ℕ → ℝ) (hb : ∃ B, ∀ n, |b n| ≤ B) (h : 0 < b 1) :
    ∃ t₀ : ℝ, ∀ t > t₀,
      StrictAntiOn (fun x : ℝ => ∑' n : ℕ, b n * exp (-(n:ℝ)^2*π^2*t) * cos (n*π*x))
        (Icc 0 1) := by
  obtain ⟨B,hB⟩ := hb
  have hs : Tendsto (fun t : ℝ => π^2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have ht : Tendsto (fun t : ℝ => B * exp (-(π^2*t)) * (∑' n : ℕ, q^n)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul B).mul_const (∑' n : ℕ, q^n)
  obtain ⟨t₀, h₀⟩ := eventually_atTop.1 ((hs.eventually (eventually_ge_atTop 4)).and
    (ht.eventually (gt_mem_nhds h)))
  refine ⟨t₀, fun t htime x hx y hy hxy => ?_⟩
  obtain ⟨hs',ht'⟩ := h₀ t htime.le
  have mem {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : π*z ∈ Icc (0:ℝ) π :=
    ⟨mul_nonneg pi_pos.le hz.1, mul_le_of_le_one_right pi_pos.le hz.2⟩
  have hc := strictAntiOn_cos (mem hx) (mem hy) (mul_lt_mul_of_pos_left hxy pi_pos)
  simpa only [wave, mul_assoc] using compare hB hs' ht' _ _ hc

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Trace
