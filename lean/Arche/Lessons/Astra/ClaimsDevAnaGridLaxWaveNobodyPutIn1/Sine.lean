import Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Wave
import Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Disk

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Sine
open Real Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Wave Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Disk

lemma initial (θ l h b : ℝ) (hl : l ≤ θ) (hh : θ ≤ h) (hp : 0 ≤ l)
    (lower : -0.000000005 ≤ l/2 - h^3/12 + b)
    (upper : h/2 - l^3/12 + h^5/240 + b ≤ 0.000000005) :
    Near ⟨1,-(sin θ/2)⟩ 1 b 0.000000005 := by
  have ht := hp.trans hl
  have a := sin_ge_sub_cube ht
  have e := sin_le_sub_cube_add_pow_five ht
  have s : |-(sin θ/2)-b| ≤ 0.000000005 := by
    rw [abs_le]
    constructor <;> linarith [pow_le_pow_left₀ ht hh 3, pow_le_pow_left₀ hp hl 3,
      pow_le_pow_left₀ ht hh 5]
  unfold Near
  rw [Complex.norm_def, sqrt_le_iff, Complex.normSq_apply]
  refine ⟨by norm_num, ?_⟩
  simp only [Complex.sub_re, Complex.sub_im, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, ← sq]
  exact sq_le_sq.mpr (s.trans (le_abs_self _))

lemma finish {u : ℂ} {a b r : ℝ} (θ l h lo hi : ℝ)
    (p : Near u a b r) (hl : l ≤ θ) (hh : θ ≤ h) (hp : 0 ≤ l)
    (hc : 0 ≤ 1-h^2/2) (hs : 0 ≤ l-h^3/6)
    (ha : 1+a+r ≤ 0) (hb : b+r ≤ 0)
    (ht : 0 < hi-r) (hu : (1+a)^2+b^2 < (hi-r)^2)
    (hw : (1+a+r)*(1-h^2/2)+(b+r)*(l-h^3/6) < -lo) :
    ‖1+u‖ < hi ∧ ((1+u)*(⟨sin θ, cos θ⟩ : ℂ)).im < -lo := by
  let A : ℂ := ⟨a,b⟩
  have d : ‖u-A‖ ≤ r := p
  constructor
  · have h1 : ‖1+A‖ < hi-r := by
      rw [Complex.norm_def, sqrt_lt (Complex.normSq_nonneg _) ht.le, Complex.normSq_apply]
      simpa only [A, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        zero_add, sq] using hu
    rw [show 1+u = (1+A)+(u-A) by ring]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have x := (le_abs_self _).trans ((Complex.abs_re_le_norm (u-A)).trans d)
    have y := (le_abs_self _).trans ((Complex.abs_im_le_norm (u-A)).trans d)
    simp only [A, Complex.sub_re, Complex.sub_im] at x y
    have c : 1-h^2/2 ≤ cos θ := by
      linarith [one_sub_sq_div_two_le_cos (x := θ), pow_le_pow_left₀ (hp.trans hl) hh 2]
    have s : l-h^3/6 ≤ sin θ := by
      linarith [sin_ge_sub_cube (hp.trans hl), pow_le_pow_left₀ (hp.trans hl) hh 3]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, zero_add]
    apply lt_of_le_of_lt _ hw
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (by linarith : 1+u.re ≤ 1+a+r) (hc.trans c)).trans
        (mul_le_mul_of_nonpos_left c ha))
      ((mul_le_mul_of_nonneg_right (by linarith : u.im ≤ b+r) (hs.trans s)).trans
        (mul_le_mul_of_nonpos_left s hb))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma grid100 : Good 100 0.0505 0.0515 := by
  have hl : 0.062831853071 ≤ 2*π/(100:ℕ) := by push_cast; linarith [pi_gt_d20]
  have hh : 2*π/(100:ℕ) ≤ 0.062831853073 := by push_cast; linarith [pi_lt_d20]
  have p1 : Near (z 100 ^ 1) 1 (-0.031395260) 0.000000005 := by
    rw [pow_one]
    exact initial _ _ _ _ hl hh (by norm_num) (by norm_num) (by norm_num)
  have p2 : Near (z 100 ^ 2) 0.999014338 (-0.062790520) 0.000000012 := by
    rw [show 2 = 1+1 by decide, pow_add]
    exact prod _ _ _ p1 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 : Near (z 100 ^ 3) 0.997043013 (-0.094154835) 0.000000020 := by
    rw [show 3 = 2+1 by decide, pow_add]
    exact prod _ _ _ p2 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p6 : Near (z 100 ^ 6) 0.985229637 (-0.187752841) 0.000000045 := by
    rw [show 6 = 3+3 by decide, pow_add]
    exact prod _ _ _ p3 p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p12 : Near (z 100 ^ 12) 0.935426308 (-0.369959327) 0.000000100 := by
    rw [show 12 = 6+6 by decide, pow_add]
    exact prod _ _ _ p6 p6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p24 : Near (z 100 ^ 24) 0.738152474 (-0.692139375) 0.000000221 := by
    rw [show 24 = 12+12 by decide, pow_add]
    exact prod _ _ _ p12 p12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p25 : Near (z 100 ^ 25) 0.716422578 (-0.715313864) 0.000000250 := by
    rw [show 25 = 24+1 by decide, pow_add]
    exact prod _ _ _ p24 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p50 : Near (z 100 ^ 50) 0.001587386 (-1.024934005) 0.000000549 := by
    rw [show 50 = 25+25 by decide, pow_add]
    exact prod _ _ _ p25 p25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p100 : Near (z 100 ^ 100) (-1.050487195) (-0.003253932) 0.000001204 := by
    rw [show 100 = 50+50 by decide, pow_add]
    exact prod _ _ _ p50 p50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w := finish _ _ _ 0.0505 0.0515 p100 hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact good 100 24 (by decide) _ _ w.1 w.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma grid200 : Good 200 0.0245 0.0255 := by
  have hl : 0.031415926535 ≤ 2*π/(200:ℕ) := by push_cast; linarith [pi_gt_d20]
  have hh : 2*π/(200:ℕ) ≤ 0.031415926537 := by push_cast; linarith [pi_lt_d20]
  have p1 : Near (z 200 ^ 1) 1 (-0.015705380) 0.000000005 := by
    rw [pow_one]
    exact initial _ _ _ _ hl hh (by norm_num) (by norm_num) (by norm_num)
  have p2 : Near (z 200 ^ 2) 0.999753341 (-0.031410760) 0.000000012 := by
    rw [show 2 = 1+1 by decide, pow_add]
    exact prod _ _ _ p1 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 : Near (z 200 ^ 3) 0.999260023 (-0.047112266) 0.000000020 := by
    rw [show 3 = 2+1 by decide, pow_add]
    exact prod _ _ _ p2 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p6 : Near (z 200 ^ 6) 0.996301028 (-0.094154808) 0.000000045 := by
    rw [show 6 = 3+3 by decide, pow_add]
    exact prod _ _ _ p3 p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p12 : Near (z 200 ^ 12) 0.983750611 (-0.187613064) 0.000000100 := by
    rw [show 12 = 6+6 by decide, pow_add]
    exact prod _ _ _ p6 p6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p24 : Near (z 200 ^ 24) 0.932566603 (-0.369128933) 0.000000221 := by
    rw [show 24 = 12+12 by decide, pow_add]
    exact prod _ _ _ p12 p12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p25 : Near (z 200 ^ 25) 0.926769293 (-0.383775246) 0.000000250 := by
    rw [show 25 = 24+1 by decide, pow_add]
    exact prod _ _ _ p24 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p50 : Near (z 200 ^ 50) 0.711617883 (-0.711342227) 0.000000549 := by
    rw [show 50 = 25+25 by decide, pow_add]
    exact prod _ _ _ p25 p25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p100 : Near (z 200 ^ 100) 0.000392247 (-1.012407699) 0.000001204 := by
    rw [show 100 = 50+50 by decide, pow_add]
    exact prod _ _ _ p50 p50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p200 : Near (z 200 ^ 200) (-1.024969195) (-0.000794228) 0.000002638 := by
    rw [show 200 = 100+100 by decide, pow_add]
    exact prod _ _ _ p100 p100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w := finish _ _ _ 0.0245 0.0255 p200 hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact good 200 49 (by decide) _ _ w.1 w.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma grid400 : Good 400 0.0115 0.0125 := by
  have hl : 0.015707963267 ≤ 2*π/(400:ℕ) := by push_cast; linarith [pi_gt_d20]
  have hh : 2*π/(400:ℕ) ≤ 0.015707963269 := by push_cast; linarith [pi_lt_d20]
  have p1 : Near (z 400 ^ 1) 1 (-0.007853659) 0.000000005 := by
    rw [pow_one]
    exact initial _ _ _ _ hl hh (by norm_num) (by norm_num) (by norm_num)
  have p2 : Near (z 400 ^ 2) 0.999938320 (-0.015707318) 0.000000012 := by
    rw [show 2 = 1+1 by decide, pow_add]
    exact prod _ _ _ p1 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 : Near (z 400 ^ 3) 0.999814960 (-0.023560493) 0.000000020 := by
    rw [show 3 = 2+1 by decide, pow_add]
    exact prod _ _ _ p2 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p6 : Near (z 400 ^ 6) 0.999074857 (-0.047112267) 0.000000045 := by
    rw [show 6 = 3+3 by decide, pow_add]
    exact prod _ _ _ p3 p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p12 : Near (z 400 ^ 12) 0.995931004 (-0.094137363) 0.000000100 := by
    rw [show 12 = 6+6 by decide, pow_add]
    exact prod _ _ _ p6 p6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p24 : Near (z 400 ^ 24) 0.983016722 (-0.187508637) 0.000000221 := by
    rw [show 24 = 12+12 by decide, pow_add]
    exact prod _ _ _ p12 p12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p25 : Near (z 400 ^ 25) 0.981544093 (-0.195228915) 0.000000250 := by
    rw [show 25 = 24+1 by decide, pow_add]
    exact prod _ _ _ p24 p1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p50 : Near (z 400 ^ 50) 0.925314477 (-0.383251577) 0.000000549 := by
    rw [show 50 = 25+25 by decide, pow_add]
    exact prod _ _ _ p25 p25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p100 : Near (z 400 ^ 100) 0.709325110 (-0.709256465) 0.000001204 := by
    rw [show 100 = 50+50 by decide, pow_add]
    exact prod _ _ _ p50 p50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p200 : Near (z 400 ^ 200) 0.000097379 (-1.006186840) 0.000002638 := by
    rw [show 200 = 100+100 by decide, pow_add]
    exact prod _ _ _ p100 p100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p400 : Near (z 400 ^ 400) (-1.012411948) (-0.000195963) 0.000005779 := by
    rw [show 400 = 200+200 by decide, pow_add]
    exact prod _ _ _ p200 p200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w := finish _ _ _ 0.0115 0.0125 p400 hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact good 400 99 (by decide) _ _ w.1 w.2

theorem certificate :
    Good 100 0.0505 0.0515 ∧ Good 200 0.0245 0.0255 ∧ Good 400 0.0115 0.0125 :=
  ⟨grid100, grid200, grid400⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Sine
