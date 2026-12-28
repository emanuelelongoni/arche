import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Signs

private lemma log8 : |Real.log 8 - 2.0794415416| ≤ 0.000000001 := by
  rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  norm_num
  exact abs_le.mpr ⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩

private lemma productError {x y X Y : ℝ} (hx : |x-X| ≤ 0.00000000001)
    (hy : |y-Y| ≤ 0.00000000001) (x0 : |X| ≤ 1) (y0 : |y| ≤ 1) :
    |x*y-X*Y| ≤ 0.00000000002 := by
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hx y0 (abs_nonneg _) (by norm_num),
    mul_le_mul x0 hy (abs_nonneg _) (by norm_num)]

private lemma error {a b c d A B C D : ℝ}
    (ha : A/10^11 ≤ a ∧ a ≤ (A+1)/10^11)
    (hb : B/10^11 ≤ b ∧ b ≤ (B+1)/10^11)
    (hc : C/10^11 ≤ c ∧ c ≤ (C+1)/10^11)
    (hd : D/10^11 ≤ d ∧ d ≤ (D+1)/10^11)
    (a0 : |A| ≤ 10^11-1) (b0 : |B| ≤ 10^11-1)
    (c0 : |C| ≤ 10^11-1) (d0 : |D| ≤ 10^11-1) :
    |(Real.log 8*a*c + 2*(b*c-a*d)) -
      (2.0794415416*A*C + 2*(B*C-A*D))/10^22| ≤ 0.000000002 := by
  have near {x X : ℝ} (h : X/10^11 ≤ x ∧ x ≤ (X+1)/10^11) (v : |X| ≤ 10^11-1) :
      |x-X/10^11| ≤ 0.00000000001 ∧ |X/10^11| ≤ 1 ∧ |x| ≤ 1 := by
    rw [abs_le] at v
    simp only [abs_le]
    obtain ⟨_,_⟩ := h
    obtain ⟨_,_⟩ := v
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  obtain ⟨ap,au,ax⟩ := near ha a0
  obtain ⟨bp,bu,_⟩ := near hb b0
  obtain ⟨cp,_,cx⟩ := near hc c0
  obtain ⟨dp,_,dx⟩ := near hd d0
  have ac := productError ap cp au cx
  have bc := productError bp cp bu cx
  have ad := productError ap dp au dx
  have l : |(Real.log 8 - 2.0794415416)*a*c| ≤ 0.000000001 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul log8 ax (abs_nonneg _) (by norm_num)) cx
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [abs_le] at ac bc ad l ⊢
  constructor <;> linarith

-- Endpoint indices are numerators over 10^6. The four lower numerators
-- enclose J,H at the lower and upper spatial endpoints respectively.

-- 5034617
theorem sign1 {a b c d : ℝ}
    (ha : (40020896093 : ℝ)/10^11 ≤ a ∧ a ≤ (40020896093+1 : ℝ)/10^11)
    (hb : (-54325521776 : ℝ)/10^11 ≤ b ∧ b ≤ (-54325521776+1 : ℝ)/10^11)
    (hc : (-24119009956 : ℝ)/10^11 ≤ c ∧ c ≤ (-24119009956+1 : ℝ)/10^11)
    (hd : (7662779598 : ℝ)/10^11 ≤ d ∧ d ≤ (7662779598+1 : ℝ)/10^11) :
    0 < Real.log 8 * a * c + 2 * (b*c-a*d) := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 5034619
theorem sign2 {a b c d : ℝ}
    (ha : (40020876636 : ℝ)/10^11 ≤ a ∧ a ≤ (40020876636+1 : ℝ)/10^11)
    (hb : (-54325537045 : ℝ)/10^11 ≤ b ∧ b ≤ (-54325537045+1 : ℝ)/10^11)
    (hc : (-24118981556 : ℝ)/10^11 ≤ c ∧ c ≤ (-24118981556+1 : ℝ)/10^11)
    (hd : (7662848136 : ℝ)/10^11 ≤ d ∧ d ≤ (7662848136+1 : ℝ)/10^11) :
    Real.log 8 * a * c + 2 * (b*c-a*d) < 0 := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 20518650
theorem sign3 {a b c d : ℝ}
    (ha : (-36850565375 : ℝ)/10^11 ≤ a ∧ a ≤ (-36850565375+1 : ℝ)/10^11)
    (hb : (-75626107740 : ℝ)/10^11 ≤ b ∧ b ≤ (-75626107740+1 : ℝ)/10^11)
    (hc : (-22002162078 : ℝ)/10^11 ≤ c ∧ c ≤ (-22002162078+1 : ℝ)/10^11)
    (hd : (-68029768463 : ℝ)/10^11 ≤ d ∧ d ≤ (-68029768463+1 : ℝ)/10^11) :
    Real.log 8 * a * c + 2 * (b*c-a*d) < 0 := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 20518652
theorem sign4 {a b c d : ℝ}
    (ha : (-36850568198 : ℝ)/10^11 ≤ a ∧ a ≤ (-36850568198+1 : ℝ)/10^11)
    (hb : (-75626102103 : ℝ)/10^11 ≤ b ∧ b ≤ (-75626102103+1 : ℝ)/10^11)
    (hc : (-22002167748 : ℝ)/10^11 ≤ c ∧ c ≤ (-22002167748+1 : ℝ)/10^11)
    (hd : (-68029764917 : ℝ)/10^11 ≤ d ∧ d ≤ (-68029764917+1 : ℝ)/10^11) :
    0 < Real.log 8 * a * c + 2 * (b*c-a*d) := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 46346248
theorem sign5 {a b c d : ℝ}
    (ha : (-12867646462 : ℝ)/10^11 ≤ a ∧ a ≤ (-12867646462+1 : ℝ)/10^11)
    (hb : (31696317133 : ℝ)/10^11 ≤ b ∧ b ≤ (31696317133+1 : ℝ)/10^11)
    (hc : (7666036926 : ℝ)/10^11 ≤ c ∧ c ≤ (7666036926+1 : ℝ)/10^11)
    (hd : (-10912870556 : ℝ)/10^11 ≤ d ∧ d ≤ (-10912870556+1 : ℝ)/10^11) :
    0 < Real.log 8 * a * c + 2 * (b*c-a*d) := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 46346250
theorem sign6 {a b c d : ℝ}
    (ha : (-12867642683 : ℝ)/10^11 ≤ a ∧ a ≤ (-12867642683+1 : ℝ)/10^11)
    (hb : (31696324315 : ℝ)/10^11 ≤ b ∧ b ≤ (31696324315+1 : ℝ)/10^11)
    (hc : (7666030731 : ℝ)/10^11 ≤ c ∧ c ≤ (7666030731+1 : ℝ)/10^11)
    (hd : (-10912889718 : ℝ)/10^11 ≤ d ∧ d ≤ (-10912889718+1 : ℝ)/10^11) :
    Real.log 8 * a * c + 2 * (b*c-a*d) < 0 := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 82508964
theorem sign7 {a b c d : ℝ}
    (ha : (29675989222 : ℝ)/10^11 ≤ a ∧ a ≤ (29675989222+1 : ℝ)/10^11)
    (hb : (64166575630 : ℝ)/10^11 ≤ b ∧ b ≤ (64166575630+1 : ℝ)/10^11)
    (hc : (17665207718 : ℝ)/10^11 ≤ c ∧ c ≤ (17665207718+1 : ℝ)/10^11)
    (hd : (56563283915 : ℝ)/10^11 ≤ d ∧ d ≤ (56563283915+1 : ℝ)/10^11) :
    Real.log 8 * a * c + 2 * (b*c-a*d) < 0 := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

-- 82508966
theorem sign8 {a b c d : ℝ}
    (ha : (29675989597 : ℝ)/10^11 ≤ a ∧ a ≤ (29675989597+1 : ℝ)/10^11)
    (hb : (64166572717 : ℝ)/10^11 ≤ b ∧ b ≤ (64166572717+1 : ℝ)/10^11)
    (hc : (17665208542 : ℝ)/10^11 ≤ c ∧ c ≤ (17665208542+1 : ℝ)/10^11)
    (hd : (56563279906 : ℝ)/10^11 ≤ d ∧ d ≤ (56563279906+1 : ℝ)/10^11) :
    0 < Real.log 8 * a * c + 2 * (b*c-a*d) := by
  have e := error ha hb hc hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at e
  linarith only [e.1,e.2]

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Signs
