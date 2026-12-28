import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Integrals

open Set Filter Real MeasureTheory Topology

noncomputable section

def time (k L ε : ℝ) := ∫ s in -L..L, 1 / √(2*ε + k^2*s^2)

private lemma scale {ε : ℝ} (he : 0 < ε) (k s : ℝ) :
    √(1 + (k*s/√(2*ε))^2) = √(k^2*s^2+2*ε)/√(2*ε) := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

private lemma formula {k ε : ℝ} (hk : 0 < k) (L : ℝ) (he : 0 < ε) :
    time k L ε = 2/k * log ((k*L + √(k^2*L^2+2*ε))/√(2*ε)) := by
  have hd (s : ℝ) : HasDerivAt (fun x => arsinh (k*x/√(2*ε))/k)
      (1 / √(2*ε + k^2*s^2)) s := by
    convert (((hasDerivAt_id' s).const_mul k).div_const (√(2*ε))).arsinh.div_const k using 1
    rw [smul_eq_mul, scale he, add_comm (2*ε)]
    field_simp
  have hc : Continuous (fun s : ℝ => 1 / √(2*ε + k^2*s^2)) := by
    fun_prop (disch := intro x; positivity)
  unfold time
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _), mul_neg, neg_div, arsinh_neg, arsinh, scale he, ← add_div]
  ring

theorem m6 {k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
    (∀ ε : ℝ, 0 < ε → time k L ε = 2/k * log ((k*L + √(k^2*L^2+2*ε))/√(2*ε))) ∧
    Tendsto (fun ε => time k L (ε/100) - time k L ε) (𝓝[>] 0) (𝓝 (2/k * log 10)) := by
  refine ⟨fun _ => formula hk L, ?_⟩
  let top (x : ℝ) := log (k*L+√(k^2*L^2+2*x))
  let f (x : ℝ) := 2/k * (top (x/100) - top x + log 10)
  have hc : ContinuousAt f 0 := by
    unfold f top
    fun_prop (disch := positivity)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (2/k * log 10)) := by
    simpa [f] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  have hs : √(2*(ε/100)) = √(2*ε)/10 := by
    rw [show 2*(ε/100) = (2*ε)/10^2 by ring, sqrt_div (by positivity), sqrt_sq (by norm_num)]
  unfold f top
  rw [formula hk L (by positivity), formula hk L he, hs,
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  ring

private def prim (a E s : ℝ) := 2*a*arcsin (s/(a*√(2*E)))

private lemma side {a E u v : ℝ} (D : ℝ → ℝ) (ha : 0 < a) (he : 0 < E)
    (hu : -(a*√(2*E)) ≤ u) (hv : v ≤ a*√(2*E)) (huv : u ≤ v)
    (h : ∀ s ∈ Ioo u v, D s = 2*E-(s/a)^2) :
    IntervalIntegrable (fun s => 2/√(D s)) volume u v ∧
    (∫ s in u..v, 2/√(D s)) = prim a E v - prim a E u := by
  have hc : Continuous (prim a E) := by unfold prim; fun_prop
  have hd : ∀ s ∈ Ioo u v, HasDerivAt (prim a E) (2/√(D s)) s := by
    intro s hs
    have hm : -1 < s/(a*√(2*E)) := by
      rw [lt_div_iff₀ (by positivity), neg_one_mul]
      exact hu.trans_lt hs.1
    have hp : s/(a*√(2*E)) < 1 := by
      rw [div_lt_iff₀ (by positivity), one_mul]
      exact hs.2.trans_le hv
    have hr : √(1-(s/(a*√(2*E)))^2) = √(D s)/√(2*E) := by
      rw [← sqrt_div' _ (by positivity), h s hs, div_pow, mul_pow, sq_sqrt (by positivity)]
      congr 1
      field_simp
    unfold prim
    convert ((hasDerivAt_arcsin hm.ne' hp.ne).comp s
      ((hasDerivAt_id' s).div_const (a*√(2*E)))).const_mul (2*a) using 1
    dsimp
    rw [hr]
    field_simp
    <;> ring
  have hi : IntervalIntegrable (fun s => 2/√(D s)) volume u v := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
    · rwa [min_eq_left huv, max_eq_right huv]
    · intros; positivity
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hc.continuousOn hd hi⟩

private lemma both {a b E : ℝ} (D : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < E)
    (hl : ∀ s, s < 0 → D s = 2*E-(s/a)^2)
    (hr : ∀ s, 0 ≤ s → D s = 2*E-(s/b)^2) :
    (∀ s, D s = 0 ↔ s = -(a*√(2*E)) ∨ s = b*√(2*E)) ∧
    IntervalIntegrable (fun s => 2/√(D s)) volume (-(a*√(2*E))) (b*√(2*E)) ∧
    (∫ s in -(a*√(2*E))..b*√(2*E), 2/√(D s)) = (a+b)*π := by
  have pa : 0 < a*√(2*E) := by positivity
  have pb : 0 < b*√(2*E) := by positivity
  constructor
  · intro s
    have eqn {c : ℝ} (hc : 0 < c) :
        2*E-(s/c)^2 = 0 ↔ s = c*√(2*E) ∨ s = -(c*√(2*E)) := by
      rw [sub_eq_zero, eq_comm, ← sq_sqrt (show 0 ≤ 2*E by positivity),
        sq_eq_sq_iff_eq_or_eq_neg, div_eq_iff hc.ne', div_eq_iff hc.ne', neg_mul, mul_comm _ c, sq_sqrt (by positivity)]
    rcases lt_or_ge s 0 with hs|hs
    · rw [hl s hs, eqn ha, or_iff_left (by linarith : s ≠ b*√(2*E)),
        or_iff_right (by linarith : s ≠ a*√(2*E))]
    · rw [hr s hs, eqn hb, or_iff_left (by linarith : s ≠ -(b*√(2*E))),
        or_iff_right (by linarith : s ≠ -(a*√(2*E)))]
  obtain ⟨li, le⟩ := side D ha he le_rfl pa.le (neg_nonpos.mpr pa.le) (fun s hs => hl s hs.2)
  obtain ⟨ri, re⟩ := side D hb he (neg_nonpos.mpr pb.le) le_rfl pb.le (fun s hs => hr s hs.1.le)
  refine ⟨li.trans ri, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals li ri, le, re]
  simp only [prim, zero_div, arcsin_zero, neg_div, div_self pa.ne', div_self pb.ne',
    arcsin_neg, arcsin_one]
  ring

def Period (V : ℝ → ℝ) (E T : ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ (∀ s, E - V s = 0 ↔ s = l ∨ s = r) ∧
    IntervalIntegrable (fun s => 1/√(2*(E-V s))) volume l r ∧
    2*(∫ s in l..r, 1/√(2*(E-V s))) = T

private lemma period_of {a b E : ℝ} (V : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < E)
    (hl : ∀ s, s < 0 → 2*(E-V s) = 2*E-(s/a)^2)
    (hr : ∀ s, 0 ≤ s → 2*(E-V s) = 2*E-(s/b)^2)
    (hab : a+b = 7/2) : Period V E (7*π/2) := by
  obtain ⟨hz, hi, ht⟩ := both (fun s => 2*(E-V s)) ha hb he hl hr
  refine ⟨-(a*√(2*E)), b*√(2*E), lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity),
    ?_, ?_, ?_⟩
  · simpa using hz
  · convert hi.const_mul (1/2 : ℝ) using 1
    funext s
    ring
  · rw [← intervalIntegral.integral_const_mul]
    simp only [← mul_div_assoc, mul_one]
    rw [ht, hab]
    ring

theorem m9 {E : ℝ} (he : 0 < E) :
    IntervalIntegrable (fun s => 2/√(2*E-s^2)) volume (-√(2*E)) (√(2*E)) ∧
    (∫ s in -√(2*E)..√(2*E), 2/√(2*E-s^2)) = 2*π ∧
    Period (fun x => if 0 ≤ x then x^2/8 else 2*x^2/9) E (7*π/2) ∧
    Period (fun x => (4/7)^2*x^2/2) E (7*π/2) := by
  obtain ⟨_, hi, ht⟩ := both (fun s => 2*E-s^2) zero_lt_one zero_lt_one he
    (by simp) (by simp)
  refine ⟨by simpa using hi, by simpa [one_add_one_eq_two] using ht, ?_, ?_⟩
  · apply period_of (a := 3/2) (b := 2) _ (by norm_num) (by norm_num) he
    · intro s hs; rw [if_neg hs.not_ge]; ring
    · intro s hs; rw [if_pos hs]; ring
    · norm_num
  · apply period_of (a := 7/4) (b := 7/4) _ (by norm_num) (by norm_num) he
    · intros; ring
    · intros; ring
    · norm_num

end

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Integrals
